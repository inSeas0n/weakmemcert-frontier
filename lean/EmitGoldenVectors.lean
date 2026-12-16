/-
WeakMemCert v1.0.0 — Deterministic Golden-Vector Emitter (EmitGoldenVectors.lean)
Run via: lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
Emits deterministic LF artifacts/golden_vectors.json + artifacts/golden_vectors.sha256
for 4-way semantic-fidelity verification (Lean 4.37.0 <-> C++20/AVX-512F <-> Python/Z3 <-> C++20 <atomic>).
-/

import WeakMemCert

open WeakMemCert

namespace GoldenEmitter

def opKindStr : OpKind → String
  | .read => "read"
  | .write => "write"
  | .rmw => "rmw"
  | .fence => "fence"

def memOrderStr : MemOrder → String
  | .nonAtomic => "non_atomic"
  | .relaxed => "relaxed"
  | .acquire => "acquire"
  | .release => "release"
  | .acqRel => "acq_rel"
  | .seqCst => "seq_cst"

def fenceKindStr : FenceKind → String
  | .none => "none"
  | .mfence => "mfence"
  | .sfence => "sfence"
  | .lfence => "lfence"
  | .dmbIsh => "dmb_ish"
  | .dmbLd => "dmb_ld"
  | .dmbSt => "dmb_st"
  | .scFence => "sc_fence"

def modelKindStr : ModelKind → String
  | .tso => "tso"
  | .pso => "pso"
  | .ra => "ra"
  | .rc11 => "rc11"
  | .armv8Mca => "armv8_mca"
  | .ocaml => "ocaml"
  | .rlxUnsafe => "rlx_unsafe"

def verdictStr : CheckVerdict → String
  | .robust => "ROBUST"
  | .nonRobust => "NON_ROBUST"
  | .undecidableModelRejected => "UNDECIDABLE_MODEL_REJECTED"

def boolJson (b : Bool) : String :=
  match b with | true => "true" | false => "false"

def joinStr (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinStr sep xs

def edgeJson (e : Edge) : String :=
  s!"[{e.src}, {e.dst}]"

def edgesJson (es : List Edge) : String :=
  "[" ++ joinStr ", " (es.map edgeJson) ++ "]"

def eventJson (ev : Event) : String :=
  "{" ++
  s!"\"eid\": {ev.eid}, \"tid\": {ev.tid}, \"loc\": {ev.loc}, " ++
  s!"\"kind\": \"{opKindStr ev.kind}\", \"order\": \"{memOrderStr ev.order}\", " ++
  s!"\"fence_kind\": \"{fenceKindStr ev.fenceKind}\"" ++
  "}"

def matToEdgesRow (i j : Nat) : List Bool → List Edge
  | [] => []
  | b :: bs =>
      let rest := matToEdgesRow i (Nat.succ j) bs
      match b with
      | true => { src := i, dst := j } :: rest
      | false => rest

def matToEdgesAux (i : Nat) : AdjMat → List Edge
  | [] => []
  | r :: rs => matToEdgesRow i 0 r ++ matToEdgesAux (Nat.succ i) rs

def matToEdges (m : AdjMat) : List Edge :=
  matToEdgesAux 0 m

def graphFieldsJson (g : ExecGraph) : String :=
  let rfM := edgesToMat g.numEvents g.rf
  let coM := edgesToMat g.numEvents g.co
  let frEdges := matToEdges (deriveFrMat g.numEvents rfM coM)
  s!"\"num_events\": {g.numEvents}, " ++
  "\"events\": [" ++ joinStr ", " (g.events.map eventJson) ++ "], " ++
  s!"\"po\": {edgesJson g.po}, " ++
  s!"\"rf\": {edgesJson g.rf}, " ++
  s!"\"co\": {edgesJson g.co}, " ++
  s!"\"dep\": {edgesJson g.dep}, " ++
  s!"\"fr_edges\": {edgesJson frEdges}"

def goldenCaseJson (c : GoldenCase) : String :=
  let pc := isPrefixClosedModel c.model
  let sc := scConsistentBool c.graph
  let mc := modelConsistentBool c.model c.graph
  let wv := isWeakViolationBool c.model c.graph
  let vd := checkCandidateGraph c.model c.graph
  "    {" ++
  s!"\"case_id\": {c.caseId}, " ++
  s!"\"model\": \"{modelKindStr c.model}\", " ++
  graphFieldsJson c.graph ++ ", " ++
  s!"\"prefix_closed\": {boolJson pc}, " ++
  s!"\"sc_consistent\": {boolJson sc}, " ++
  s!"\"model_consistent\": {boolJson mc}, " ++
  s!"\"weak_violation\": {boolJson wv}, " ++
  s!"\"verdict\": \"{verdictStr vd}\"" ++
  "}"

def dredCaseJson (name : String) (n : Nat) (baseEdges delEdges : List Edge) : String :=
  let baseM := edgesToMat n baseEdges
  let delM := edgesToMat n delEdges
  let dredM := dredRetractMat baseM delM n
  let fullM := tcMat (matDiff baseM delM) n
  let dredCyc := hasDiagMat dredM
  let fullCyc := hasDiagMat fullM
  let parity := matEq dredM fullM
  "    {" ++
  s!"\"name\": \"{name}\", \"num_events\": {n}, " ++
  s!"\"base_edges\": {edgesJson baseEdges}, " ++
  s!"\"del_edges\": {edgesJson delEdges}, " ++
  s!"\"dred_has_cycle\": {boolJson dredCyc}, " ++
  s!"\"full_tc_has_cycle\": {boolJson fullCyc}, " ++
  s!"\"exact_parity\": {boolJson parity}, " ++
  s!"\"dred_tc_edges\": {edgesJson (matToEdges dredM)}" ++
  "}"

def sbScEdges : List Edge :=
  matToEdges (scMat (sbGraph false false))

def fenceOptEntryJson (f1 f2 : Bool) : String :=
  let g := sbGraph f1 f2
  let cost := sbFenceCost f1 f2
  let viol := isWeakViolationBool .tso g
  "    {" ++
  s!"\"f1\": {boolJson f1}, \"f2\": {boolJson f2}, \"cost\": {cost}, " ++
  s!"\"tso_weak_violation\": {boolJson viol}, \"robust\": {boolJson (!viol)}" ++
  "}"

def dporCaseJson : String :=
  let frA := matToEdges (deriveFrMat 4 (edgesToMat 4 bug5GraphA.rf) (edgesToMat 4 bug5GraphA.co))
  let frB := matToEdges (deriveFrMat 4 (edgesToMat 4 bug5GraphB.rf) (edgesToMat 4 bug5GraphB.co))
  "    {" ++
  "\"name\": \"bug5_rf_only_vs_rf_co\", " ++
  "\"graph_a\": {" ++ graphFieldsJson bug5GraphA ++
    s!", \"sc_consistent\": {boolJson (scConsistentBool bug5GraphA)}, \"fr_2_3\": {boolJson (edgeMem 2 3 frA)}" ++ "}, " ++
  "\"graph_b\": {" ++ graphFieldsJson bug5GraphB ++
    s!", \"sc_consistent\": {boolJson (scConsistentBool bug5GraphB)}, \"fr_2_3\": {boolJson (edgeMem 2 3 frB)}" ++ "}" ++
  "}"

def buildGoldenJson : String :=
  let casesStr := joinStr ",\n" (canonicalGoldenCases.map goldenCaseJson)
  let dredStr := joinStr ",\n" [
    dredCaseJson "diamond_delete_one" 3 diamondAltCycleEdges diamondDeleteOne,
    dredCaseJson "diamond_delete_both" 3 diamondAltCycleEdges diamondDeleteBoth,
    dredCaseJson "sb_delete_wr_edge" 8 sbScEdges [{ src := 2, dst := 6 }]
  ]
  let fenceOptStr := joinStr ",\n" [
    fenceOptEntryJson false false,
    fenceOptEntryJson true false,
    fenceOptEntryJson false true,
    fenceOptEntryJson true true
  ]
  "{\n" ++
  "  \"schema_version\": \"weakmemcert.golden_vectors.v1\",\n" ++
  "  \"lean_version\": \"4.37.0\",\n" ++
  s!"  \"case_count\": {canonicalGoldenCases.length},\n" ++
  "  \"cases\": [\n" ++ casesStr ++ "\n  ],\n" ++
  "  \"dred_cases\": [\n" ++ dredStr ++ "\n  ],\n" ++
  "  \"dpor_cases\": [\n" ++ dporCaseJson ++ "\n  ],\n" ++
  "  \"fence_opt_sb_tso\": [\n" ++ fenceOptStr ++ "\n  ]\n" ++
  "}\n"

/-! ## Pure-Init FIPS 180-4 SHA-256 for Deterministic .sha256 Lock Emission -/

def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

def hexDigit (n : UInt32) : Char :=
  let v := n.toNat % 16
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

def u32ToHex (x : UInt32) : String :=
  Id.run do
    let mut s := ""
    for i in [0:8] do
      let shift : UInt32 := UInt32.ofNat ((7 - i) * 4)
      s := s.push (hexDigit ((x >>> shift) &&& 0xF))
    return s

def sha256Hex (msg : ByteArray) : String :=
  Id.run do
    let bitLen : UInt64 := UInt64.ofNat (msg.size * 8)
    let mut padded := msg.push 0x80
    while (padded.size % 64) != 56 do
      padded := padded.push 0x00
    for i in [0:8] do
      let shift : UInt64 := UInt64.ofNat ((7 - i) * 8)
      padded := padded.push (UInt8.ofNat ((bitLen >>> shift).toNat % 256))
    let mut h0 : UInt32 := 0x6a09e667
    let mut h1 : UInt32 := 0xbb67ae85
    let mut h2 : UInt32 := 0x3c6ef372
    let mut h3 : UInt32 := 0xa54ff53a
    let mut h4 : UInt32 := 0x510e527f
    let mut h5 : UInt32 := 0x9b05688c
    let mut h6 : UInt32 := 0x1f83d9ab
    let mut h7 : UInt32 := 0x5be0cd19
    let numBlocks := padded.size / 64
    for blk in [0:numBlocks] do
      let off := blk * 64
      let mut w : Array UInt32 := Array.replicate 64 0
      for i in [0:16] do
        let b0 : UInt32 := UInt32.ofNat (padded.get! (off + i * 4)).toNat
        let b1 : UInt32 := UInt32.ofNat (padded.get! (off + i * 4 + 1)).toNat
        let b2 : UInt32 := UInt32.ofNat (padded.get! (off + i * 4 + 2)).toNat
        let b3 : UInt32 := UInt32.ofNat (padded.get! (off + i * 4 + 3)).toNat
        w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
      for i in [16:64] do
        let w15 := w.getD (i - 15) 0
        let w2 := w.getD (i - 2) 0
        let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
        let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
        w := w.set! i (w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1)
      let mut a := h0
      let mut b := h1
      let mut c := h2
      let mut d := h3
      let mut e := h4
      let mut f := h5
      let mut g := h6
      let mut h := h7
      for i in [0:64] do
        let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
        let ch := (e &&& f) ^^^ ((~~~e) &&& g)
        let t1 := h + s1 + ch + sha256K.getD i 0 + w.getD i 0
        let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
        let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
        let t2 := s0 + maj
        h := g
        g := f
        f := e
        e := d + t1
        d := c
        c := b
        b := a
        a := t1 + t2
      h0 := h0 + a
      h1 := h1 + b
      h2 := h2 + c
      h3 := h3 + d
      h4 := h4 + e
      h5 := h5 + f
      h6 := h6 + g
      h7 := h7 + h
    return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
           u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

def resolveArtifactsDir : IO System.FilePath := do
  let cwd ← IO.currentDir
  if ← (cwd / "lean" / "lakefile.toml").pathExists then
    return cwd / "artifacts"
  else if ← (cwd / "lakefile.toml").pathExists then
    return cwd / ".." / "artifacts"
  else
    return cwd / "artifacts"

end GoldenEmitter

def main : IO Unit := do
  let jsonStr := GoldenEmitter.buildGoldenJson
  let bytes := String.toUTF8 jsonStr
  let digest := GoldenEmitter.sha256Hex bytes
  let artDir ← GoldenEmitter.resolveArtifactsDir
  IO.FS.createDirAll artDir
  let jsonPath := artDir / "golden_vectors.json"
  let shaPath := artDir / "golden_vectors.sha256"
  IO.FS.writeBinFile jsonPath bytes
  IO.FS.writeBinFile shaPath (String.toUTF8 s!"{digest}  golden_vectors.json\n")
  IO.println s!"EMITTED_CASES={canonicalGoldenCases.length}"
  IO.println s!"GOLDEN_VECTORS_SHA256={digest}"
