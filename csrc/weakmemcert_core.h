/*
 * WeakMemCert v1.0.0 — Frozen C-ABI Header (weakmemcert_core.h)
 * Zero-dependency C++20 / AVX-512F bitset transitive-closure, KAT cycle checker,
 * O(delta) DRed retraction & FIPS 180-4 SHA-256 certificate digest engine.
 */

#ifndef WEAKMEMCERT_CORE_H
#define WEAKMEMCERT_CORE_H

#include <stdint.h>

#ifdef _WIN32
#  ifdef WEAKMEMCERT_BUILD_DLL
#    define WMC_API __declspec(dllexport)
#  else
#    define WMC_API __declspec(dllimport)
#  endif
#else
#  define WMC_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Maximum events in a single 64-bit bitset execution graph. */
#define WMC_MAX_EVENTS 64

/* OpKind enum matching Lean 4.37.0 KATMemoryCore.OpKind */
enum WmcOpKind {
    WMC_OP_READ  = 0,
    WMC_OP_WRITE = 1,
    WMC_OP_RMW   = 2,
    WMC_OP_FENCE = 3
};

/* MemOrder enum matching Lean 4.37.0 KATMemoryCore.MemOrder */
enum WmcMemOrder {
    WMC_ORD_NON_ATOMIC = 0,
    WMC_ORD_RELAXED    = 1,
    WMC_ORD_ACQUIRE    = 2,
    WMC_ORD_RELEASE    = 3,
    WMC_ORD_ACQ_REL    = 4,
    WMC_ORD_SEQ_CST    = 5
};

/* FenceKind enum matching Lean 4.37.0 KATMemoryCore.FenceKind */
enum WmcFenceKind {
    WMC_FENCE_NONE    = 0,
    WMC_FENCE_MFENCE  = 1,
    WMC_FENCE_SFENCE  = 2,
    WMC_FENCE_LFENCE  = 3,
    WMC_FENCE_DMB_ISH = 4,
    WMC_FENCE_DMB_LD  = 5,
    WMC_FENCE_DMB_ST  = 6,
    WMC_FENCE_SC      = 7
};

/* ModelKind enum matching Lean 4.37.0 KATMemoryCore.ModelKind */
enum WmcModelKind {
    WMC_MODEL_TSO        = 0,
    WMC_MODEL_PSO        = 1,
    WMC_MODEL_RA         = 2,
    WMC_MODEL_RC11       = 3,
    WMC_MODEL_ARMV8_MCA  = 4,
    WMC_MODEL_OCAML      = 5,
    WMC_MODEL_RLX_UNSAFE = 6
};

/* CheckVerdict enum matching Lean 4.37.0 KATMemoryCore.CheckVerdict */
enum WmcVerdict {
    WMC_VERDICT_ROBUST            = 0,
    WMC_VERDICT_NON_ROBUST        = 1,
    WMC_VERDICT_UNDECIDABLE_MODEL = 2
};

typedef struct WmcEvent {
    uint32_t eid;
    uint32_t tid;
    uint32_t loc;
    uint32_t kind;
    uint32_t order;
    uint32_t fence_kind;
} WmcEvent;

typedef struct WmcGraph {
    int32_t num_events;
    WmcEvent events[WMC_MAX_EVENTS];
    uint64_t po[WMC_MAX_EVENTS];
    uint64_t rf[WMC_MAX_EVENTS];
    uint64_t co[WMC_MAX_EVENTS];
    uint64_t dep[WMC_MAX_EVENTS];
} WmcGraph;

typedef struct WmcEvalResult {
    int32_t prefix_closed;
    int32_t sc_consistent;
    int32_t model_consistent;
    int32_t weak_violation;
    int32_t has_data_race;
    int32_t verdict;
    uint64_t fr[WMC_MAX_EVENTS];
    uint8_t cert_sha256[32];
} WmcEvalResult;

/* CPU feature probe: bit 0 = compiled AVX-512F, bit 1 = runtime AVX-512F supported. */
WMC_API uint32_t wmc_cpu_features(void);

/* AVX-512F 64-event bitset transitive closure (Warshall with masked non-multiple tails). */
WMC_API int32_t wmc_tc_bitset64(const uint64_t* adj_in, int32_t n, uint64_t* tc_out);

/* Returns 1 iff adj_in has a directed cycle on 0..n-1, 0 if acyclic, -1 on invalid n. */
WMC_API int32_t wmc_has_cycle_bitset64(const uint64_t* adj_in, int32_t n);

/* O(delta) DRed incremental retraction: given base_adj, tc_old, and del_adj, computes exact TC(base \ del). */
WMC_API int32_t wmc_dred_retract_bitset64(
    const uint64_t* base_adj,
    const uint64_t* tc_old,
    const uint64_t* del_adj,
    int32_t n,
    uint64_t* tc_out
);

/* Full 6-model KAT (+ fail-closed RLX) execution graph evaluator + canonical SHA-256 cert digest. */
WMC_API int32_t wmc_eval_kat_graph(
    const WmcGraph* g,
    int32_t model_id,
    WmcEvalResult* out
);

/* Standalone FIPS 180-4 SHA-256 digest over arbitrary byte buffer. */
WMC_API void wmc_sha256(const uint8_t* data, uint64_t len, uint8_t out_digest[32]);

/* Quiescent AVX-512F batch transitive-closure benchmark: returns elapsed nanoseconds. */
WMC_API uint64_t wmc_bench_batch_tc(
    const uint64_t* graphs_flat,
    int32_t num_graphs,
    int32_t n,
    int32_t repeats,
    uint64_t* checksum_out
);

/* Quiescent AVX-512F batch KAT evaluation benchmark: returns elapsed nanoseconds. */
WMC_API uint64_t wmc_bench_batch_kat(
    const WmcGraph* graphs,
    const int32_t* model_ids,
    int32_t num_graphs,
    int32_t repeats,
    uint64_t* checksum_out
);

#ifdef __cplusplus
}
#endif

#endif /* WEAKMEMCERT_CORE_H */
