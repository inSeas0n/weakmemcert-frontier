import WeakMemCert

-- Negative control 01 (BUG1): Unfenced SB MUST fail if claimed SC-robust under TSO.
theorem neg_01_false_claim :
    WeakMemCert.modelConsistentBool .tso (WeakMemCert.sbGraph false false) = false := by
  decide
