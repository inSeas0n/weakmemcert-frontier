import WeakMemCert

-- Negative control 03 (BUG2): Relaxed-write MP MUST fail if claimed stale-data-free under RA.
theorem neg_03_false_claim :
    WeakMemCert.modelConsistentBool .ra (WeakMemCert.mpGraph false true false) = false := by
  decide
