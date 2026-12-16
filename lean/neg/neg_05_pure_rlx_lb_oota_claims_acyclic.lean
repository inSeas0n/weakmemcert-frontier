import WeakMemCert

-- Negative control 05 (BUG4): Pure RLX LB/OOTA MUST fail if claimed forbidden by RLX.
theorem neg_05_false_claim :
    WeakMemCert.modelConsistentBool .rlxUnsafe WeakMemCert.lbGraph = false := by
  decide
