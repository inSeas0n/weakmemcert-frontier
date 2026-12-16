import WeakMemCert

-- Negative control 07: Unfenced W->W MP under PSO MUST fail if claimed SC-robust.
theorem neg_07_false_claim :
    WeakMemCert.modelConsistentBool .pso (WeakMemCert.mpGraph false false false) = false := by
  decide
