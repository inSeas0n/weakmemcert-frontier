import WeakMemCert

-- Negative control 04 (BUG3): All Rel/Acq IRIW MUST fail if claimed SC-robust under RA.
theorem neg_04_false_claim :
    WeakMemCert.modelConsistentBool .ra (WeakMemCert.iriwGraph false) = false := by
  decide
