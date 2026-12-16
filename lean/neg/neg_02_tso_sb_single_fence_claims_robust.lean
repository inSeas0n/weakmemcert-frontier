import WeakMemCert

-- Negative control 02 (BUG1b): Single-fence SB MUST fail if claimed SC-robust under TSO.
theorem neg_02_false_claim :
    WeakMemCert.modelConsistentBool .tso (WeakMemCert.sbGraph true false) = false := by
  decide
