import WeakMemCert

-- Negative control 08: Non-prefix-closed RLX model MUST fail if claimed prefix-closed/decidable.
theorem neg_08_false_claim :
    WeakMemCert.isPrefixClosedModel .rlxUnsafe = true := by
  decide
