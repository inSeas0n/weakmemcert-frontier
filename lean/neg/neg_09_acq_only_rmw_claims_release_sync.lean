import WeakMemCert

-- Negative control 09: Partial Acquire-only RMW MUST fail if claiming Release sync under RA.
theorem neg_09_false_claim :
    WeakMemCert.modelConsistentBool .ra
      (WeakMemCert.keymendHandshakeGraph .acquire .acquire) = false := by
  decide
