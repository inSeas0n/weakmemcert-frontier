import WeakMemCert

-- Negative control 10 (ATK-12): Forged DRed retraction claiming cycle gone when alt path persists.
theorem neg_10_false_claim :
    WeakMemCert.dredHasCycle WeakMemCert.diamondAltCycleEdges WeakMemCert.diamondDeleteOne 3 = false := by
  decide
