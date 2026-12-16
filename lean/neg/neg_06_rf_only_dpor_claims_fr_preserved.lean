import WeakMemCert

-- Negative control 06 (BUG5): RF-only DPOR MUST fail if claiming fr is unchanged when co flips.
theorem neg_06_false_claim :
    WeakMemCert.matGet
      (WeakMemCert.deriveFrMat 4
        (WeakMemCert.edgesToMat 4 WeakMemCert.bug5GraphA.rf)
        (WeakMemCert.edgesToMat 4 WeakMemCert.bug5GraphA.co)) 2 3 =
    WeakMemCert.matGet
      (WeakMemCert.deriveFrMat 4
        (WeakMemCert.edgesToMat 4 WeakMemCert.bug5GraphB.rf)
        (WeakMemCert.edgesToMat 4 WeakMemCert.bug5GraphB.co)) 2 3 := by
  decide
