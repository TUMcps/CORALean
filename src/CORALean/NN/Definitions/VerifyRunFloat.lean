module

public import CORALean.Global.Tensor

@[expose] public section

/-!
# A run of the float set-based verification

What `Float.SetBasedNet.verify` returns: the verdict of [1, Alg. 1] (`FALSIFIED` with the
confirmed point and its output, `VERIFIED` when the queue ran empty, else `UNKNOWN`), every batch
the loop took (each set's center, radius and case, and the lower bounds of the rows of the
unsafe polytopes over its output zonotope, polytope by polytope), and CORA.cpp's counts of the
run.

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       03-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The verdict, the batches and the counts of one run on inputs of `n` and outputs of `k`. -/
structure SetBasedNet.VerifyRun (𝕋 : Type) (n k : ℕ) where
  /-- `FALSIFIED(x̃)`: the confirmed point and its output. -/
  falsified : Option (Vec 𝕋 n × Vec 𝕋 k)
  /-- `VERIFIED`: the queue ran empty. -/
  verified : Bool
  /-- The batches in order: per set its center, radius, case, lower bounds, and the rows' bounds of
  the steps on the slopes. -/
  batches : List (List (Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋 × List (Array 𝕋)))
  /-- The batches of the last branch and bound (`iterations`). -/
  iterations : ℕ
  /-- The sets of all batches (`boxes`). -/
  boxes : ℕ
  /-- The sets the check verified (`check_verified`). -/
  checkVerified : ℕ
  /-- The children the refinement left empty (`empty_children`). -/
  emptyChildren : ℕ
  /-- The point children, checked and dropped (`point_children`). -/
  pointChildren : ℕ
  /-- The children refined (`refined_children`). -/
  refinedChildren : ℕ
  /-- The longest queue of the last branch and bound (`queue_peak`). -/
  queuePeak : ℕ

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
