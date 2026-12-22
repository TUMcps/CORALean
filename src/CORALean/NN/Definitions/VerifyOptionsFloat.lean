module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# The options of the float set-based verification

What `Float.SetBasedNet.verify` reads of CORA.cpp's `NnVerifyOptions` at the bounding
`"conzonotope"` (CORA's `neuralNetwork/verify`, [1, Alg. 1]), under CORA's names where they
exist: the queue (`mini_batch_size`, `max_verif_iter`, `verify_dequeue_type`,
`verify_enqueue_type`), the falsification (`bab_falsification_method`, `falsification_order` with
the attack `zonotack`, `root_check_first`, `max_candidates`), the input splits (`num_splits`,
`num_dimensions`, `input_split_heuristic`) and the refinement of [1, Prop. 2]
(`refinement_max_iter`, `refinement_min_move`, `polytope_bound_approx_max_iter`,
`fourier_motzkin_order`, `verified_margin`, `project_stale_factors`), and two constants.

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       03-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The options of CORA.cpp's verify that its float loop reads. -/
structure SetBasedNet.VerifyOptions (𝕋 : Type) where
  /-- `mini_batch_size`, the sets of one batch at most (at least one). -/
  batch : ℕ
  /-- `max_verif_iter`, the batches at most. -/
  maxIter : ℕ
  /-- `verify_dequeue_type` `"half-half"`, half of a batch from the back; else `"front"`. -/
  halfHalf : Bool
  /-- `verify_enqueue_type` `"append"`; else `"prepend"`. -/
  append : Bool
  /-- `bab_falsification_method` `"zonotack"`, the vertices (9); else `"center"`. -/
  zonotack : Bool
  /-- `falsification_order` `"attack-first"`; else `"bound-first"`. -/
  attackFirst : Bool
  /-- `root_check_first`: at attack-first, one batch of the bounding before the attack. -/
  rootCheckFirst : Bool
  /-- `max_candidates`, the confirm checks per check of candidates. -/
  maxCandidates : ℕ
  /-- `num_splits`, the pieces of a split. -/
  pieces : ℕ
  /-- `num_dimensions`, the input dimensions split per set. -/
  dims : ℕ
  /-- `input_split_heuristic` `"zono-norm-gradient"` with the slopes held; else `"input-radius"`. -/
  gradient : Bool
  /-- `refinement_max_iter`, the passes of [1, Prop. 2] per set, plus one. -/
  refineIter : ℕ
  /-- `refinement_min_move`, the move of a factor box that ends its passes. -/
  minMove : 𝕋
  /-- `polytope_bound_approx_max_iter`, the passes of [1, Prop. 3]. -/
  passes : ℕ
  /-- `fourier_motzkin_order` `"cora"`: a row's sum less its term; else `"coralean"`, the sum of the
  other terms. -/
  rowSum : Bool
  /-- `verified_margin`, what a row's lower bound must exceed. -/
  margin : 𝕋
  /-- `project_stale_factors`, read by `verifyCora` only: `verify` projects on every pass. -/
  project : Bool
  /-- `kFradSmoothing`, under the root of the F-radius. -/
  smoothing : 𝕋
  /-- `kHeuristicGradient`, CORA's offset of a gradient score. -/
  offset : 𝕋

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
