module

public import CORALean.Global.Tensor

@[expose] public section

/-!
# A run of the float attack of verify

What `Float.SetBasedNet.verifyPgd` returns, as CORA.cpp's `AttackResult` and its test record: the
confirmed point and its output, the counts of steps, network evaluations and confirm checks, every
descent of the run (per row its last point, its best point and its best loss, `none` for none
yet, CORA.cpp's infinity), and how many of the draws supplied from outside it took.
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The result and the record of one run on inputs of `n` and outputs of `k`. -/
structure SetBasedNet.PgdRun (𝕋 : Type) (n k : ℕ) where
  /-- The confirmed point and its output. -/
  found : Option (Vec 𝕋 n × Vec 𝕋 k)
  /-- The steps (`iterations`), the rows of the steps (`evaluations`), the confirm checks
  (`candidates`). -/
  iterations : ℕ
  evaluations : ℕ
  candidates : ℕ
  /-- Every descent in order: per row the last point, the best point and the best loss. -/
  descents : List (Array (Vector 𝕋 n) × Array (Vector 𝕋 n) × Array (Option 𝕋))
  /-- The draws taken so far. -/
  drawn : ℕ

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
