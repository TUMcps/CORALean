module

public import CORALean.NN.Theorems.VerifyFloatVerifiedOfLower
public import CORALean.Global.Float.Instances.Dyadic.Instances
public import CORALean.Global.Float.Instances.Dyadic.Theorems.ToRealDef
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The float set-based verification verifies an unsafe box at a guaranteed dtype

`SetBasedNet.verify` rounds every operation "up", as CORA.cpp's loop does at round-to-nearest. At
a dtype whose `Up` rounds up (`dyadic:2`, served as guaranteed), the lower bound (8) of a row,
`A c - Σ|A G| - b`, is rounded up too. With the identity network (`enclose` and `Φ` the identity),
the box `[1, 2]` and the unsafe set `(3/2) y ≤ 3/2`: the root is `c = 3/2`, `G = 1/2`; `A c = 9/4`
rounds up to `3`, `3 - 3/4` rounds up to `3`, so the bound is `3/2 > 0` and the run reports
`VERIFIED`, though the input `x = 1` has `(3/2) x ≤ 3/2`. The definition also ignores the error box
`enclose` returns; a sound verdict needs the bound rounded down, the error box read and the
refinement's rescaling rounded outward.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* the run verifies, yet an input of the box has its output in the unsafe set
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `m · 2^e` at two bits. -/
private abbrev aux_dy (m e : ℤ) : Dyadic 2 := ⟨m, e⟩

/-- One batch, two passes, no attack: the options of the run. -/
private def aux_opts : SetBasedNet.VerifyOptions (Dyadic 2) :=
  { batch := 1, maxIter := 2, halfHalf := false, append := true, zonotack := true,
    attackFirst := false, rootCheckFirst := false, maxCandidates := 1, pieces := 2, dims := 1,
    gradient := false, refineIter := 1, minMove := zero, passes := 1, margin := zero,
    project := false, smoothing := zero, offset := zero }

-- the strict test adds `2⁻⁶⁴`, sixty-four halvings deep, which `rfl` evaluates
set_option maxRecDepth 4096 in
/-- The run reports `VERIFIED` and no point: the root's lower bound `3/2` is above the margin. -/
private theorem aux_run_verified : -- --- CONCL ---
    (SetBasedNet.verify (fun Z => Z) (fun x => x) id [fun _ : Fin 1 => aux_dy 1 0]
        [fun _ => aux_dy 1 1] (fun _ _ _ : Fin 1 => aux_dy 3 (-1)) (fun _ _ => aux_dy 3 (-1))
        (fun _ => 0) aux_opts).verified = true ∧
      (SetBasedNet.verify (fun Z => Z) (fun x => x) id [fun _ : Fin 1 => aux_dy 1 0]
        [fun _ => aux_dy 1 1] (fun _ _ _ : Fin 1 => aux_dy 3 (-1)) (fun _ _ => aux_dy 3 (-1))
        (fun _ => 0) aux_opts).falsified = none := by -- --- PROOF ---
  exact SetBasedNet.verify_verified_of_lower _ _ _ _ _ _ _ _ _ rfl le_rfl one_le_two rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verify_verified_counterexample : -- --- CONCL ---
    ∃ (enclose : Zonotope (Vec (Dyadic 2) 1) → Zonotope (Vec (Dyadic 2) 1))
      (Φ : Vec (Dyadic 2) 1 → Vec (Dyadic 2) 1) (round32 : Dyadic 2 → Dyadic 2)
      (l u : Vec (Dyadic 2) 1) (A : Fin 1 → Mat (Dyadic 2) 1 1) (b : Fin 1 → Vec (Dyadic 2) 1)
      (pc : Fin 1 → ℕ) (o : SetBasedNet.VerifyOptions (Dyadic 2)),
      enclose = id ∧ Φ = id ∧ toReal (o.margin) = 0 ∧
      (SetBasedNet.verify enclose Φ round32 [l] [u] A b pc o).verified = true ∧
      (SetBasedNet.verify enclose Φ round32 [l] [u] A b pc o).falsified = none ∧
      ∃ x : Vec ℝ 1, (toReal (l 0) ≤ x 0 ∧ x 0 ≤ toReal (u 0)) ∧ pc 0 = 0 ∧
        toReal (A 0 0 0) * x 0 ≤ toReal (b 0 0) := by -- --- PROOF ---
  refine ⟨fun Z => Z, fun x => x, id, fun _ => aux_dy 1 0, fun _ => aux_dy 1 1,
    fun _ _ _ => aux_dy 3 (-1), fun _ _ => aux_dy 3 (-1), fun _ => 0, aux_opts, rfl, rfl, ?_,
    aux_run_verified.1, aux_run_verified.2, fun _ => 1, ?_, rfl, ?_⟩
  · exact toReal_zero
  · change (Dyadic.toReal (aux_dy 1 0) ≤ 1 ∧ 1 ≤ Dyadic.toReal (aux_dy 1 1))
    simp only [Dyadic.toReal_def]
    norm_num
  · change Dyadic.toReal (aux_dy 3 (-1)) * 1 ≤ Dyadic.toReal (aux_dy 3 (-1))
    simp

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
