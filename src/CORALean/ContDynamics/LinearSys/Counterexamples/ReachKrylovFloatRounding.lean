module

public import CORALean.ContDynamics.LinearSys.Operations.ReachKrylovFloat
public import CORALean.ContSet.Zonotope.Float.Theorems.MemToSetIffContainsAt
public import CORALean.Global.Float.Instances.IEEE.Instances
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import all Init.Data.Array.Basic

@[expose] public section

/-!
# `LinearSys.reachKrylovFloat` is no enclosure at a guaranteed dtype: a counterexample

It repeats CORA.cpp's Krylov steps and keeps no rounding error: every zonotope has the error box
`0`, every product is `mulUp`, an upper bound only at a sound dtype. At `ieee:binary64`: `ẋ = 0`,
`y = c x`, `x(0) = c = 1 + 2⁻⁵²`, one step `Δt = 1`, every input exact (`|v| = c`, `V = 1`,
`H = 0`, `F = 0`, error `0`, no input, exponentials `e^M` exactly). The time-point set is the
point `c · c` rounded up, which misses `y(1) = c²`. So no theorem, with or without hypotheses on
the windows and exponentials given, makes it sound at a guaranteed dtype; the op stays at
`nearest` (`DtypeOps.requireUnguaranteed`). A sound version needs the rounding of every product in
an error box, and `A` in the request to check the Krylov data against.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* the exponentials given are exact, and the first time-point set misses `y(1)`
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A run of one step whose time-point set has no generators, center `m · 2⁻⁵²` and error box `0`
has that form. -/
private theorem LinearSys.aux_onePoint {o : Option (List (Zonotope (Vec (IEEE .binary64) 1) ×
    Zonotope (Vec (IEEE .binary64) 1)))} {m : ℤ}
    (h : (match o with
      | some [(tp, _)] => tp.h == 0 && (tp.c 0).mantissa == m && (tp.c 0).exponent == -52 &&
          (tp.I_error.inf 0).mantissa == 0 && (tp.I_error.sup 0).mantissa == 0
      | _ => false) = true) : -- --- CONCL ---
    ∃ tp ti, o = some [(tp, ti)] ∧ ∀ x : Vec ℝ 1, x ∈ tp.toSet →
      x 0 = (m : ℝ) * ((2 : ℚ) ^ (-52 : ℤ) : ℚ) := by -- --- PROOF ---
  rcases o with _ | _ | ⟨⟨⟨hh, c, G, I⟩, ti⟩, _ | _⟩ <;> simp at h
  obtain ⟨⟨⟨⟨rfl, hm⟩, hex⟩, hi⟩, hs⟩ := h
  refine ⟨_, ti, rfl, fun x hx => ?_⟩
  obtain ⟨β, -, e, he, hxe⟩ := Zonotope.mem_toSet_iff_containsAt.1 hx
  -- the error box is `[0, 0]`, the center `m · 2⁻⁵²`
  simp [Interval.toSet, Interval.nominal, CORALean.Real.Interval.toSet] at he
  change toReal (I.inf 0) ≤ e 0 ∧ e 0 ≤ toReal (I.sup 0) at he
  have hread : ∀ y : IEEE .binary64, toReal y = (y.mantissa : ℝ) * ((2 : ℚ) ^ y.exponent : ℚ) :=
    fun _ => rfl
  rw [hread, hread, hi, hs] at he
  have h0 := hxe 0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h0
  rw [h0, hread, hm, hex]
  simp at he
  linarith [he.1, he.2]


/-- The data of the counterexample (the statement's `S`). -/
private def LinearSys.aux_S : LinearSys.KrylovStepsIn (IEEE .binary64) 1 1 :=
  let c : IEEE .binary64 := ⟨2 ^ 52 + 1, -52⟩
  let zero₁ : Interval (Vec (IEEE .binary64) 1) := ⟨fun _ => zero, fun _ => zero⟩
  { C := fun _ _ => c
    R0 := ⟨0, fun _ => c, Fin.elim0, zero₁⟩
    RV := ⟨0, fun _ => zero, Fin.elim0, zero₁⟩
    vectors := [some [⟨1, fun _ _ => one, fun _ _ => zero, c,
      ⟨fun _ _ => zero, fun _ _ => zero⟩, zero, 1⟩]]
    inputSpaces := [none]
    constant := ⟨0, fun _ j => j.elim0, fun i => i.elim0, fun _ j => j.elim0,
      ⟨fun i => i.elim0, fun i => i.elim0⟩, zero, false⟩
    times := [one] }

/-- The exponentials of the counterexample (the statement's `expm`). -/
private def LinearSys.aux_expm (k : ℕ) (M : Mat (IEEE .binary64) k k) :
    Option (Mat (IEEE .binary64) k k) :=
  if (List.finRange k).all fun i => (List.finRange k).all fun j =>
      le (M i j) zero && le zero (M i j)
    then some fun i j => if i = j then one else zero else none

/-- The run of the counterexample, evaluated. -/
private theorem LinearSys.aux_run : -- --- CONCL ---
    (match LinearSys.reachKrylovFloat LinearSys.aux_S one 1 LinearSys.aux_expm with
      | some [(tp, _)] => tp.h == 0 && (tp.c 0).mantissa == 4503599627370499 &&
          (tp.c 0).exponent == -52 && (tp.I_error.inf 0).mantissa == 0 &&
          (tp.I_error.sup 0).mantissa == 0
      | _ => false) = true := by -- --- PROOF ---
  -- evaluated: `Array.ofFn`'s body is imported (`import all`)
  exact rfl


-- =======================================  MAIN THEOREM  ======================================= --

/-- At `ieee:binary64`, `ẋ = 0`, `y = c x`, `x(0) = c = 1 + 2⁻⁵²`, one step of `1`, from exact
Krylov data and exact exponentials, the time-point set `{c · c rounded up}` misses `y(1) = c²`. -/
theorem LinearSys.reachKrylovFloat_rounding_counterexample : -- --- CONCL ---
    let c : IEEE .binary64 := ⟨2 ^ 52 + 1, -52⟩
    let zero₁ : Interval (Vec (IEEE .binary64) 1) := ⟨fun _ => zero, fun _ => zero⟩
    let S : LinearSys.KrylovStepsIn (IEEE .binary64) 1 1 :=
      { C := fun _ _ => c
        R0 := ⟨0, fun _ => c, Fin.elim0, zero₁⟩
        RV := ⟨0, fun _ => zero, Fin.elim0, zero₁⟩
        -- `|v| = c`, `V = 1`, `H = 0`, `F = 0`, error `0`, one step
        vectors := [some [⟨1, fun _ _ => one, fun _ _ => zero, c,
          ⟨fun _ _ => zero, fun _ _ => zero⟩, zero, 1⟩]]
        inputSpaces := [none]
        constant := ⟨0, fun _ j => j.elim0, fun i => i.elim0, fun _ j => j.elim0,
          ⟨fun i => i.elim0, fun i => i.elim0⟩, zero, false⟩
        times := [one] }
    -- the identity, for a matrix that reads `0`
    let expm : (k : ℕ) → Mat (IEEE .binary64) k k → Option (Mat (IEEE .binary64) k k) :=
      fun k M => if (List.finRange k).all fun i => (List.finRange k).all fun j =>
          le (M i j) zero && le zero (M i j)
        then some fun i j => if i = j then one else zero else none
    (∀ k (M E : Mat (IEEE .binary64) k k), expm k M = some E →
        toRealMat E = exp (toRealMat M)) ∧
      ∃ tp ti, LinearSys.reachKrylovFloat S one 1 expm = some [(tp, ti)] ∧
        (fun _ => toReal c * toReal c) ∉ tp.toSet := by -- --- PROOF ---
  intro c zero₁ S expm
  refine ⟨fun k M E h => ?_, ?_⟩
  -- the exponentials: `M` reads `0`, `E` is the identity
  · simp only [expm] at h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    have hM : toRealMat M = 0 := by
      funext i j
      simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true, forall_const] at hz
      have h1 := toReal_le_of_le (hz i j).1
      have h2 := toReal_le_of_le (hz i j).2
      rw [toReal_zero] at h1 h2
      exact le_antisymm h1 h2
    rw [hM, exp_zero]
    funext i j
    simp only [toRealMat, Matrix.one_apply]
    split_ifs <;> simp [toReal_one, toReal_zero]
  -- the run, evaluated: one step, the point `(2⁵² + 3) · 2⁻⁵²`
  · obtain ⟨tp, ti, hrun, hpt⟩ := LinearSys.aux_onePoint (m := 4503599627370499)
      (o := LinearSys.reachKrylovFloat LinearSys.aux_S one 1 LinearSys.aux_expm) LinearSys.aux_run
    have hS : S = LinearSys.aux_S := rfl
    have hE : expm = LinearSys.aux_expm := rfl
    rw [← hS, ← hE] at hrun
    refine ⟨tp, ti, hrun, fun hx => ?_⟩
    have h := hpt _ hx
    simp only [c, toReal] at h
    norm_num [IEEE.toReal, IEEE.toDyadic, Dyadic.toReal] at h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --