module

public import CORALean.ContDynamics.LinearSys.Operations.BackReachPointFloat
public import CORALean.ContDynamics.LinearSys.Theorems.BackReachRowsFloatSound
public import CORALean.ContSet.Interval.Float.Theorems.HoldsRowsSound

@[expose] public section

/-!
# The float halfspaces hold every state that cannot avoid the target

Every state from which some disturbance reaches the target `C x ≤ d` at `N Δt` whatever the input
does, [1, Def. 6], lies in the polytope that `backReachPointFloat` returns, if the box `Y` is proved
to hold that polytope. Such a state `x` satisfies the computed rows up to `spread · ‖x‖`; if it were
larger than three times the box, a point between it and `z` would lie in the polytope and outside of
its box.

## Inputs
* `sys` – linear system
* `M` – computed exponential of a step
* `T` – computed integral of the exponential over a step
* `Δt` – step size
* `N` – number of steps
* `C` – normals of the target
* `d` – offsets of the target
* `B` – input matrix
* `cu` – center of the input set
* `Gu` – generators of the input set, as columns
* `E` – disturbance matrix
* `cw` – center of the disturbance set
* `Gw` – generators of the disturbance set, as columns
* `z` – a point of the result
* `Y` – box of the result

## Hypotheses
* `hΔt` – the step size is not negative

## Conclusion
* the exact backward set lies in the returned polytope if its box is proved

## References

* [1] [M. Wetzlinger and M. Althoff. "Backward Reachability Analysis of Perturbed Continuous-Time
      Linear Systems Using Set Propagation". IEEE Transactions on Automatic Control,
      2026.](../../../../../references/2026/wetzlinger-tac-backward-reachability.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace Set

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m p r q k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.backReachPointFloat_outer [ToRat 𝕋] (sys : LinearSys 𝕋 n) {M T : Mat 𝕋 n n}
    {Δt : 𝕋} {N : ℕ} {C : Mat 𝕋 k n} {d : Vec 𝕋 k} {B : Mat 𝕋 n m} {cu : Vec 𝕋 m}
    {Gu : Mat 𝕋 m p} {E : Mat 𝕋 n r} {cw : Vec 𝕋 r} {Gw : Mat 𝕋 r q} {z : Vec 𝕋 n}
    {Y : Interval (Vec 𝕋 n)} (hΔt : 0 ≤ toReal Δt) : -- --- CONCL ---
    ∀ R ∈ LinearSys.backReachPointFloat sys.A M T Δt N C d B cu Gu E cw Gw z Y,
      Y.holdsRows R.1 R.2 = true →
      sys.backReachSetForallExistsExact (S := ExactSet) (Icc 0 (N * toReal Δt))
          ((fun β : Vec ℝ p => toRealMat B *ᵥ (toRealVec cu + toRealMat Gu *ᵥ β)) '' Icc (-1) 1)
          ((fun β : Vec ℝ q => toRealMat E *ᵥ (toRealVec cw + toRealMat Gw *ᵥ β)) '' Icc (-1) 1)
          {x | ∀ i, (toRealMat C *ᵥ x) i ≤ toReal (d i)} (N * toReal Δt)
        ⊆ {x | ∀ i, (toRealMat R.1 *ᵥ x) i ≤ toReal (R.2 i)} := by -- --- PROOF ---
  intro R hR hY
  have hYs := Interval.holdsRows_sound hY
  simp only [LinearSys.backReachPointFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.guard_eq_some'] at hR
  obtain ⟨s, hs, -, hρ, -, hz, rfl⟩ := hR
  obtain ⟨hspread, hsound⟩ := sys.backReachRowsFloat_sound hΔt s hs
  intro x hx
  have hrows := fun i => (hsound x hx i).1
  -- 1. the box bounds the points of the polytope
  set ρ := maximum FloatOps.zero (maximumOver fun j =>
    maximum (absolute (Y.inf j)) (absolute (Y.sup j))) with hρdef
  set β := addUp (addUp ρ ρ) ρ with hβ
  have hρ0 : 0 < toReal ρ := by simpa [toReal_zero] using toReal_lt_of_ltStrict hρ
  have hβρ : 3 * toReal ρ ≤ toReal β := by
    have h1 := add_le_addUp ρ ρ
    have h2 := add_le_addUp (addUp ρ ρ) ρ
    linarith
  -- a point of the rows with their error lies in the box
  have hbox : ∀ w : Vec ℝ n, (∀ i, toRealMat s.normal i ⬝ᵥ w
      ≤ toReal (s.offset i) + toReal (s.spread i) * toReal β) → ‖w‖ ≤ toReal ρ := by
    intro w hw
    have hmem : w ∈ Y.toSet := hYs fun i => (hw i).trans
      ((add_le_add_right (mul_le_mulUp _ _) _).trans (add_le_addUp _ _))
    refine (pi_norm_le_iff_of_nonneg hρ0.le).mpr fun j => ?_
    rw [Real.norm_eq_abs, hρdef, toReal_maximum]
    refine le_trans ?_ ((le_maximumOver _ j).trans (le_max_right _ _))
    rw [toReal_maximum, toReal_absolute, toReal_absolute]
    exact abs_le_max_abs_abs (hmem j).1 (hmem j).2
  have hzs : ∀ i, toRealMat s.normal i ⬝ᵥ toRealVec z ≤ toReal (s.offset i) := fun i =>
    ((Finset.sum_le_sum fun j _ => mul_le_mulUp _ _).trans (sum_le_sumUp _)).trans
      (toReal_le_of_le (hz i))
  have hzn := hbox (toRealVec z) fun i => (hzs i).trans
    (le_add_of_nonneg_right (mul_nonneg (hspread i) (by linarith)))
  -- 2. a state beyond three times the box has a point of the polytope outside the box before it
  have hxβ : ‖x‖ ≤ toReal β := by
    by_contra hlt
    rw [not_le] at hlt
    have hx0 : 0 < ‖x‖ := by linarith
    set t := toReal β / ‖x‖ with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hx0.le
    have ht1 : t ≤ 1 := (div_le_one hx0).mpr hlt.le
    have htx : t * ‖x‖ = toReal β := div_mul_cancel₀ _ hx0.ne'
    have hw := hbox ((1 - t) • toRealVec z + t • x) fun i => by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (hzs i) (sub_nonneg.mpr ht1)
      have h2 := mul_le_mul_of_nonneg_left (hrows i) ht0
      have h3 : t * (toReal (s.offset i) + toReal (s.spread i) * ‖x‖)
          = t * toReal (s.offset i) + toReal (s.spread i) * toReal β := by rw [← htx]; ring
      rw [h3] at h2
      linarith
    -- the triangle inequality
    have h1 : ‖t • x‖ ≤ ‖(1 - t) • toRealVec z + t • x‖ + ‖(1 - t) • toRealVec z‖ := by
      have h := norm_sub_le ((1 - t) • toRealVec z + t • x) ((1 - t) • toRealVec z)
      rwa [add_sub_cancel_left] at h
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0,
      abs_of_nonneg (sub_nonneg.mpr ht1), htx] at h1
    have h2 : (1 - t) * ‖toRealVec z‖ ≤ 1 * toReal ρ :=
      mul_le_mul (by linarith) hzn (norm_nonneg _) zero_le_one
    linarith
  -- 3. so its rows hold with the offsets returned
  intro i
  refine (hrows i).trans ((add_le_add_right (le_trans ?_ (mul_le_mulUp _ _)) _).trans
    (add_le_addUp _ _))
  exact mul_le_mul_of_nonneg_left hxβ (hspread i)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
