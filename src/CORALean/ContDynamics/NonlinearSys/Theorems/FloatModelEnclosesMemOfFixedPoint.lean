module

public import CORALean.ContDynamics.NonlinearSys.Definitions.FloatModel
public import CORALean.ContDynamics.NonlinearSys.Operations.DomHull
public import CORALean.ContDynamics.NonlinearSys.Theorems.IsTrajectoryMemOfFixedPoint
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Theorems.IsCompact
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# A closed set in a box that holds the dominated runs holds the run of the enclosed system

`IsTrajectory.mem_of_fixedPoint` needs the field Lipschitz in the state near the set `K`. For a
system enclosed by a float model, `Encloses.lipschitz_near` gives it around any box `Ω` that holds
`K` and on which the model holds: a little beyond the box, not on a box of fixed margin, since the
domain of a partial function may end there. The set `K` of the error loops is the window of a linear
step (`Rmax`) or, for polynomial zonotopes, its decomposition `x✱ + Rdelta + Rdiff`.

## Inputs
* `fm` – float model
* `sys` – system
* `Δt` – window length
* `R` – start set
* `V` – input set of the linear step
* `K` – set holding the dominated runs
* `U` – input zonotope
* `Ω` – box holding `K`
* `A` – state matrix
* `xs` – expansion point
* `x` – state signal
* `u` – input signal
* `y` – output signal

## Hypotheses
* `h` – model encloses system
* `hΔt` – window length nonnegative
* `hD` – the model holds on `Ω` and `U`, joined with the expansion point
* `hVb` – `V` bounded
* `hVne` – `V` nonempty
* `hKc` – `K` closed
* `hKΩ` – `Ω` holds `K`
* `hdom` – `K` holds every run of every system whose field less `A (x - x✱)` stays in `V`
* `hK` – the field of `sys` less `A (x - x✱)` lies in `V` on `K`
* `traj` – `x` is a run of `sys` from `R` under inputs in `U`

## Conclusion
* the run stays in `K`
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       12-November-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A closed set in a box, holding every run of every system dominated by the linear step
with input `V`, holds every run of an enclosed system whose field less `A (x - x✱)` lies in `V` on
the set. -/
theorem NonlinearSys.FloatModel.Encloses.mem_of_fixedPoint
    {fm : NonlinearSys.FloatModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {R V K : Set (Vec ℝ n)} {U : Zonotope (Vec 𝕋 m)}
    {Ω : Interval (Vec 𝕋 n)} (A : Mat ℝ n n) {xs : Vec 𝕋 n} (hD : fm.domHull Ω xs U = true)
    (hVb : Bornology.IsBounded V) (hVne : V.Nonempty) (hKc : IsClosed K)
    (hKΩ : K ⊆ Ω.toSet)
    (hdom : ∀ (m' : ℕ) (sys' : NonlinearSys n m') (U' : Set (Vec ℝ m')) (x' : ℝ → Vec ℝ n)
        (u' : ℝ → Vec ℝ m') (y' : ℝ → Vec ℝ sys'.q),
        sys'.IsTrajectory (S := ExactSet) (Set.Icc 0 Δt) R U' x' u' y' →
        (∀ t ∈ Set.Icc 0 Δt, sys'.f (x' t) (u' t) - A *ᵥ (x' t - toRealVec xs) ∈ V) →
        ∀ t ∈ Set.Icc 0 Δt, x' t ∈ K)
    (hK : ∀ y ∈ K, ∀ v ∈ U.toSet, sys.f y v - A *ᵥ (y - toRealVec xs) ∈ V)
    {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q}
    (traj : sys.IsTrajectory (S := ExactSet) (Set.Icc 0 Δt) R U.toSet x u y) : -- --- CONCL ---
    ∀ t ∈ Set.Icc 0 Δt, x t ∈ K := by -- --- PROOF ---
  -- the boxes joined with the expansion point hold the boxes
  have hhull : ∀ {k : ℕ} (I : Interval (Vec 𝕋 k)) (v : Vec 𝕋 k), I.toSet ⊆
      (⟨fun i => minimum (I.inf i) (v i), fun i => maximum (I.sup i) (v i)⟩ :
        Interval (Vec 𝕋 k)).toSet := fun I v y hy i => by
    show toReal (minimum (I.inf i) (v i)) ≤ y i ∧ y i ≤ toReal (maximum (I.sup i) (v i))
    rw [toReal_minimum, toReal_maximum]
    exact ⟨min_le_of_left_le (hy i).1, le_max_of_le_left (hy i).2⟩
  -- the field is Lipschitz in the state a little beyond them
  obtain ⟨r, hr, L, hL0, hL⟩ := h.lipschitz_near _ _ ((Bool.and_eq_true _ _).mp hD).2
  exact NonlinearSys.IsTrajectory.mem_of_fixedPoint (sys := sys) hΔt (K := K)
    (N := Metric.thickening r _) A (toRealVec xs) hVb hVne hKc hr
    (fun y hy z hz => Metric.mem_thickening_iff.mpr ⟨y, hhull Ω xs (hKΩ hy), hz⟩) hL0
    (fun y hy y' hy' v hv => hL y hy y' hy' v
      (hhull U.interval U.c (Zonotope.interval_contains U hv))) hdom hK traj

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
