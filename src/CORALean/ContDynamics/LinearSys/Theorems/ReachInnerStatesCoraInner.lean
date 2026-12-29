module

public import CORALean.ContDynamics.LinearSys.Definitions.ReachSetExact
public import CORALean.ContDynamics.LinearSys.Operations.ReachInnerCora
public import CORALean.ContDynamics.LinearSys.Theorems.ExpIntegralMemInputReach
public import CORALean.ContDynamics.LinearSys.Theorems.ReachSetExactAddEq
public import CORALean.ContDynamics.LinearSys.Theorems.ReachSetExactSuperset
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceUnderApproxSumCoraReal
public import CORALean.ContSet.Zonotope.Real.Theorems.CenterMemToSet
public import CORALean.ContSet.Zonotope.Real.Theorems.IsBounded
public import CORALean.ContSet.Zonotope.Real.Theorems.MtimesExact
public import CORALean.ContSet.Zonotope.Real.Theorems.PlusExact

@[expose] public section

/-!
# CORA's inner reachable sets of a linear system are inside the exact ones

`reachInnerCora` maps each set by `e^{AΔt}`, adds `T B U`, reduces the sum by
`reduceUnderApproxSumCora` and maps the sets by `C`. Over the reals, with `e^{AΔt}` and
`T = ∫₀^Δt e^{As} ds` exact, the set at index `i` holds only outputs of states that the system
reaches at `t = iΔt`: the float zonotope operations
round nothing there, an input held over a step is one of the admissible inputs, and the reduction
only takes points away.

## Inputs
* `sys` – linear system, `A` its system matrix
* `Δt` – step length
* `B` – input matrix
* `X0` – initial set, its error box zero
* `U` – input set, its error box zero; `none` for a system without input
* `Q` – the input set in the coordinates of the state
* `p` – output dimension
* `C` – output matrix
* `ρ` – zonotope order
* `k` – number of steps

## Hypotheses
* `hΔt` – step length positive
* `hX0` – the initial set has no rounding error
* `hU` – the input set has no rounding error
* `hQ` – `Q` is `B U`, or the origin without an input set

## Conclusion
* every set of the run lies in the image under `C` of the exact reachable set at its time
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Real FloatOps
open Matrix Pointwise ContSet ContSetLike Scalar NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The box `[0, 0]`. -/
private def aux_zero (n : ℕ) : CORALean.Float.Interval (Vec ℝ n) := ⟨fun _ => 0, fun _ => 0⟩

/-- Over the reals the rounded sum is the sum. -/
private theorem aux_sumDown : ∀ {k : ℕ} (f : Fin k → ℝ), sumDown f = ∑ i, f i
  | 0, _ => by simp [sumDown, FloatOps.zero]
  | k + 1, f => by
    rw [sumDown, Fin.sum_univ_succ, aux_sumDown]
    rfl

/-- Over the reals the sum rounded up is the sum as well. -/
private theorem aux_sumUp : ∀ {k : ℕ} (f : Fin k → ℝ), sumUp f = ∑ i, f i
  | 0, _ => by simp [sumUp, FloatOps.zero]
  | k + 1, f => by
    rw [sumUp, Fin.sum_univ_succ, aux_sumUp]
    rfl

/-- Over the reals the rounded matrix-vector product is the product. -/
private theorem aux_mulVec {p : ℕ} (M : Mat ℝ p n) (v : Vec ℝ n) : mulVecDown M v = M *ᵥ v := by
  funext i
  exact aux_sumDown _

/-- Over the reals the rounded matrix product is the product. -/
private theorem aux_matMul {p q : ℕ} (M : Mat ℝ p n) (N : Mat ℝ n q) : matMulDown M N = M * N := by
  funext i j
  exact aux_sumDown _

/-- Over the reals a mapped zonotope without error is the exact image, without error. -/
private theorem aux_mtimes {p : ℕ} (M : Mat ℝ p n) (Z : CORALean.Float.Zonotope (Vec ℝ n))
    (hZ : Z.I_error = aux_zero n) : -- --- CONCL ---
    (CORALean.Float.Zonotope.mtimes M Z).I_error = aux_zero p ∧
      (CORALean.Float.Zonotope.mtimes M Z).nominal
        = CORALean.Real.Zonotope.mtimes M Z.nominal := by -- --- PROOF ---
  constructor
  -- the hull of the zero box and both residuals are zero
  · have hdiff : ∀ i j, matMulDiff M (fun i j => Z.G j i) i j = 0 := fun i j => by
      change subUp (dotUp (M i) _) (dotDown (M i) _) = 0
      rw [show dotUp (M i) (fun l => Z.G j l) = ∑ l, M i l * Z.G j l from aux_sumUp _,
        show dotDown (M i) (fun l => Z.G j l) = ∑ l, M i l * Z.G j l from aux_sumDown _]
      exact sub_self _
    have hup : mulVecUp M Z.c = mulVecDown M Z.c := by
      funext i
      exact (aux_sumUp _).trans (aux_sumDown _).symm
    -- so the radius of the generators' error is zero, and with it every box
    have hrad : radius (matMulDiff M fun i j => Z.G j i) = fun _ => (0 : ℝ) := by
      funext i
      refine (aux_sumUp _).trans (Finset.sum_eq_zero fun j _ => ?_)
      rw [hdiff]
      exact max_eq_left (by change -(0 : ℝ) ≤ 0; simp) |>.trans rfl
    simp only [CORALean.Float.Zonotope.mtimes, hZ, Zonotope.mtimesResidual, hup,
      Zonotope.generatorError, hrad]
    unfold CORALean.Float.Interval.plus CORALean.Float.Interval.mtimes
      CORALean.Float.Interval.residual CORALean.Float.Interval.symmetric aux_zero
    congr 1 <;> funext i
    all_goals
      simp only [aux_sumDown, aux_sumUp]
      change (∑ _k : Fin n, _) + _ = (0 : ℝ)
      simp [FloatOps.mulDown, FloatOps.mulUp, FloatOps.minimum, FloatOps.maximum, Float.subDown,
        Float.subUp, FloatOps.addDown, FloatOps.addUp, FloatOps.neg]
    all_goals simp [Vector.get]
  -- the nominal part is mapped exactly
  · change (⟨Z.h, mulVecDown M Z.c, fun j => mulVecDown M (Z.G j)⟩ :
      CORALean.Real.Zonotope (Vec ℝ p)) = ⟨Z.h, M *ᵥ Z.c, fun j => M *ᵥ Z.G j⟩
    simp only [aux_mulVec]

/-- Over the reals the sum of two zonotopes without error is the exact sum, without error. -/
private theorem aux_plus (Z₁ Z₂ : CORALean.Float.Zonotope (Vec ℝ n))
    (h₁ : Z₁.I_error = aux_zero n) (h₂ : Z₂.I_error = aux_zero n) : -- --- CONCL ---
    (Z₁.plus Z₂).I_error = aux_zero n ∧
      (Z₁.plus Z₂).nominal
        = CORALean.Real.Zonotope.plus Z₁.nominal Z₂.nominal := by -- --- PROOF ---
  constructor
  · simp only [CORALean.Float.Zonotope.plus, h₁, h₂, Zonotope.centerResidual]
    unfold CORALean.Float.Interval.plus CORALean.Float.Interval.residual aux_zero
    congr 1 <;> funext i
    all_goals
      simp [Float.subDown, Float.subUp, FloatOps.addDown, FloatOps.addUp, FloatOps.neg]
  · rfl

/-- One step of the run: the set stays without error and inside the exact set one step later. -/
private theorem aux_step (sys : LinearSys ℝ n) {Δt t : ℝ} (hΔt : 0 < Δt) (ht : 0 ≤ t)
    (R₀ Q : CORALean.Real.Zonotope (Vec ℝ n)) (V : Option (CORALean.Float.Zonotope (Vec ℝ n)))
    (hV : ∀ W ∈ V, W.I_error = aux_zero n ∧
      W.nominal.toSet
        ⊆ (CORALean.Real.MatExp.expIntegral (Scalar.toRealMat sys.A) Δt *ᵥ ·) '' Q.toSet)
    (h0 : V = none → (0 : Vec ℝ n) ∈ Q.toSet) (ρ : ℕ)
    (X : CORALean.Float.Zonotope (Vec ℝ n)) (hX : X.I_error = aux_zero n)
    (hsub : X.nominal.toSet ⊆ sys.reachSetExact (S := 𝒵) (Set.Icc 0 t) R₀ Q t)
    (Y : CORALean.Float.Zonotope (Vec ℝ n))
    (hY : Y = Zonotope.reduceUnderApproxSumCora
      (match V with
        | none => CORALean.Float.Zonotope.mtimes (exp (Δt • Scalar.toRealMat sys.A)) X
        | some W =>
          (CORALean.Float.Zonotope.mtimes (exp (Δt • Scalar.toRealMat sys.A)) X).plus W)
      ρ) : -- --- CONCL ---
    Y.I_error = aux_zero n ∧
      Y.nominal.toSet
        ⊆ sys.reachSetExact (S := 𝒵) (Set.Icc 0 (t + Δt)) R₀ Q (t + Δt) := by -- --- PROOF ---
  set E := exp (Δt • Scalar.toRealMat sys.A) with hE
  obtain ⟨m1, m2⟩ := aux_mtimes E X hX
  set S := (match V with
    | none => CORALean.Float.Zonotope.mtimes E X
    | some W => (CORALean.Float.Zonotope.mtimes E X).plus W) with hS
  -- the sum before the reduction: no error, and its points one step later
  have hsum : S.I_error = aux_zero n ∧ S.nominal.toSet ⊆
      (fun y => E *ᵥ y) '' sys.reachSetExact (S := 𝒵) (Set.Icc 0 t) R₀ Q t
        + sys.inputReach (S := 𝒵) Q Δt := by
    have himage : (CORALean.Float.Zonotope.mtimes E X).nominal.toSet
        ⊆ (fun y => E *ᵥ y) '' sys.reachSetExact (S := 𝒵) (Set.Icc 0 t) R₀ Q t := by
      rw [m2, show (CORALean.Real.Zonotope.mtimes E X.nominal).toSet
          = (E *ᵥ ·) '' X.nominal.toSet from (CORALean.Real.Zonotope.mtimes_exact _ _).symm]
      exact Set.image_mono hsub
    have hinput : ∀ v ∈ Q.toSet,
        CORALean.Real.MatExp.expIntegral (Scalar.toRealMat sys.A) Δt *ᵥ v
          ∈ sys.inputReach (S := 𝒵) Q Δt :=
      fun v hv => sys.expIntegral_mem_inputReach (S := 𝒵) hΔt.le hv
    -- without an input set the origin is the input; else the sum with `T B U`
    cases hVc : V with
    | none =>
      rw [hVc] at hS
      refine ⟨by rw [hS]; exact m1, fun y hy => ?_⟩
      rw [hS] at hy
      refine ⟨y, himage hy, 0, ?_, add_zero y⟩
      simpa using hinput 0 (h0 hVc)
    | some W =>
      rw [hVc] at hS
      obtain ⟨w1, w2⟩ := hV W hVc
      obtain ⟨p1, p2⟩ := aux_plus _ W m1 w1
      refine ⟨by rw [hS]; exact p1, ?_⟩
      rw [hS, p2, ← CORALean.Real.Zonotope.plus_exact]
      exact Set.add_subset_add himage (w2.trans (by
        rintro _ ⟨v, hv, rfl⟩
        exact hinput v hv))
  -- the reduction keeps the error box and only takes points away
  have herr : Y.I_error = aux_zero n := by
    rw [hY]
    unfold Zonotope.reduceUnderApproxSumCora
    dsimp only
    split_ifs <;> exact hsum.1
  -- without error a float zonotope denotes its nominal set
  have hmem : ∀ Z : CORALean.Float.Zonotope (Vec ℝ n), Z.I_error = aux_zero n →
      Z.toSet = Z.nominal.toSet := by
    intro Z hZ
    ext y
    constructor
    · rintro ⟨z, hz, e, he, rfl⟩
      change e ∈ Z.I_error.toSet at he
      have he0 : e = 0 := by
        rw [hZ] at he
        funext i
        exact le_antisymm (he i).2 (he i).1
      change z + e ∈ _
      rw [he0, add_zero]
      exact hz
    · intro hy
      refine ⟨y, hy, 0, ?_, add_zero y⟩
      change (0 : Vec ℝ n) ∈ Z.I_error.toSet
      rw [hZ]
      exact fun _ => ⟨le_rfl, le_rfl⟩
  -- the exact set one step later is the mapped one plus the reach of the step's input
  refine ⟨herr, ?_⟩
  rw [← hmem Y herr, sys.reachSetExact_add_eq (S := 𝒵) R₀ Q ht hΔt.le
    (CORALean.Real.Zonotope.isBounded_toSet Q)]
  refine (hY ▸ Zonotope.reduceUnderApproxSumCora_inner S ρ).trans ?_
  rw [hmem S hsum.1]
  exact hsum.2


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every set of CORA's inner run holds only outputs of states that the system reaches then. -/
theorem LinearSys.reachInnerCora_inner (sys : LinearSys ℝ n) {Δt : ℝ} (hΔt : 0 < Δt)
    (B : Mat ℝ n m) (X0 : CORALean.Float.Zonotope (Vec ℝ n))
    (U : Option (CORALean.Float.Zonotope (Vec ℝ m))) (Q : CORALean.Real.Zonotope (Vec ℝ n))
    (hX0 : X0.I_error = ⟨fun _ => 0, fun _ => 0⟩)
    (hU : ∀ W ∈ U, W.I_error = ⟨fun _ => 0, fun _ => 0⟩)
    (hQ : Q.toSet = U.elim {0} fun W => (B *ᵥ ·) '' W.nominal.toSet)
    {p : ℕ} (C : Mat ℝ p n) (ρ k : ℕ) : -- --- CONCL ---
    ∀ (i : ℕ) (Y : CORALean.Float.Zonotope (Vec ℝ p)),
      (LinearSys.reachInnerCora X0 (exp (Δt • Scalar.toRealMat sys.A))
        (CORALean.Real.MatExp.expIntegral (Scalar.toRealMat sys.A) Δt) B U C ρ k)[i]? = some Y →
      Y.nominal.toSet ⊆ (C *ᵥ ·) '' sys.reachSetExact (S := 𝒵) (Set.Icc 0 ((i : ℝ) * Δt))
        X0.nominal Q ((i : ℝ) * Δt) := by -- --- PROOF ---
  set E := exp (Δt • Scalar.toRealMat sys.A) with hE
  set T := CORALean.Real.MatExp.expIntegral (Scalar.toRealMat sys.A) Δt with hT
  set V := LinearSys.step_inputInnerCora T B U with hVdef
  -- the input of a step: without error, and inside `T` of the inputs
  have hV : ∀ W ∈ V, W.I_error = aux_zero n ∧ W.nominal.toSet ⊆ (T *ᵥ ·) '' Q.toSet := by
    intro W hW
    rw [hVdef] at hW
    obtain ⟨W0, hW0, rfl⟩ := Option.map_eq_some_iff.1 hW
    have e : (Mtimes.mtimes (ContSet := 𝒵[ℝ]) (matMulDown T B) W0)
        = CORALean.Float.Zonotope.mtimes (matMulDown T B) W0 :=
      CORALean.Float.Zonotope.materialise_eq _
    obtain ⟨m1, m2⟩ := aux_mtimes (matMulDown T B) W0 (hU W0 hW0)
    rw [e]
    refine ⟨m1, ?_⟩
    rw [m2, show (CORALean.Real.Zonotope.mtimes (matMulDown T B) W0.nominal).toSet
        = (matMulDown T B *ᵥ ·) '' W0.nominal.toSet from
      (CORALean.Real.Zonotope.mtimes_exact _ _).symm, aux_matMul]
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨B *ᵥ v, ?_, (mulVec_mulVec _ _ _)⟩
    rw [hQ, hW0]
    exact ⟨v, hv, rfl⟩
  -- without an input set the origin is in `Q`
  have h0 : V = none → (0 : Vec ℝ n) ∈ Q.toSet := by
    intro h
    have hUn : U = none := Option.map_eq_none_iff.1 h
    rw [hQ, hUn]
    exact rfl
  -- the sets after `X`, one step at a time
  have hrun : ∀ (j : ℕ) (X : CORALean.Float.Zonotope (Vec ℝ n)) (t : ℝ), 0 ≤ t →
      X.I_error = aux_zero n →
      X.nominal.toSet ⊆ sys.reachSetExact (S := 𝒵) (Set.Icc 0 t) X0.nominal Q t →
      ∀ (i : ℕ) (Y : CORALean.Float.Zonotope (Vec ℝ n)),
        (X :: LinearSys.step_timePointsInnerCora (E) V ρ j X)[i]?
          = some Y →
        Y.I_error = aux_zero n ∧ Y.nominal.toSet ⊆ sys.reachSetExact (S := 𝒵)
          (Set.Icc 0 (t + i * Δt)) X0.nominal Q (t + i * Δt) := by
    -- by induction over the number of steps left
    intro j
    induction j with
    | zero =>
      intro X t ht hX hsub i Y hY
      cases i with
      | zero => cases hY; exact ⟨hX, by simpa using hsub⟩
      | succ i => simp [LinearSys.step_timePointsInnerCora] at hY
    | succ j ih =>
      intro X t ht hX hsub i Y hY
      cases i with
      | zero => cases hY; exact ⟨hX, by simpa using hsub⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at hY
        -- the next set, by the one-step statement
        set N := Zonotope.reduceUnderApproxSumCora
          (match V with
            | none => CORALean.Float.Zonotope.mtimes (E) X
            | some W => (CORALean.Float.Zonotope.mtimes (E) X).plus W) ρ
          with hN
        obtain ⟨n1, n2⟩ := aux_step sys hΔt ht X0.nominal Q V hV h0 ρ X hX hsub N hN
        -- the run goes on from that set
        have hnext : LinearSys.step_timePointsInnerCora (E) V ρ
              (j + 1) X
            = N :: LinearSys.step_timePointsInnerCora (E) V ρ j
                N := by
          have em : Mtimes.mtimes (ContSet := 𝒵[ℝ]) (E) X
              = CORALean.Float.Zonotope.mtimes (E) X :=
            CORALean.Float.Zonotope.materialise_eq _
          rw [hN, LinearSys.step_timePointsInnerCora.eq_def]
          dsimp only
          cases V with
          | none => simp only [em]
          | some W =>
            have ep : Plus.plus (CORALean.Float.Zonotope.mtimes (E) X) W
                = (CORALean.Float.Zonotope.mtimes (E) X).plus W :=
              CORALean.Float.Zonotope.materialise_eq _
            simp only [em, ep]
        rw [hnext] at hY
        have := ih N (t + Δt) (by positivity) n1 n2 i Y hY
        rwa [show t + ((i + 1 : ℕ) : ℝ) * Δt = t + Δt + (i : ℝ) * Δt by push_cast; ring]
  -- the initial set is the exact set at time `0`
  intro i Y hY
  unfold LinearSys.reachInnerCora at hY
  obtain ⟨X, hX, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map .. ▸ hY)
  obtain ⟨herr, hsub⟩ := hrun k X0 0 le_rfl hX0 (by
    have := sys.mulVecLin_image_add_inputReach_subset_reachSetExact (S := 𝒵) X0.nominal Q
      (t := 0) le_rfl (CORALean.Real.Zonotope.isBounded_toSet Q)
    refine subset_trans (fun y hy => ?_) this
    refine ⟨y, ⟨y, hy, by simp⟩, 0, ?_, add_zero y⟩
    refine ⟨fun _ => Q.c, fun _ _ => CORALean.Real.Zonotope.center_mem_toSet _,
      MeasureTheory.aestronglyMeasurable_const, by simp⟩) i X hX
  -- the output is the exact image of the state set
  have e : Mtimes.mtimes (ContSet := 𝒵[ℝ]) C X = CORALean.Float.Zonotope.mtimes C X :=
    CORALean.Float.Zonotope.materialise_eq _
  rw [e, (aux_mtimes C X herr).2, show (CORALean.Real.Zonotope.mtimes C X.nominal).toSet
      = (C *ᵥ ·) '' X.nominal.toSet from (CORALean.Real.Zonotope.mtimes_exact _ _).symm]
  exact Set.image_mono (by simpa using hsub)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
