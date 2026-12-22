module

public import CORALean.ContDynamics.LinearSys.Theorems.IntervalIntegrableMulVecAdd
public import CORALean.ContDynamics.LinearSys.Theorems.IntervalIntegrableOfMemBounded
public import CORALean.ContDynamics.LinearSys.Theorems.IsFlowExtend
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.OrListOuter
public import CORALean.ContSet.ZonoBundle.Float.Theorems.BoxMeetMem
public import CORALean.ContSet.ZonoBundle.Float.Theorems.OfListExact
public import CORALean.HybridDynamics.Operations.PinCrossingFloat
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A pinned crossing holds the state and the time

A flow of `ẋ = A x + v`, `v ∈ V`, on the hyperplane `n·x = γ` at the time `t` within the steps of a
crossing. Between `t` and the step time `s` of the set `P` the flow, continued if `t < s`, stays in
the sets of these steps, so it moves along the normal at least with the speed `m`; since it is at
most `e` from the hyperplane at `s`, `|t - s| ≤ e / m = r`, and each coordinate has moved by at most
`r |F|`. The crossing may hold any number of steps, and it may cross the hyperplane more than once
in exact arithmetic only where the speed has no sign, which the operation refuses.

## Inputs
* `sys` – linear system
* `V` – float input set in the state space
* `nv` – normal of the hyperplane
* `γ` – offset of the hyperplane
* `Δt` – step size
* `inv` – invariant of the location
* `X₀` – start set of the flows
* `H` – horizon
* `all` – windows of the tube
* `B` – times of the steps
* `j₀` – number of the first step of the crossing
* `i` – number of the step of the crossing state
* `P₀` – set at the start of the first step
* `w₀` – first window of the crossing
* `ws` – other windows of the crossing
* `T` – time of the crossing
* `x` – flow that crosses

## Hypotheses
* `hB` – the windows are a tube of the flows from `X₀`
* `hP₀` – `P₀` holds the flows at the start of the first step
* `hj₀` – `w₀` is the window of the first step
* `hji` – the step of the state is not before it
* `hgrp` – the crossing holds the windows in between
* `hx` – `x` is a flow of the length `T`
* `h₀` – it starts in `X₀`
* `hT` – its length is not negative
* `hTi` – the time lies in the step `i`
* `hTH` – the time is at most the horizon
* `hγ` – the state is on the hyperplane

## Conclusion
* the set of the answer holds the state, and its times hold the time
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps CORALean.Float.SoundFloatArithmetic Matrix ContSet
  ContSetLike MeasureTheory intervalIntegral

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Dotting with `c` as a continuous linear map. -/
private noncomputable def aux_dotCLM (c : Vec ℝ n) : Vec ℝ n →L[ℝ] ℝ :=
  ∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

private theorem aux_dotCLM_apply (c v : Vec ℝ n) : aux_dotCLM c v = c ⬝ᵥ v := by
  simp [aux_dotCLM, dotProduct]

/-- A flow changes along `c` by at most `b (t - s)` where `A x + v` along `c` is at most `b`. -/
private theorem aux_dot_sub_le {sys : LinearSys 𝕋 n} {V : Set (Vec ℝ n)}
    (hV : Bornology.IsBounded V) {T : ℝ} {x : ℝ → Vec ℝ n} (hx : sys.IsFlow V T x) (c : Vec ℝ n)
    {b s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hb : ∀ r ∈ Set.Icc s t, ∀ v ∈ V, c ⬝ᵥ (toRealMat sys.A *ᵥ x r + v) ≤ b) : -- --- CONCL ---
    c ⬝ᵥ (x t - x s) ≤ b * (t - s) := by -- --- PROOF ---
  obtain ⟨v, traj⟩ := hx
  set f : ℝ → Vec ℝ n := fun r => toRealMat sys.A *ᵥ x r + v r with hf
  have hT : 0 ≤ T := hs.trans (hst.trans ht)
  have hvint : IntervalIntegrable v volume 0 T :=
    intervalIntegrable_of_mem_bounded (S := ExactSet) hT hV traj.input traj.meas
  have hint : ∀ τ ∈ Set.Icc 0 T, IntervalIntegrable f volume 0 τ := fun τ hτ =>
    intervalIntegrable_mulVec_add (toRealMat sys.A) traj.cont hvint hT hτ
  have hi0 := hint t ⟨hs.trans hst, ht⟩
  have his := hint s ⟨hs, hst.trans ht⟩
  have hst' : IntervalIntegrable f volume s t := his.symm.trans hi0
  have hdiff : x t - x s = ∫ r in s..t, f r := by
    rw [traj.flow t ⟨hs.trans hst, ht⟩, traj.flow s ⟨hs, hst.trans ht⟩, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left hi0 his
  -- dotting with `c`
  have key : (fun r => aux_dotCLM c (f r)) = fun r => c ⬝ᵥ f r :=
    funext fun r => aux_dotCLM_apply _ _
  have hdot : c ⬝ᵥ (x t - x s) = ∫ r in s..t, c ⬝ᵥ f r := by
    have := (aux_dotCLM c).intervalIntegral_comp_comm hst'
    rw [key, aux_dotCLM_apply] at this
    rw [hdiff, this]
  have hci : IntervalIntegrable (fun r => c ⬝ᵥ f r) volume s t := by
    rw [← key]
    exact ⟨(aux_dotCLM c).integrable_comp hst'.1, (aux_dotCLM c).integrable_comp hst'.2⟩
  calc c ⬝ᵥ (x t - x s) = ∫ r in s..t, c ⬝ᵥ f r := hdot
    _ ≤ ∫ _ in s..t, b := intervalIntegral.integral_mono_on hst hci (by simp) fun r hr =>
        hb r hr _ (traj.input r ⟨hs.trans hr.1, hr.2.trans ht⟩)
    _ = b * (t - s) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- The flow over a bundle lies in its box. -/
private theorem aux_flow (sys : LinearSys 𝕋 n) {V : Zonotope (Vec 𝕋 n)} {R : ZonoBundle (Vec 𝕋 n)}
    (hk : 0 < R.k) {x v : Vec ℝ n} (hx : x ∈ R.toSet) (hv : v ∈ V.toSet) :
    toRealMat sys.A *ᵥ x + v ∈ (Location.step_pinFlow sys.A V R).toSet := by
  refine ZonoBundle.mem_boxMeet _ hk fun i => Zonotope.interval_contains _ ?_
  exact Plus.plus_outer _ _ (Set.add_mem_add
    (Mtimes.mtimes_outer (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) sys.A (R.Z i)
      (Set.mem_biUnion rfl (Set.mem_image_of_mem _ (SetIntersection.mem_toSet_ofFn.mp hx i)))) hv)

/-- The speed is positive, and every flow in the box has it in one of the two directions. -/
private theorem aux_speed {nv : Vec 𝕋 n} {F : Interval (Vec 𝕋 n)} {m : 𝕋}
    (h : Location.step_pinSpeed nv F = some m) : -- --- CONCL ---
    0 < toReal m ∧ ((∀ f ∈ F.toSet, toReal m ≤ toRealVec nv ⬝ᵥ f) ∨
      ∀ f ∈ F.toSet, toRealVec nv ⬝ᵥ f ≤ -toReal m) := by -- --- PROOF ---
  have hD : ∀ f ∈ F.toSet, (fun (_ : Fin 1) (_ : Fin 1) => toRealVec nv ⬝ᵥ f) ∈
      (Interval.matMul (Interval.point fun (_ : Fin 1) j => nv j)
        (⟨fun j (_ : Fin 1) => F.inf j, fun j _ => F.sup j⟩ : Interval (Mat 𝕋 n 1))).toSet := by
    intro f hf
    have := Interval.matMul_outer (Interval.point fun (_ : Fin 1) j => nv j)
      (⟨fun j (_ : Fin 1) => F.inf j, fun j _ => F.sup j⟩ : Interval (Mat 𝕋 n 1))
      (Interval.mem_point _) (N := fun j _ => f j) (Interval.mem_mat_iff.mpr fun j _ => hf j)
    exact this
  -- the lower or the upper end has a sign
  unfold Location.step_pinSpeed at h
  dsimp only at h
  split_ifs at h with h1 h2
  · have h1 := toReal_lt_of_ltStrict h1
    rw [toReal_zero] at h1
    cases h
    exact ⟨h1, Or.inl fun f hf => (Interval.mem_mat_iff.mp (hD f hf) 0 0).1⟩
  · have h2 := toReal_lt_of_ltStrict h2
    rw [toReal_zero] at h2
    cases h
    rw [toReal_neg]
    exact ⟨by linarith, Or.inr fun f hf => by
      have := (Interval.mem_mat_iff.mp (hD f hf) 0 0).2
      linarith⟩

/-- The distance of a state of the bundle to the hyperplane. -/
private theorem aux_dist {nv : Vec 𝕋 n} {γ : 𝕋} {P : ZonoBundle (Vec 𝕋 n)} (hk : 0 < P.k)
    {x : Vec ℝ n} (hx : x ∈ P.toSet) : -- --- CONCL ---
    |toRealVec nv ⬝ᵥ x - toReal γ| ≤ toReal (Location.step_pinDist nv γ P hk) := by -- --- PROOF ---
  have hup := (P.boundDot (c := Real.HPolytope.rowLin (toRealMat (fun _ : Fin 1 => nv)) 0) hk nv
    fun _ => rfl).le x hx
  have hdn := (P.boundDot (c := Real.HPolytope.rowLin (toRealMat (fun _ : Fin 1 => -nv)) 0) hk (-nv)
    fun _ => rfl).le x hx
  have e1 : Real.HPolytope.rowLin (toRealMat (fun _ : Fin 1 => nv)) 0 x = toRealVec nv ⬝ᵥ x := rfl
  have e2 : Real.HPolytope.rowLin (toRealMat (fun _ : Fin 1 => -nv)) 0 x =
      -(toRealVec nv ⬝ᵥ x) := by
    have : Real.HPolytope.rowLin (toRealMat (fun _ : Fin 1 => -nv)) 0 x =
      toRealVec (-nv) ⬝ᵥ x := rfl
    rw [this, toRealVec_neg, neg_dotProduct]
  -- the two bounds, each less or plus the offset
  rw [e1] at hup
  rw [e2] at hdn
  unfold Location.step_pinDist
  dsimp only
  rw [toReal_maximum]
  have key : ∀ (a b : 𝕋) (p : ℝ), p ≤ toReal a → -p ≤ toReal b →
      |p - toReal γ| ≤ max (toReal (subUp a γ)) (toReal (addUp b γ)) := fun a b p ha hb => by
    have h1 := sub_le_subUp a γ
    have h2 := add_le_addUp b γ
    exact abs_le.mpr ⟨by linarith [le_max_right (toReal (subUp a γ)) (toReal (addUp b γ))],
      by linarith [le_max_left (toReal (subUp a γ)) (toReal (addUp b γ))]⟩
  exact key _ _ _ hup hdn

/-- A state within `r |F|` of one of the bundle lies in the widened bundle. -/
private theorem aux_widen {r : 𝕋} {F : Interval (Vec 𝕋 n)} {P : ZonoBundle (Vec 𝕋 n)}
    {x y : Vec ℝ n} (hx : x ∈ P.toSet) (hy : ∀ i, |y i - x i| ≤
      toReal r * max |toReal (F.inf i)| |toReal (F.sup i)|) : -- --- CONCL ---
    y ∈ (Location.step_pinWiden r F P).toSet := by -- --- PROOF ---
  unfold Location.step_pinWiden
  rw [Interval.materialise_eq]
  refine (ZonoBundle.mem_ofList_iff _).mpr fun Z hZ => ?_
  obtain ⟨Z', hZ', rfl⟩ := List.mem_map.mp hZ
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hZ'
  have hyx : y = x + (y - x) := by abel
  rw [hyx]
  refine Zonotope.plus_outer _ _ (Set.add_mem_add (SetIntersection.mem_toSet_ofFn.mp hx i)
    (Interval.zonotope_contains _ fun j => ?_))
  have h1 := mul_le_mulUp r (maximum (absolute (F.inf j)) (absolute (F.sup j)))
  rw [toReal_maximum, toReal_absolute, toReal_absolute] at h1
  have h2 := abs_le.mp ((hy j).trans h1)
  refine ⟨?_, h2.2⟩
  show toReal (neg _) ≤ _
  rw [toReal_neg]
  exact h2.1

/-- A time between the start of the step `j₀` and a time of the step `i` is in a step between. -/
private theorem aux_step {B : ℕ → ℝ} {j₀ i : ℕ} {r : ℝ} (h1 : B j₀ ≤ r) (hi : j₀ ≤ i)
    (h2 : r ≤ B (i + 1)) : -- --- CONCL ---
    ∃ k, j₀ ≤ k ∧ k ≤ i ∧ r ∈ Set.Icc (B k) (B (k + 1)) := by -- --- PROOF ---
  induction i, hi using Nat.le_induction with
  | base => exact ⟨j₀, le_rfl, le_rfl, h1, h2⟩
  | succ i hi ih =>
    rcases le_or_gt r (B (i + 1)) with h | h
    · obtain ⟨k, a, b, c⟩ := ih h
      exact ⟨k, a, by omega, c⟩
    · exact ⟨i + 1, by omega, le_rfl, h.le, h2⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- The state and the time of a crossing are in the pinned set and its times. -/
theorem Location.pinCrossingFloat_outer (sys : LinearSys 𝕋 n) {V : Zonotope (Vec 𝕋 n)}
    {nv : Vec 𝕋 n} {γ Δt : 𝕋} {inv X₀ : Set (Vec ℝ n)} {H : ℝ}
    {all : List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)} {B : ℕ → ℝ}
    (hB : IsFlowTubeAt (sys.IsFlow V.toSet) inv H X₀ 0 all B) {j₀ i : ℕ}
    {P₀ : ZonoBundle (Vec 𝕋 n)}
    (hP₀ : ∀ T x, sys.IsFlow V.toSet T x → x 0 ∈ X₀ → B j₀ ≤ T → x (B j₀) ∈ P₀.toSet)
    {w₀ : FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋} {ws : List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)}
    (hj₀ : all[j₀]? = some w₀) (hji : j₀ ≤ i)
    (hgrp : ∀ k, j₀ ≤ k → k ≤ i → ∃ w ∈ w₀ :: ws, all[k]? = some w) {T : ℝ} {x : ℝ → Vec ℝ n}
    (hx : sys.IsFlow V.toSet T x) (h₀ : x 0 ∈ X₀) (hT : 0 ≤ T) (hTi : T ∈ Set.Icc (B i) (B (i + 1)))
    (hTH : T ≤ H) (hγ : toRealVec nv ⬝ᵥ x T = toReal γ) : -- --- CONCL ---
    ∀ r ∈ Location.pinCrossingFloat sys.A V nv γ Δt P₀ w₀ ws,
      x T ∈ r.1.toSet ∧ T ∈ Set.Icc (toReal r.2.1) (toReal r.2.2) := by -- --- PROOF ---
  intro res h
  rw [Option.mem_def, Location.pinCrossingFloat] at h
  split_ifs at h with hany hkk
  swap
  · dsimp only at h
    split at h <;> simp at h
  have hk : ∀ w ∈ w₀ :: ws, 0 < w.set.k := by
    intro w hw
    by_contra h0
    exact hany (List.any_eq_true.mpr ⟨w, hw, by simpa using h0⟩)
  dsimp only at h
  set F := Interval.orList (Location.step_pinFlow sys.A V w₀.set)
    (ws.map fun w => Location.step_pinFlow sys.A V w.set) with hF
  split at h
  · simp at h
  rename_i m hm
  obtain ⟨hm0, hdir⟩ := aux_speed hm
  have hV : Bornology.IsBounded V.toSet := CompactSet.isBounded_toSet V
  have hBj0 : 0 ≤ B j₀ := by rw [← hB.start]; exact hB.mono (Nat.zero_le _)
  have hBT : B j₀ ≤ T := (hB.mono hji).trans hTi.1
  -- the flow of a state in a step of the crossing is in `F`
  have hFmem : ∀ T' x', sys.IsFlow V.toSet T' x' → x' 0 ∈ X₀ → ∀ r, B j₀ ≤ r → r ≤ T' →
      r ≤ B (i + 1) → ∀ v ∈ V.toSet, toRealMat sys.A *ᵥ x' r + v ∈ F.toSet := by
    intro T' x' hx' h₀' r hr1 hr2 hr3 v hv
    obtain ⟨k, hk1, hk2, hkr⟩ := aux_step hr1 hji hr3
    obtain ⟨w, hw, hwk⟩ := hgrp k hk1 hk2
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hwk
    refine Interval.mem_orList (I := Location.step_pinFlow sys.A V all[k].set) ?_
      (aux_flow sys (hk _ hw) (hB.over k hlt T' x' hx' h₀' r hkr hr2) hv)
    rw [← List.map_cons (f := fun w : FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋 =>
      Location.step_pinFlow sys.A V w.set)]
    exact List.mem_map_of_mem hw
  -- the crossing is near the time `s` of a set `P` that holds the flows at `s`
  have main : ∀ (s : ℝ) (P : ZonoBundle (Vec 𝕋 n)) (hkP : 0 < P.k) (r lo hi : 𝕋), B j₀ ≤ s →
      s ≤ B (i + 1) →
      (∀ T x, sys.IsFlow V.toSet T x → x 0 ∈ X₀ → s ≤ T → x s ∈ P.toSet) → toReal lo ≤ s →
      (∀ t ≤ s, t ≤ H → t ≤ toReal hi) → r = divUp (Location.step_pinDist nv γ P hkP) m →
      x T ∈ (Location.step_pinWiden r F P).toSet ∧
        T ∈ Set.Icc (toReal (subDown lo r)) (toReal (addUp hi r)) := by
    intro s P hkP r lo hi hs1 hs2 hP hlo hhi hr
    -- the flow, continued to `s` if it ends before
    obtain ⟨x', hx', hagree⟩ := hx.extend hV hT (le_max_left T s)
    have hs0 : 0 ≤ s := hBj0.trans hs1
    have h₀' : x' 0 ∈ X₀ := by rw [hagree 0 ⟨le_rfl, hT⟩]; exact h₀
    have hxT : x' T = x T := hagree T ⟨hT, le_rfl⟩
    have hxs := hP _ x' hx' h₀' (le_max_right T s)
    have hdist := aux_dist (nv := nv) (γ := γ) hkP hxs
    have hr' := div_le_divUp (Location.step_pinDist nv γ P hkP) m hm0
    rw [← hr] at hr'
    -- the change along any direction between the earlier and the later of the two times
    have hchange : ∀ (c : Vec ℝ n) (b : ℝ), (∀ f ∈ F.toSet, c ⬝ᵥ f ≤ b) →
        c ⬝ᵥ (x' (max T s) - x' (min T s)) ≤ b * (max T s - min T s) := fun c b hcb =>
      aux_dot_sub_le hV hx' c (le_min hT hs0) min_le_max le_rfl fun q hq v hv =>
        hcb _ (hFmem _ x' hx' h₀' q ((le_min hBT hs1).trans hq.1) hq.2
          (hq.2.trans (max_le hTi.2 hs2)) v hv)
    have habs : max T s - min T s = |T - s| := (max_sub_min_eq_abs' T s)
    -- the time to the hyperplane
    have hspeed : toReal m * |T - s| ≤ |toRealVec nv ⬝ᵥ x' s - toReal γ| := by
      have hflip : |toRealVec nv ⬝ᵥ (x' (max T s) - x' (min T s))| =
          |toRealVec nv ⬝ᵥ x' s - toReal γ| := by
        rw [dotProduct_sub, ← hγ, ← hxT]
        rcases le_total T s with hle | hle
        · rw [max_eq_right hle, min_eq_left hle]
        · rw [max_eq_left hle, min_eq_right hle, abs_sub_comm]
      rw [← hflip, ← habs]
      rcases hdir with hpos | hneg
      · have := hchange (-toRealVec nv) (-toReal m) fun f hf => by
          rw [neg_dotProduct]; linarith [hpos f hf]
        rw [neg_dotProduct] at this
        exact le_trans (by linarith) (le_abs_self _)
      · have := hchange (toRealVec nv) (-toReal m) hneg
        exact le_trans (by linarith) (neg_le_abs _)
    have htime : |T - s| ≤ toReal r := by
      refine le_trans ?_ hr'
      rw [le_div_iff₀ hm0]
      linarith
    refine ⟨?_, ?_, ?_⟩
    · -- each coordinate has moved by at most `r |F|`
      rw [← hxT]
      refine aux_widen hxs fun l => ?_
      have hup := hchange (Pi.single l 1) (max |toReal (F.inf l)| |toReal (F.sup l)|) fun f hf => by
        rw [single_one_dotProduct]
        exact (hf l).2.trans ((le_abs_self _).trans (le_max_right _ _))
      have hdn := hchange (-Pi.single l 1) (max |toReal (F.inf l)| |toReal (F.sup l)|)
        fun f hf => by
          rw [neg_dotProduct, single_one_dotProduct]
          have : toReal (F.inf l) ≤ f l := (hf l).1
          exact (by linarith [neg_le_abs (toReal (F.inf l))] : _ ≤ _).trans (le_max_left _ _)
      rw [neg_dotProduct, single_one_dotProduct, Pi.sub_apply, habs] at hdn
      rw [single_one_dotProduct, Pi.sub_apply, habs] at hup
      -- both signs, over a time of at most `r`
      have hmax : 0 ≤ max |toReal (F.inf l)| |toReal (F.sup l)| :=
        (abs_nonneg _).trans (le_max_left _ _)
      have hle : |x' T l - x' s l| ≤ max |toReal (F.inf l)| |toReal (F.sup l)| * |T - s| := by
        rcases le_total T s with hle | hle
        · rw [max_eq_right hle, min_eq_left hle] at hup hdn
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · rw [max_eq_left hle, min_eq_right hle] at hup hdn
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      refine hle.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right htime hmax
    · have := subDown_le_sub lo r
      linarith [(abs_le.mp htime).1]
    · have := add_le_addUp hi r
      have h1 := hhi (min T s) (min_le_right _ _) ((min_le_left _ _).trans hTH)
      have h2 : T - min T s ≤ |T - s| := by
        rcases le_total T s with hle | hle
        · rw [min_eq_left hle, sub_self]; exact abs_nonneg _
        · rw [min_eq_right hle]; exact le_abs_self _
      linarith
  -- the two candidates
  obtain ⟨hlt, hw₀⟩ := List.getElem?_eq_some_iff.mp hj₀
  obtain ⟨t1, t2, t3, t4⟩ := hB.times j₀ hlt
  have hstop := hB.stop j₀ hlt
  rw [hw₀] at t1 t2 t3 t4 hstop
  have hsucc : B (j₀ + 1) ≤ B (i + 1) := hB.mono (by omega)
  split_ifs at h
  · cases h
    exact main (B (j₀ + 1)) w₀.stop hkk.2 _ _ _ (hB.mono (Nat.le_succ _)) hsucc
      (fun T x hx h₀ hT => hstop T x hx h₀ hT) t3 t4 rfl
  · cases h
    exact main (B j₀) P₀ hkk.1 _ _ _ le_rfl ((hB.mono (Nat.le_succ _)).trans hsucc) hP₀ t1
      (fun t ht _ => ht.trans t2) rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
