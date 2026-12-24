module

public import CORALean.ContSet.Taylm.Float.Operations.ComposeLagrange
public import CORALean.ContSet.Taylm.Float.Theorems.BoundsMonoMem
public import CORALean.ContSet.Taylm.Float.Theorems.ConstSparseOuter
public import CORALean.ContSet.Taylm.Float.Theorems.PlusMergedOuter
public import CORALean.ContSet.Taylm.Float.Theorems.PlusScalarOuter
public import CORALean.ContSet.Taylm.Float.Theorems.ScaleOuter
public import CORALean.ContSet.Taylm.Float.Theorems.TaylorCoefRangeMem
public import CORALean.ContSet.Taylm.Float.Theorems.TimesMergedOuter
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

/-!
# The expansion with the signed Lagrange remainder: outer enclosure

Where `Taylm.composeLagrange` returns a series and its remainder, the series widened by the
remainder encloses `fn ∘ f`. The series in `f - c` takes each coefficient at the center of its
interval and the distance times the bounds of the power; the rest is the next term at a point
between `c` and `f t`, whose coefficient lies in the range over the hull.

## Inputs
* `p` – first tuning parameter
* `k` – second tuning parameter
* `fn` – elementary function
* `T` – Taylor model
* `f` – function `T` encloses

## Hypotheses
* `h` – `T` encloses `f`

## Conclusion
* the series widened by its remainder encloses `fn ∘ f`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Taylor's theorem with the Lagrange remainder on both sides of `c`. -/
private theorem Taylm.aux_taylorLagrange {g : ℝ → ℝ} {N : ℕ} {c x : ℝ}
    (hg : ∀ ξ ∈ Set.uIcc c x, ContDiffAt ℝ (N + 1) g ξ) : -- --- CONCL ---
    ∃ ξ ∈ Set.uIcc c x, g x
      = ∑ k ∈ Finset.range (N + 1), iteratedDeriv k g c / (k.factorial : ℝ) * (x - c) ^ k
        + iteratedDeriv (N + 1) g ξ / ((N + 1).factorial : ℝ) * (x - c) ^ (N
          + 1) := by -- --- PROOF ---
  rcases eq_or_ne c x with rfl | hne
  · refine ⟨c, Set.left_mem_uIcc, ?_⟩
    rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ => by simp)]
    simp
  have hf : ContDiffOn ℝ (N + 1) g (Set.uIcc c x) := fun ξ hξ => (hg ξ hξ).contDiffWithinAt
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hf
  have hu : UniqueDiffOn ℝ (Set.uIcc c x) := uniqueDiffOn_Icc (by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, h]
    · simp [min_eq_right h.le, max_eq_left h.le, h])
  have hc : c ∈ Set.uIcc c x := Set.left_mem_uIcc
  refine ⟨ξ, Set.uIoo_subset_uIcc_self hξ, ?_⟩
  -- the polynomial of the segment is the global one
  have htay : taylorWithinEval g N (Set.uIcc c x) c x
      = ∑ k ∈ Finset.range (N + 1), iteratedDeriv k g c / (k.factorial : ℝ) * (x - c) ^ k := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : (k : WithTop ℕ∞) ≤ (N + 1 : ℕ) := by
      have := Finset.mem_range.1 hk
      exact_mod_cast (by omega : k ≤ N + 1)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hg c hc).of_le (by exact_mod_cast hk')) hc,
      smul_eq_mul]
    ring
  rw [← htay]
  linear_combination h

omit [ToRat 𝕋] in
private theorem Taylm.aux_timesZeroInf {a b : Interval 𝕋} {x y : ℝ} (hx : Taylm.IsInRange a x)
    (hy : Taylm.IsInRange b y) : Taylm.IsInRange (Taylm.timesZeroInf a b) (x * y) :=
  Taylm.timesZeroInf_mem hx.1 hx.2 hy.1 hy.2

omit [ToRat 𝕋] in
private theorem Taylm.aux_widened {T : Taylm 𝕋 n} {f : Vec ℝ n → ℝ} (h : T.Encloses f)
    {r : Interval 𝕋} {g : Vec ℝ n → ℝ} (hg : ∀ t ∈ Real.Taylm.box n, Taylm.IsInRange r
    (g t)) : -- --- CONCL ---
    (T.widened r).Encloses fun t => f t + g t := by -- --- PROOF ---
  intro t ht
  have a := h t ht
  have b := hg t ht
  have := addDown_le_add T.rem.inf r.inf
  have := add_le_addUp T.rem.sup r.sup
  simp only [Taylm.widened, Taylm.inflated, Real.Taylm.poly] at *
  constructor <;> linarith [a.1, a.2, b.1, b.2]

omit [ToRat 𝕋] in
private theorem Taylm.aux_boundsMono {T : Taylm 𝕋 n} {f : Vec ℝ n → ℝ} (h : T.Encloses f)
    {t : Vec ℝ n} (ht : t ∈ Real.Taylm.box n) : Taylm.IsInRange T.boundsMono (f t) :=
  Taylm.boundsMono_mem h ht

omit [ToRat 𝕋] in
private theorem Taylm.aux_width {I : Interval 𝕋} {x : ℝ} (hx : Taylm.IsInRange I x) :
    Taylm.IsInRange (Taylm.step_width I) (x - toReal (half (addUp I.inf I.sup))) :=
  by
  have h1 := subDown_le_sub I.inf (half (addUp I.inf I.sup))
  have h2 := sub_le_subUp I.sup (half (addUp I.inf I.sup))
  -- the two ends of the width
  exact ⟨by dsimp only [Taylm.step_width]; linarith [hx.1],
    by dsimp only [Taylm.step_width]; linarith [hx.2]⟩

omit [ToRat 𝕋] in
private theorem Taylm.aux_congr {T : Taylm 𝕋 n} {f g : Vec ℝ n → ℝ} (h : T.Encloses f)
    (e : ∀ t, f t = g t) : T.Encloses g := funext e ▸ h

omit [ToRat 𝕋] in
private theorem Taylm.aux_series {T₀ : Taylm 𝕋 n} {h : Vec ℝ n → ℝ} (hT : T₀.Encloses h)
    {a : List (Interval 𝕋)} {A : ℕ → ℝ}
    (hA : ∀ j ≤ T₀.maxOrder, Taylm.IsInRange (a.getD j ⟨zero, zero⟩) (A j)) : -- --- CONCL ---
    (Taylm.step_series T₀ a).1.Encloses
        (fun t => ∑ j ∈ Finset.range (T₀.maxOrder + 1), A j * h t ^ j) ∧
      (Taylm.step_series T₀ a).2.Encloses fun t => h t ^ T₀.maxOrder := by -- --- PROOF ---
  -- the first `M` steps
  suffices H : ∀ M ≤ T₀.maxOrder, ∀ S, S = (List.range M).foldl
        (Taylm.step_seriesNext T₀.maxOrder T₀ a)
        ((Taylm.constSparse n (half (addUp (a.getD 0 ⟨zero, zero⟩).inf (a.getD 0 ⟨zero, zero⟩).sup))
          T₀.maxOrder).widened (Taylm.step_width (a.getD 0 ⟨zero, zero⟩)),
          Taylm.constSparse n one T₀.maxOrder) →
      S.1.Encloses (fun t => ∑ j ∈ Finset.range (M + 1), A j * h t ^ j) ∧
        S.2.Encloses fun t => h t ^ M from H _ le_rfl _ rfl
  intro M hM S hS
  induction M generalizing S with
  | zero =>
    subst hS
    constructor
    · refine Taylm.aux_congr (Taylm.aux_widened (Taylm.constSparse_outer n _ _).1
        (g := fun _ => A 0 - _) fun t _ => Taylm.aux_width (hA 0 (by omega))) fun t => ?_
      simp
    · exact Taylm.aux_congr (Taylm.constSparse_outer (𝕋 := 𝕋) n one _).1 fun t => by
        simp [toReal_one]
  | succ M ih =>
    rw [List.range_succ, List.foldl_append] at hS
    -- the sum and the power so far
    obtain ⟨h1, h2⟩ := ih (by omega) _ rfl
    subst hS
    have h3 := Taylm.timesMerged_outer T₀.maxOrder h2 hT
    refine ⟨?_, Taylm.aux_congr h3 fun t => (pow_succ _ _).symm⟩
    -- the next term and what its center leaves out
    refine Taylm.aux_congr (Taylm.aux_widened (Taylm.plusMerged_outer h1 (Taylm.scale_outer h3 _))
      (g := fun t => (A (M + 1) - _) * (h t ^ M * h t))
      fun t ht => Taylm.aux_timesZeroInf (Taylm.aux_width (hA (M + 1) (by omega)))
        (Taylm.aux_boundsMono h3 ht)) fun t => ?_
    rw [Finset.sum_range_succ _ (M + 1)]
    ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.composeLagrange_outer {p k : ℕ} {fn : Taylm.TaylorFunction} {T : Taylm 𝕋 n}
    {f : Vec ℝ n → ℝ} (h : T.Encloses f) : -- --- CONCL ---
    ∀ S ∈ T.composeLagrange p k fn, (S.1.widened S.2).Encloses fun t => fn.real
        (f t) := by -- --- PROOF ---
  intro S hS
  obtain ⟨a, ha, hR⟩ := Option.bind_eq_some_iff.mp hS
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
  set c := T.constTerm
  set N := T.maxOrder
  -- the series and the power
  have hT₀ := Taylm.plusScalar_outer h (neg c)
  have hs := Taylm.aux_series hT₀ (a := a)
    (A := fun j => iteratedDeriv j fn.real (toReal c) / (j.factorial : ℝ))
    fun j hj => (Taylm.taylorCoefRange_mem ⟨le_rfl, le_rfl⟩ a ha).2 j hj
  -- the remainder at a point between the center and the value
  have hH : ∀ t ∈ Real.Taylm.box n, ∀ ξ ∈ Set.uIcc (toReal c) (f t),
      Taylm.IsInRange T.expansionHull ξ := fun t ht ξ hξ => by
    have hb := Taylm.boundsMono_mem h ht
    have h1 := (Set.mem_Icc.mp (Set.uIcc_subset_Icc
      (a₂ := min (toReal c) (toReal T.boundsMono.inf)) (b₂ := max (toReal c)
          (toReal T.boundsMono.sup))
      ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨(min_le_right _ _).trans hb.1, hb.2.trans (le_max_right _ _)⟩ hξ))
    simpa only [Taylm.IsInRange, Taylm.expansionHull, toReal_minimum, toReal_maximum] using h1
  -- the point of the remainder, for every `t`
  choose! ξ hξ hg using fun (t : Vec ℝ n) (ht : t ∈ Real.Taylm.box n) =>
    Taylm.aux_taylorLagrange (g := fn.real) (N := N) (c := toReal c) (x := f t)
      fun ξ hξ => by exact_mod_cast
        (Taylm.taylorCoefRange_mem (hH t ht ξ hξ) A hA).1 (N + 1)
  have hw := Taylm.timesMerged_outer (2 * N) (Taylm.timesMerged_outer (2 * N)
    (Taylm.constSparse_outer (𝕋 := 𝕋) n one (2 * N)).1 hs.2) hT₀
  -- the series widened by the remainder
  have key := Taylm.aux_widened hs.1 (g := fun t => iteratedDeriv (N + 1) fn.real (ξ t)
      / ((N + 1).factorial : ℝ) * (toReal (one : 𝕋) * (f t + toReal (neg c)) ^ N
        * (f t + toReal (neg c))))
    fun t ht => Taylm.aux_timesZeroInf ((Taylm.taylorCoefRange_mem
      (hH t ht _ (hξ t ht)) A hA).2 _ le_rfl) (Taylm.aux_boundsMono hw ht)
  intro t ht
  have := key t ht
  have e : fn.real (f t) = _ := hg t ht
  simp only [toReal_neg, toReal_one, ← sub_eq_add_neg, one_mul, ← pow_succ] at this
  beta_reduce
  rw [e]
  exact this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
