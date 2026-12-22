module

public import CORALean.HybridDynamics.Operations.LevelSetIntersectSound
public import CORALean.HybridDynamics.Theorems.LevelSetTightenDomainFloatOuter
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprDiffHasDerivAt
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ConstructOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.NonzeroIndepGensOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.Conversion.Float.Theorems.PolyZonotopeIntervalContains
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# `LevelSet.intersectSoundFloat` keeps every point of the set on the level set

A point `x` of the set with `f(x) = 0` lies in the box of the set, hence in the contracted box `B`
(`tightenDomainFloat_outer`). On the segment from the midpoint `m` of `B` to `x`, `f` has the
derivatives its symbolic ones give (`hasDerivAt_eval_line`), so by Rolle's theorem thrice
`f(x) = f(m) + g·d + ½ d'H d + ⅙ Σᵤ dᵤ d'Tᵤ(ξ) d` with `d = x - m`. What the stored `f(m)`, `g`,
`H` leave of the right side lies in the interval `step_left`. Solving for `d_var`, with
`αᵢ = dᵢ / rᵢ` in `[-1, 1]`, gives `x` as a point of the polynomial zonotope: the rounding of each
coefficient is within its width, which the independent generator carries.

## Inputs
* `p` – tuning of the elementary functions
* `k` – Newton steps of `pi`
* `steps` – Newton steps of the roots
* `f` – tree of the constraint
* `tol` – tolerance of a point
* `order` – column order
* `S` – polynomial zonotope
* `x` – point

## Hypotheses
* `hx` – the point lies in the set
* `hf` – the constraint vanishes at the point

## Conclusion
* a result is returned and it holds the point
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The third-order expansion on `[0, 1]` with a Lagrange remainder, by Rolle's theorem thrice. -/
private theorem LevelSet.aux_taylor {g G₁ G₂ G₃ : ℝ → ℝ}
    (h₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (G₁ s) s)
    (h₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G₁ (G₂ s) s)
    (h₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G₂ (G₃ s) s) : -- --- CONCL ---
    ∃ c ∈ Set.Icc (0 : ℝ) 1, g 1 = g 0 + G₁ 0 + G₂ 0 / 2 + G₃ c / 6 := by -- --- PROOF ---
  set K := g 1 - g 0 - G₁ 0 - G₂ 0 / 2 with hK
  -- Rolle on g minus its cubic Taylor polynomial: a zero of the first derivative
  have hφ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => g s - g 0 - G₁ 0 * s - G₂ 0 / 2 * s ^ 2 - K * s ^ 3)
        (G₁ s - G₁ 0 - G₂ 0 * s - 3 * K * s ^ 2) s := fun s hs =>
    (((((h₀ s hs).sub_const (g 0)).sub ((hasDerivAt_id s).const_mul (G₁ 0))).sub
      ((hasDerivAt_pow 2 s).const_mul (G₂ 0 / 2))).sub
      ((hasDerivAt_pow 3 s).const_mul K)).congr_deriv (by push_cast; ring)
  obtain ⟨s₁, hs₁, e₁⟩ := exists_hasDerivAt_eq_zero
    (f' := fun s => G₁ s - G₁ 0 - G₂ 0 * s - 3 * K * s ^ 2) zero_lt_one
    (fun s hs => (hφ s hs).continuousAt.continuousWithinAt) (by simp [hK])
    (fun s hs => hφ s (Set.Ioo_subset_Icc_self hs))
  -- Rolle again for the second derivative
  have hψ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => G₁ s - G₁ 0 - G₂ 0 * s - 3 * K * s ^ 2)
        (G₂ s - G₂ 0 - 6 * K * s) s := fun s hs =>
    ((((h₁ s hs).sub_const (G₁ 0)).sub ((hasDerivAt_id s).const_mul (G₂ 0))).sub
      ((hasDerivAt_pow 2 s).const_mul (3 * K))).congr_deriv (by push_cast; ring)
  obtain ⟨s₂, hs₂, e₂⟩ := exists_hasDerivAt_eq_zero (f' := fun s => G₂ s - G₂ 0 - 6 * K * s)
    hs₁.1 (fun s hs => (hψ s ⟨hs.1, hs.2.trans hs₁.2.le⟩).continuousAt.continuousWithinAt)
    (by simp; linarith) (fun s hs => hψ s ⟨hs.1.le, hs.2.le.trans hs₁.2.le⟩)
  -- and a third time for the third
  have hχ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => G₂ s - G₂ 0 - 6 * K * s) (G₃ s - 6 * K) s := fun s hs =>
    (((h₂ s hs).sub_const (G₂ 0)).sub ((hasDerivAt_id s).const_mul (6 * K))).congr_deriv
      (by ring)
  have hs₂1 : s₂ < 1 := hs₂.2.trans hs₁.2
  obtain ⟨c, hc, e₃⟩ := exists_hasDerivAt_eq_zero (f' := fun s => G₃ s - 6 * K) hs₂.1
    (fun s hs => (hχ s ⟨hs.1, hs.2.trans hs₂1.le⟩).continuousAt.continuousWithinAt)
    (by simp; linarith) (fun s hs => hχ s ⟨hs.1.le, hs.2.le.trans hs₂1.le⟩)
  refine ⟨c, ⟨hc.1.le, (hc.2.trans hs₂1).le⟩, ?_⟩
  linarith

omit [ToRat 𝕋] in
/-- The derivative of a regular tree along a segment of the states. -/
private theorem LevelSet.aux_line {e : DynExpr 𝕋} {m d : Vec ℝ n} {s : ℝ}
    (he : e.IsRegularAt (m + s • d) (Fin.elim0 : Vec ℝ 0)) : -- --- CONCL ---
    HasDerivAt (fun t => e.eval (m + t • d) (Fin.elim0 : Vec ℝ 0))
      (∑ v : Fin n, (e.diff n v).eval (m + s • d) (Fin.elim0 : Vec ℝ 0) * d v)
      s := by -- --- PROOF ---
  have h0 : ∀ t : ℝ, (Fin.elim0 : Vec ℝ 0) + t • (Fin.elim0 : Vec ℝ 0) = Fin.elim0 :=
    fun t => funext fun i => i.elim0
  have h := DynExpr.hasDerivAt_eval_line (e := e) (x := m) (dx := d) (u := (Fin.elim0 : Vec ℝ 0))
    (du := Fin.elim0) (t := s) (by rwa [h0])
  simp only [h0] at h
  refine h.congr_deriv (Finset.sum_congr rfl fun v _ => ?_)
  congr 1
  exact Fin.append_left d (Fin.elim0 : Vec ℝ 0) v

/-- The interval `I` of a `Vec 𝕋 1` holds `y`. -/
-- membership in an interval of one entry
private abbrev LevelSet.aux_has (I : Interval (Vec 𝕋 1)) (y : ℝ) : Prop :=
  SyntaxTree.Dom.contains I y

omit [ToRat 𝕋] in
private theorem LevelSet.aux_pt (a : 𝕋) :
    LevelSet.aux_has (LevelSet.step_pt a) (toReal a) := ⟨le_rfl, le_rfl⟩

omit [ToRat 𝕋] in
private theorem LevelSet.aux_zero :
    LevelSet.aux_has (LevelSet.step_pt (zero : 𝕋)) 0 := by
  have h := LevelSet.aux_pt (zero : 𝕋)
  rwa [toReal_zero] at h

omit [ToRat 𝕋] in
private theorem LevelSet.aux_square {I : Interval (Vec 𝕋 1)} {y : ℝ} (h : LevelSet.aux_has I y) :
    LevelSet.aux_has (Interval.power I 2) (y ^ 2) := by
  have hy : (fun _ => y : Vec ℝ 1) ∈ I.toSet := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact h
  exact Interval.power_outer I 2 ⟨_, hy, rfl⟩ 0

omit [ToRat 𝕋] in
private theorem LevelSet.aux_div {I J : Interval (Vec 𝕋 1)} {y z : ℝ} (hI : LevelSet.aux_has I y)
    (hJ : LevelSet.aux_has J z)
    (h0 : ltStrict zero (J.inf 0) = true ∨ ltStrict (J.sup 0) zero = true) : -- --- CONCL ---
    LevelSet.aux_has (I.rdivide J) (y / z) := by -- --- PROOF ---
  -- both operands as boxes of dimension one
  have mem : ∀ {K : Interval (Vec 𝕋 1)} {w : ℝ}, LevelSet.aux_has K w →
      (fun _ => w : Vec ℝ 1) ∈ K.toSet := fun h i => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact h
  have h0' : ∀ i : Fin 1, ltStrict zero (J.inf i) = true ∨ ltStrict (J.sup i) zero = true :=
    fun i => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact h0
  exact Interval.rdivide_outer I J h0' (Set.mem_image2_of_mem (mem hI) (mem hJ)) 0

omit [ToRat 𝕋] in
/-- A left fold of interval sums holds the sum of the values. -/
private theorem LevelSet.aux_foldl {α : Type} (L : List α) (g : α → Interval (Vec 𝕋 1))
    (v : α → ℝ) : -- --- CONCL ---
    ∀ (init : Interval (Vec 𝕋 1)) (w : ℝ), LevelSet.aux_has init w →
    (∀ a ∈ L, LevelSet.aux_has (g a) (v a)) →
    LevelSet.aux_has (L.foldl (fun r a => Interval.plus r (g a)) init)
      (w + (L.map v).sum) := by -- --- PROOF ---
  induction L with
  | nil => intro init w hw _; simpa using hw
  | cons a L ih =>
    intro init w hw h
    have := ih (Interval.plus init (g a)) (w + v a)
      (SyntaxTree.contains_plusFloat hw (h a List.mem_cons_self))
      fun b hb => h b (List.mem_cons_of_mem _ hb)
    simpa [add_assoc] using this

/-- A sum over the filtered indices. -/
private theorem LevelSet.aux_sum_filter (q : Fin n → Prop) [DecidablePred q] (v : Fin n → ℝ) :
    (((List.finRange n).filter fun i => q i).map v).sum = ∑ i, if q i then v i else 0 := by
  have hnd : ((List.finRange n).filter fun i => q i).Nodup := (List.nodup_finRange n).filter _
  rw [← List.sum_toFinset v hnd, List.toFinset_filter, List.toFinset_finRange,
    Finset.sum_filter]
  simp

/-- A double sum by the diagonal and the pairs above it. -/
private theorem LevelSet.aux_sum_pairs (a : Fin n → Fin n → ℝ) : -- --- CONCL ---
    ∑ k, (a k k + ∑ l, if k < l then a k l + a l k else 0) = ∑ k, ∑ l, a k l := by -- --- PROOF ---
  -- the diagonal, above and below; below is above with the indices swapped
  have hsplit : ∀ k l : Fin n, a k l
      = (if k = l then a k l else 0) + (if k < l then a k l else 0)
        + (if l < k then a k l else 0) := by
    intro k l
    rcases lt_trichotomy k l with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp [h]
    · simp [h, h.ne', not_lt_of_gt h]
  have hswap : ∑ k, ∑ l, (if l < k then a k l else 0)
      = ∑ k, ∑ l, (if k < l then a l k else 0) := Finset.sum_comm
  have hadd : ∀ k l : Fin n, (if k < l then a k l + a l k else 0)
      = (if k < l then a k l else 0) + (if k < l then a l k else 0) := by
    intro k l
    split <;> simp
  conv_rhs => enter [2, k, 2, l]; rw [hsplit k l]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, hadd]
  rw [hswap]
  ring

omit [ToRat 𝕋] in
/-- `step_quadI` holds the quadratic form. -/
private theorem LevelSet.aux_quad {Q : Fin n → Fin n → Interval (Vec 𝕋 1)}
    {d : Fin n → Interval (Vec 𝕋 1)} {q : Fin n → Fin n → ℝ} {δ : Fin n → ℝ}
    (hQ : ∀ k l, LevelSet.aux_has (Q k l) (q k l))
    (hd : ∀ k, LevelSet.aux_has (d k) (δ k)) : -- --- CONCL ---
    LevelSet.aux_has (LevelSet.step_quadI Q d) (∑ k, ∑ l, q k l * δ k * δ l) := by -- --- PROOF ---
  -- the cross terms of a row
  have hcross : ∀ k : Fin n, LevelSet.aux_has
      (((List.finRange n).filter (k < ·)).foldl (fun cr l =>
        Interval.plus cr (Interval.times (Interval.plus (Q k l) (Q l k)) (d l)))
        (LevelSet.step_pt zero))
      (∑ l, if k < l then (q k l + q l k) * δ l else 0) := by
    intro k
    have h := LevelSet.aux_foldl ((List.finRange n).filter (k < ·))
      (fun l => Interval.times (Interval.plus (Q k l) (Q l k)) (d l))
      (fun l => (q k l + q l k) * δ l) _ 0 LevelSet.aux_zero fun l _ =>
      SyntaxTree.contains_timesFloat (SyntaxTree.contains_plusFloat (hQ k l) (hQ l k)) (hd l)
    rw [zero_add, LevelSet.aux_sum_filter (fun l => k < l)] at h
    exact h
  -- the rows
  have h := LevelSet.aux_foldl (List.finRange n)
    (fun k => Interval.plus (Interval.times (Q k k) (Interval.power (d k) 2))
      (Interval.times (((List.finRange n).filter (k < ·)).foldl (fun cr l =>
        Interval.plus cr (Interval.times (Interval.plus (Q k l) (Q l k)) (d l)))
        (LevelSet.step_pt zero)) (d k)))
    (fun k => q k k * δ k ^ 2 + (∑ l, if k < l then (q k l + q l k) * δ l else 0) * δ k)
    _ 0 LevelSet.aux_zero fun k _ => SyntaxTree.contains_plusFloat
      (SyntaxTree.contains_timesFloat (hQ k k) (LevelSet.aux_square (hd k)))
      (SyntaxTree.contains_timesFloat (hcross k) (hd k))
  -- the fold is the sum over the rows
  rw [zero_add, ← Fin.sum_univ_def] at h
  have e : ∑ k, ∑ l, q k l * δ k * δ l
      = ∑ k, (q k k * δ k ^ 2 + (∑ l, if k < l then (q k l + q l k) * δ l else 0) * δ k) := by
    rw [← LevelSet.aux_sum_pairs fun k l => q k l * δ k * δ l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l _ => ?_
      split
      · ring
      · simp
  rw [e]
  exact h

/-- The trees of a regular box. -/
private theorem LevelSet.aux_regular {p : ℕ} {f : DynExpr 𝕋} {B : Interval (Vec 𝕋 n)}
    (h : LevelSet.step_regular p f B = true) : -- --- CONCL ---
    let ok := fun (e : DynExpr 𝕋) =>
      e.isRegularCheck p B (Interval.point Fin.elim0 : Interval (Vec 𝕋 0)) = true
    ok f ∧ (∀ v : Fin n, ok (f.diff n v)) ∧ (∀ v w : Fin n, ok ((f.diff n v).diff n w))
      ∧ ∀ v w u : Fin n, ok (((f.diff n v).diff n w).diff n u) := by -- --- PROOF ---
  simp only [LevelSet.step_regular, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at h
  exact ⟨h.1, fun v => (h.2 v).1, fun v w => ((h.2 v).2 w).1, fun v w u => ((h.2 v).2 w).2 u⟩

/-- The range of a tree regular on the box holds its value at a point of it. -/
private theorem LevelSet.aux_value {p : ℕ} {B : Interval (Vec 𝕋 n)} {e : DynExpr 𝕋}
    (he : e.isRegularCheck p B (Interval.point Fin.elim0 : Interval (Vec 𝕋 0)) = true)
    {x : Vec ℝ n} (hx : x ∈ B.toSet) : -- --- CONCL ---
    LevelSet.aux_has (LevelSet.step_rangeOf p B e)
      (e.eval x (Fin.elim0 : Vec ℝ 0)) := by -- --- PROOF ---
  have hu : (Fin.elim0 : Vec ℝ 0) ∈ (Interval.point Fin.elim0 : Interval (Vec 𝕋 0)).toSet :=
    fun i => i.elim0
  exact DynExpr.encloseFloat_mem_of_isInDomain (DynExpr.isRegularCheck_sound he).1 hx hu 0

/-- `f(x) = f(m) + g d + ½ d'H d + ⅙ d'T(ξ)dd` on a regular box. -/
private theorem LevelSet.aux_expansion {p : ℕ} {f : DynExpr 𝕋} {B : Interval (Vec 𝕋 n)}
    (h : LevelSet.step_regular p f B = true) {x m : Vec ℝ n} (hx : x ∈ B.toSet)
    (hm : m ∈ B.toSet) : -- --- CONCL ---
    ∃ ξ ∈ B.toSet, f.eval x (Fin.elim0 : Vec ℝ 0) = f.eval m (Fin.elim0 : Vec ℝ 0)
      + ∑ v : Fin n, (f.diff n v).eval m (Fin.elim0 : Vec ℝ 0) * (x - m) v
      + (∑ v : Fin n, ∑ w : Fin n, ((f.diff n v).diff n w).eval m (Fin.elim0 : Vec ℝ 0)
          * (x - m) v * (x - m) w) / 2
      + (∑ u : Fin n, (x - m) u * ∑ v : Fin n, ∑ w : Fin n,
          (((f.diff n v).diff n w).diff n u).eval ξ (Fin.elim0 : Vec ℝ 0)
            * (x - m) v * (x - m) w) / 6 := by -- --- PROOF ---
  obtain ⟨hf, h1, h2, h3⟩ := LevelSet.aux_regular h
  set d := x - m with hd
  -- the segment from `m` to `x` stays in the box
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, m + s • d ∈ B.toSet := by
    intro s hs i
    have a1 : toReal (B.inf i) ≤ m i := (hm i).1
    have a2 : m i ≤ toReal (B.sup i) := (hm i).2
    have a3 : toReal (B.inf i) ≤ x i := (hx i).1
    have a4 : x i ≤ toReal (B.sup i) := (hx i).2
    obtain ⟨hs0, hs1⟩ := hs
    show toReal (B.inf i) ≤ m i + s * (x i - m i) ∧ m i + s * (x i - m i) ≤ toReal (B.sup i)
    constructor <;> nlinarith
  have hreg : ∀ {e : DynExpr 𝕋},
      e.isRegularCheck p B (Interval.point Fin.elim0 : Interval (Vec 𝕋 0)) = true →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, e.IsRegularAt (m + s • d) (Fin.elim0 : Vec ℝ 0) :=
    fun he s hs => (DynExpr.isRegularCheck_sound he).2 _ (hseg s hs) _ fun i => i.elim0
  -- Taylor along the segment, the derivatives by the symbolic ones
  obtain ⟨c, hc, hT⟩ := LevelSet.aux_taylor
    (g := fun s => f.eval (m + s • d) Fin.elim0)
    (fun s hs => LevelSet.aux_line (hreg hf s hs))
    (fun s hs => HasDerivAt.fun_sum fun v _ => (LevelSet.aux_line (hreg (h1 v) s hs)).mul_const _)
    (fun s hs => HasDerivAt.fun_sum fun v _ => (HasDerivAt.fun_sum fun w _ =>
      (LevelSet.aux_line (hreg (h2 v w) s hs)).mul_const _).mul_const _)
  have h01 : m + (1 : ℝ) • d = x := by rw [one_smul, hd, add_sub_cancel]
  have h00 : m + (0 : ℝ) • d = m := by rw [zero_smul, add_zero]
  -- the sums rearranged
  refine ⟨_, hseg c hc, ?_⟩
  simp only [h01, h00] at hT
  rw [hT]
  congr 1
  · congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by ring
  · congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]; enter [2, v]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
      Finset.sum_congr rfl fun u _ => by ring

/-- The monomial of `αᵢ αⱼ`. -/
private theorem LevelSet.aux_monomial (a : Fin n → ℝ) (i j : Fin n) :
    ∏ k, a k ^ ((if k = i then 1 else 0) + (if k = j then 1 else 0)) = a i * a j := by
  simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
    Finset.mem_univ, if_true]

/-- The monomial of `αₒ`. -/
private theorem LevelSet.aux_monomial_one (a : Fin n → ℝ) (o : Fin n) :
    ∏ k, a k ^ (if k = o then 1 else 0) = a o := by
  simp only [pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- A list sum over the index pairs `i ≤ j`. -/
private theorem LevelSet.aux_sum_pairs_list (F : Fin n → Fin n → ℝ) : -- --- CONCL ---
    ((LevelSet.step_pairs n).map fun q => F q.1 q.2).sum
      = ∑ i, (F i i + ∑ j, if i < j then F i j else 0) := by -- --- PROOF ---
  have h1 : ((LevelSet.step_pairs n).map fun q => F q.1 q.2).sum
      = ∑ i, ∑ j, if i ≤ j then F i j else 0 := by
    rw [LevelSet.step_pairs, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
      Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, List.map_map, Function.comp_def]
    exact LevelSet.aux_sum_filter (fun j => i ≤ j) (F i)
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∀ j, (if i ≤ j then F i j else 0)
      = (if i = j then F i j else 0) + (if i < j then F i j else 0) := by
    intro j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.le, h.ne]
    · simp [h]
    · simp [not_le.mpr h, h.ne', not_lt_of_gt h]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The exact coefficient of `αᵢ αⱼ`. -/
private noncomputable def LevelSet.aux_A (r : Vec 𝕋 n) (g : 𝕋) (H : Fin n → Fin n → 𝕋)
    (i j : Fin n) : ℝ :=
  -(1 / 2) * (toReal (r i) * toReal (r j)
    * (if i = j then toReal (H i i) else toReal (H i j) + toReal (H j i))) / toReal g

/-- The exact coefficient of `αₒ`. -/
private noncomputable def LevelSet.aux_L (r g : Vec 𝕋 n) (var o : Fin n) : ℝ :=
  -toReal (g o) * toReal (r o) / toReal (g var)

omit [ToRat 𝕋] in
/-- The exact coefficients lie in their intervals. -/
private theorem LevelSet.aux_coeff {r g : Vec 𝕋 n} {var : Fin n} {H : Fin n → Fin n → 𝕋}
    (hg : ltStrict zero (g var) = true ∨ ltStrict (g var) zero = true) : -- --- CONCL ---
    (∀ i j, LevelSet.aux_has (LevelSet.step_quadCoeff H r (g var) i j)
      (LevelSet.aux_A r (g var) H i j))
    ∧ ∀ o, LevelSet.aux_has (LevelSet.step_linCoeff (g o) (r o) (g var))
      (LevelSet.aux_L r g var o) := by -- --- PROOF ---
  refine ⟨fun i j => ?_, fun o => ?_⟩
  · have hh : LevelSet.aux_has
        (if i = j then LevelSet.step_pt (H i i)
          else Interval.plus (LevelSet.step_pt (H i j)) (LevelSet.step_pt (H j i)))
        (if i = j then toReal (H i i) else toReal (H i j) + toReal (H j i)) := by
      split
      · exact LevelSet.aux_pt _
      · exact SyntaxTree.contains_plusFloat (LevelSet.aux_pt _) (LevelSet.aux_pt _)
    have hhalf : LevelSet.aux_has (LevelSet.step_pt (neg (half (one : 𝕋)))) (-(1 / 2)) := by
      have h := LevelSet.aux_pt (neg (half (one : 𝕋)))
      rwa [toReal_neg, toReal_half, toReal_one] at h
    exact LevelSet.aux_div (SyntaxTree.contains_timesFloat hhalf (SyntaxTree.contains_timesFloat
      (SyntaxTree.contains_timesFloat (LevelSet.aux_pt (r i)) (LevelSet.aux_pt (r j))) hh))
      (LevelSet.aux_pt (g var)) hg
  · have hn : LevelSet.aux_has (LevelSet.step_pt (neg (g o))) (-toReal (g o)) := by
      have h := LevelSet.aux_pt (neg (g o))
      rwa [toReal_neg] at h
    exact LevelSet.aux_div (SyntaxTree.contains_timesFloat hn (LevelSet.aux_pt (r o)))
      (LevelSet.aux_pt (g var)) hg

omit [ToRat 𝕋] in
/-- The expansion solved for the state `var`. -/
private theorem LevelSet.aux_dvar {r : Vec 𝕋 n} {var : Fin n} {f₀ m₀ : 𝕋} {g : Vec 𝕋 n}
    {H : Fin n → Fin n → 𝕋} {d a : Fin n → ℝ} {e : ℝ} (hg0 : toReal (g var) ≠ 0)
    (hda : ∀ i, d i = toReal (r i) * a i)
    (heq : toReal f₀ + ∑ v, toReal (g v) * d v
      + (∑ v, ∑ w, toReal (H v w) * d v * d w) / 2 + e = 0) : -- --- CONCL ---
    toReal m₀ + d var = (toReal m₀ - (toReal f₀ + e) / toReal (g var))
      + ((LevelSet.step_pairs n).map fun q =>
          LevelSet.aux_A r (g var) H q.1 q.2 * (a q.1 * a q.2)).sum
      + (((List.finRange n).filter (· ≠ var)).map fun o =>
          LevelSet.aux_L r g var o * a o).sum := by -- --- PROOF ---
  -- the quadratic columns are the Hessian term
  have hquad : ((LevelSet.step_pairs n).map fun q =>
      LevelSet.aux_A r (g var) H q.1 q.2 * (a q.1 * a q.2)).sum
      = -((∑ v, ∑ w, toReal (H v w) * d v * d w) / 2) / toReal (g var) := by
    rw [LevelSet.aux_sum_pairs_list fun i j => LevelSet.aux_A r (g var) H i j * (a i * a j),
      ← LevelSet.aux_sum_pairs fun v w => toReal (H v w) * d v * d w, neg_div,
      Finset.sum_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_div, add_div, neg_add, Finset.sum_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1
    · rw [hda i]
      simp only [LevelSet.aux_A, if_true]
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      split
      · next hij =>
        rw [hda i, hda j]
        simp only [LevelSet.aux_A, if_neg hij.ne]
        ring
      · simp
  -- the linear columns are the gradient without var
  have hlin : (((List.finRange n).filter (· ≠ var)).map fun o =>
      LevelSet.aux_L r g var o * a o).sum
      = -(∑ v, toReal (g v) * d v - toReal (g var) * d var) / toReal (g var) := by
    have h1 : ∀ o, (if o ≠ var then LevelSet.aux_L r g var o * a o else 0)
        = -(toReal (g o) * d o) / toReal (g var)
          - (if o = var then -(toReal (g o) * d o) / toReal (g var) else 0) := by
      intro o
      have h2 : LevelSet.aux_L r g var o * a o = -(toReal (g o) * d o) / toReal (g var) := by
        rw [hda o]
        simp only [LevelSet.aux_L]
        ring
      by_cases h : o = var <;> simp [h, h2]
    rw [LevelSet.aux_sum_filter (fun o => o ≠ var), Finset.sum_congr rfl fun o _ => h1 o,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), ← Finset.sum_div,
      Finset.sum_neg_distrib]
    ring
  -- the expansion, solved
  have hsum : ∑ v, toReal (g v) * d v
      = -(toReal f₀ + (∑ v, ∑ w, toReal (H v w) * d v * d w) / 2 + e) := by linarith
  rw [hquad, hlin, hsum]
  field_simp
  ring

/-- The columns of the solved set. -/
private def LevelSet.aux_columns (r : Vec 𝕋 n) (var : Fin n) (g : Vec 𝕋 n)
    (H : Fin n → Fin n → 𝕋) : List ((Fin n → ℕ) × Vec 𝕋 n) :=
  ((LevelSet.step_pairs n).map fun q => (q, LevelSet.step_quadCoeff H r (g var) q.1 q.2)).map
      (fun q => LevelSet.step_quadColumn var q.1.1 q.1.2 (q.2.inf 0))
    ++ (((List.finRange n).filter (· ≠ var)).map fun o =>
      (o, LevelSet.step_linCoeff (g o) (r o) (g var))).map
      (fun o => LevelSet.step_linColumn var o.1 (o.2.inf 0) (r o.1))

omit [ToRat 𝕋] in
/-- Row `i` of the dependent part: the stored coefficients in row `var`, `dᵢ` elsewhere. -/
private theorem LevelSet.aux_row {r : Vec 𝕋 n} {var : Fin n} {g : Vec 𝕋 n}
    {H : Fin n → Fin n → 𝕋} {d a : Fin n → ℝ} (hda : ∀ i, d i = toReal (r i) * a i)
    (i : Fin n) : -- --- CONCL ---
    ((LevelSet.aux_columns r var g H).map fun c => toReal (c.2 i) * ∏ k, a k ^ c.1 k).sum
      = if i = var then
          ((LevelSet.step_pairs n).map fun q =>
            toReal ((LevelSet.step_quadCoeff H r (g var) q.1 q.2).inf 0) * (a q.1 * a q.2)).sum
          + (((List.finRange n).filter (· ≠ var)).map fun o =>
            toReal ((LevelSet.step_linCoeff (g o) (r o) (g var)).inf 0) * a o).sum
        else d i := by -- --- PROOF ---
  -- a quadratic column in row i
  have hq : ∀ q : Fin n × Fin n,
      toReal ((LevelSet.step_quadColumn var q.1 q.2
          ((LevelSet.step_quadCoeff H r (g var) q.1 q.2).inf 0)).2 i)
        * ∏ k, a k ^ (LevelSet.step_quadColumn var q.1 q.2
          ((LevelSet.step_quadCoeff H r (g var) q.1 q.2).inf 0)).1 k
      = if i = var then
          toReal ((LevelSet.step_quadCoeff H r (g var) q.1 q.2).inf 0) * (a q.1 * a q.2)
        else 0 := by
    intro q
    simp only [LevelSet.step_quadColumn, LevelSet.aux_monomial]
    split
    · rfl
    · rw [toReal_zero, zero_mul]
  -- a linear column in row i
  have hl : ∀ o : Fin n,
      toReal ((LevelSet.step_linColumn var o
          ((LevelSet.step_linCoeff (g o) (r o) (g var)).inf 0) (r o)).2 i)
        * ∏ k, a k ^ (LevelSet.step_linColumn var o
          ((LevelSet.step_linCoeff (g o) (r o) (g var)).inf 0) (r o)).1 k
      = if i = var then toReal ((LevelSet.step_linCoeff (g o) (r o) (g var)).inf 0) * a o
        else if i = o then toReal (r o) * a o else 0 := by
    intro o
    simp only [LevelSet.step_linColumn, LevelSet.aux_monomial_one]
    split
    · rfl
    split
    · rfl
    · rw [toReal_zero, zero_mul]
  -- summed over all columns
  unfold LevelSet.aux_columns
  rw [List.map_append, List.sum_append, List.map_map, List.map_map, List.map_map, List.map_map]
  simp only [Function.comp_def, hq, hl]
  by_cases hi : i = var
  · simp only [if_pos hi]
  · simp only [if_neg hi]
    have h1 : ∀ o, (if o ≠ var then (if i = o then toReal (r o) * a o else 0) else 0)
        = if i = o then toReal (r o) * a o else 0 := by
      intro o
      by_cases h : i = o
      · subst h
        simp [hi]
      · simp [h]
    have h2 : ((LevelSet.step_pairs n).map fun _ => (0 : ℝ)).sum = 0 := by simp
    rw [h2, zero_add, LevelSet.aux_sum_filter (fun o => o ≠ var),
      Finset.sum_congr rfl fun o _ => h1 o, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hda i]

/-- A list sum of differences. -/
private theorem LevelSet.aux_sum_sub {β : Type} (l : List β) (u v : β → ℝ) :
    (l.map fun b => u b - v b).sum = (l.map u).sum - (l.map v).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- A list sum is bounded termwise. -/
private theorem LevelSet.aux_abs_sum {β : Type} (l : List β) (u v : β → ℝ)
    (h : ∀ b ∈ l, |u b| ≤ v b) : -- --- CONCL ---
    |(l.map u).sum| ≤ (l.map v).sum := by -- --- PROOF ---
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h b List.mem_cons_self)
      (ih fun c hc => h c (List.mem_cons_of_mem _ hc)))

omit [ToRat 𝕋] in
/-- Storing the lower end of an interval costs at most its width. -/
private theorem LevelSet.aux_width {I : Interval (Vec 𝕋 1)} {y c : ℝ} (h : LevelSet.aux_has I y)
    (hc : |c| ≤ 1) : -- --- CONCL ---
    |y * c - toReal (I.inf 0) * c| ≤ toReal (subUp (I.sup 0) (I.inf 0)) := by -- --- PROOF ---
  rw [← sub_mul, abs_mul]
  have h0 : 0 ≤ y - toReal (I.inf 0) := sub_nonneg.mpr h.1
  refine (mul_le_of_le_one_right (abs_nonneg _) hc).trans ?_
  rw [abs_of_nonneg h0]
  exact (sub_le_sub_right h.2 _).trans (sub_le_subUp _ _)

omit [ToRat 𝕋] in
/-- A point of the interval lies within its midpoint's radius. -/
private theorem LevelSet.aux_radius {Q : Interval (Vec 𝕋 1)} {y : ℝ} (hQ : LevelSet.aux_has Q y)
    (c : 𝕋) : -- --- CONCL ---
    |y - toReal c| ≤ toReal (maximum (subUp (Q.sup 0) c) (subUp c (Q.inf 0))) := by -- --- PROOF ---
  rw [toReal_maximum]
  have h1 := (sub_le_sub_right hQ.2 (toReal c)).trans (sub_le_subUp (Q.sup 0) c)
  have h2 := (sub_le_sub_left hQ.1 (toReal c)).trans (sub_le_subUp c (Q.inf 0))
  have h3 := le_max_right (toReal (subUp (Q.sup 0) c)) (toReal (subUp c (Q.inf 0)))
  have h4 := le_max_left (toReal (subUp (Q.sup 0) c)) (toReal (subUp c (Q.inf 0)))
  exact abs_le.mpr ⟨by linarith, le_trans h1 h4⟩

/-- The center's interval of the solved state. -/
private def LevelSet.aux_Q (m₀ f₀ g : 𝕋) (E : Interval (Vec 𝕋 1)) : Interval (Vec 𝕋 1) :=
  Interval.minus (LevelSet.step_pt m₀)
    ((Interval.plus (LevelSet.step_pt f₀) E).rdivide (LevelSet.step_pt g))

/-- The stored center of the solved state. -/
private def LevelSet.aux_cv (Q : Interval (Vec 𝕋 1)) : 𝕋 :=
  (LevelSet.step_middle (Q.inf 0, Q.sup 0)).1

/-- The widths of the coefficients' intervals. -/
private def LevelSet.aux_widths (r : Vec 𝕋 n) (var : Fin n) (g : Vec 𝕋 n)
    (H : Fin n → Fin n → 𝕋) : List 𝕋 :=
  (((LevelSet.step_pairs n).map fun q => (q, LevelSet.step_quadCoeff H r (g var) q.1 q.2)).map
      fun q => subUp (q.2.sup 0) (q.2.inf 0))
    ++ ((((List.finRange n).filter (· ≠ var)).map fun o =>
      (o, LevelSet.step_linCoeff (g o) (r o) (g var))).map fun o => subUp (o.2.sup 0) (o.2.inf 0))

/-- The independent generator of row `var`. -/
private def LevelSet.aux_s (Q : Interval (Vec 𝕋 1)) (widths : List 𝕋) : 𝕋 :=
  addUp (maximum (subUp (Q.sup 0) (LevelSet.aux_cv Q)) (subUp (LevelSet.aux_cv Q) (Q.inf 0)))
    (sumUp fun l : Fin widths.length => widths[l])

omit [ToRat 𝕋] in
/-- The coefficients' roundings are at most the sum of their widths. -/
private theorem LevelSet.aux_slack {r : Vec 𝕋 n} {var : Fin n} {g : Vec 𝕋 n}
    {H : Fin n → Fin n → 𝕋} {a : Fin n → ℝ} (ha : ∀ i, |a i| ≤ 1)
    (hg : ltStrict zero (g var) = true ∨ ltStrict (g var) zero = true) : -- --- CONCL ---
    |((LevelSet.step_pairs n).map fun q => LevelSet.aux_A r (g var) H q.1 q.2 * (a q.1 * a q.2)
        - toReal ((LevelSet.step_quadCoeff H r (g var) q.1 q.2).inf 0) * (a q.1 * a q.2)).sum|
      + |(((List.finRange n).filter (· ≠ var)).map fun o => LevelSet.aux_L r g var o * a o
        - toReal ((LevelSet.step_linCoeff (g o) (r o) (g var)).inf 0) * a o).sum|
      ≤ toReal (sumUp fun l : Fin (LevelSet.aux_widths r var g H).length =>
        (LevelSet.aux_widths r var g H)[l]) := by -- --- PROOF ---
  obtain ⟨hA, hL⟩ := LevelSet.aux_coeff (r := r) (H := H) hg
  have h3 : ((LevelSet.aux_widths r var g H).map toReal).sum
      ≤ toReal (sumUp fun l : Fin (LevelSet.aux_widths r var g H).length =>
        (LevelSet.aux_widths r var g H)[l]) := by
    rw [← Fin.sum_univ_fun_getElem _ toReal]
    exact sum_le_sumUp _
  refine le_trans ?_ h3
  unfold LevelSet.aux_widths
  rw [List.map_append, List.sum_append, List.map_map, List.map_map, List.map_map, List.map_map]
  refine add_le_add (LevelSet.aux_abs_sum _ _ _ fun q _ => ?_)
    (LevelSet.aux_abs_sum _ _ _ fun o _ => LevelSet.aux_width (hL o) (ha o))
  refine LevelSet.aux_width (hA q.1 q.2) ?_
  rw [abs_mul]
  exact mul_le_one₀ (ha _) (abs_nonneg _) (ha _)

omit [ToRat 𝕋] in
/-- Row `var`: the exact solution is the stored one plus a multiple of the generator. -/
private theorem LevelSet.aux_beta {r : Vec 𝕋 n} {var : Fin n} {f₀ m₀ : 𝕋} {g : Vec 𝕋 n}
    {H : Fin n → Fin n → 𝕋} {E : Interval (Vec 𝕋 1)} {a : Fin n → ℝ} {e : ℝ}
    (ha : ∀ i, |a i| ≤ 1)
    (hg : ltStrict zero (g var) = true ∨ ltStrict (g var) zero = true)
    (he : LevelSet.aux_has E e) : -- --- CONCL ---
    ∃ β : ℝ, |β| ≤ 1 ∧
      (toReal m₀ - (toReal f₀ + e) / toReal (g var))
        + ((LevelSet.step_pairs n).map fun q =>
            LevelSet.aux_A r (g var) H q.1 q.2 * (a q.1 * a q.2)).sum
        + (((List.finRange n).filter (· ≠ var)).map fun o =>
            LevelSet.aux_L r g var o * a o).sum
      = toReal (LevelSet.aux_cv (LevelSet.aux_Q m₀ f₀ (g var) E))
        + (((LevelSet.step_pairs n).map fun q =>
              toReal ((LevelSet.step_quadCoeff H r (g var) q.1 q.2).inf 0) * (a q.1 * a q.2)).sum
          + (((List.finRange n).filter (· ≠ var)).map fun o =>
              toReal ((LevelSet.step_linCoeff (g o) (r o) (g var)).inf 0) * a o).sum)
        + toReal (LevelSet.aux_s (LevelSet.aux_Q m₀ f₀ (g var) E)
            (LevelSet.aux_widths r var g H)) * β := by -- --- PROOF ---
  -- the center and the coefficients lie in their intervals
  have hQ : LevelSet.aux_has (LevelSet.aux_Q m₀ f₀ (g var) E)
      (toReal m₀ - (toReal f₀ + e) / toReal (g var)) :=
    SyntaxTree.contains_minusFloat (LevelSet.aux_pt m₀)
      (LevelSet.aux_div (SyntaxTree.contains_plusFloat (LevelSet.aux_pt f₀) he)
        (LevelSet.aux_pt (g var)) hg)
  have hQr := LevelSet.aux_radius hQ (LevelSet.aux_cv (LevelSet.aux_Q m₀ f₀ (g var) E))
  have hslk := LevelSet.aux_slack (r := r) (H := H) ha hg
  rw [LevelSet.aux_sum_sub, LevelSet.aux_sum_sub] at hslk
  unfold LevelSet.aux_s
  -- name the parts of the residual
  generalize LevelSet.aux_Q m₀ f₀ (g var) E = Q at hQr ⊢
  generalize LevelSet.aux_cv Q = cv at hQr ⊢
  generalize toReal m₀ - (toReal f₀ + e) / toReal (g var) = y at hQr ⊢
  generalize ((LevelSet.step_pairs n).map fun q =>
    LevelSet.aux_A r (g var) H q.1 q.2 * (a q.1 * a q.2)).sum = A at hslk ⊢
  generalize ((LevelSet.step_pairs n).map fun q =>
    toReal ((LevelSet.step_quadCoeff H r (g var) q.1 q.2).inf 0) * (a q.1 * a q.2)).sum
    = A' at hslk ⊢
  generalize (((List.finRange n).filter (· ≠ var)).map fun o =>
    LevelSet.aux_L r g var o * a o).sum = L at hslk ⊢
  generalize (((List.finRange n).filter (· ≠ var)).map fun o =>
    toReal ((LevelSet.step_linCoeff (g o) (r o) (g var)).inf 0) * a o).sum = L' at hslk ⊢
  generalize (sumUp fun l : Fin (LevelSet.aux_widths r var g H).length =>
    (LevelSet.aux_widths r var g H)[l]) = slack at hslk ⊢
  generalize maximum (subUp (Q.sup 0) cv) (subUp cv (Q.inf 0)) = radius at hQr ⊢
  set s := addUp radius slack
  -- what the stored values leave is at most the independent generator
  set res := (y - toReal cv) + (A - A') + (L - L') with hres_def
  have hres : |res| ≤ toReal s := by
    refine le_trans ?_ (add_le_addUp radius slack)
    have h1 := abs_add_le ((y - toReal cv) + (A - A')) (L - L')
    have h2 := abs_add_le (y - toReal cv) (A - A')
    linarith
  have h0 : 0 ≤ toReal s := (abs_nonneg _).trans hres
  refine ⟨res / toReal s, ?_, ?_⟩
  · rw [abs_div, abs_of_nonneg h0]
    exact div_le_one_of_le₀ hres h0
  · have hβs : toReal s * (res / toReal s) = res := by
      rcases eq_or_ne (toReal s) 0 with hs0 | hs0
      · have : res = 0 := abs_nonpos_iff.mp (hs0 ▸ hres)
        rw [this, hs0, zero_mul]
      · rw [mul_div_cancel₀ _ hs0]
    rw [hβs, hres_def]
    ring

omit [ToRat 𝕋] in
/-- The solved set, read row by row. -/
private theorem LevelSet.aux_mem_solved {m r : Vec 𝕋 n} {var : Fin n} {f₀ : 𝕋} {g : Vec 𝕋 n}
    {H : Fin n → Fin n → 𝕋} {E : Interval (Vec 𝕋 1)} {x : Vec ℝ n} {a : Fin n → ℝ} {β : ℝ}
    (ha : ∀ i, |a i| ≤ 1) (hβ : |β| ≤ 1)
    (hrow : ∀ i, x i = toReal (if i = var then
          LevelSet.aux_cv (LevelSet.aux_Q (m var) f₀ (g var) E) else m i)
      + ((LevelSet.aux_columns r var g H).map fun c => toReal (c.2 i) * ∏ k, a k ^ c.1 k).sum
      + toReal (if i = var then LevelSet.aux_s (LevelSet.aux_Q (m var) f₀ (g var) E)
          (LevelSet.aux_widths r var g H) else zero) * β) : -- --- CONCL ---
    x ∈ (LevelSet.step_solved m r var f₀ g H E).toSet := by -- --- PROOF ---
  refine Set.mem_add.mpr ⟨x, ?_, 0, ?_, add_zero x⟩
  · refine PolyZonotope.mem_nominalSet_iff.mpr ⟨a, fun _ => β, ha, fun _ => hβ, fun i => ?_⟩
    show x i = toReal (if i = var then
          LevelSet.aux_cv (LevelSet.aux_Q (m var) f₀ (g var) E) else m i)
      + (∑ l : Fin (LevelSet.aux_columns r var g H).length,
          toReal ((LevelSet.aux_columns r var g H)[l].2 i)
            * ∏ k, a k ^ (LevelSet.aux_columns r var g H)[l].1 k)
      + ∑ _j : Fin 1, toReal (if i = var then LevelSet.aux_s
          (LevelSet.aux_Q (m var) f₀ (g var) E) (LevelSet.aux_widths r var g H) else zero) * β
    rw [Fin.sum_univ_one, hrow i]
    congr 2
    exact ((Fin.sum_univ_fun_getElem (LevelSet.aux_columns r var g H)
      (fun c => toReal (c.2 i) * ∏ k, a k ^ c.1 k))).symm
  · intro i
    change toReal (zero : 𝕋) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ toReal (zero : 𝕋)
    rw [toReal_zero]
    exact ⟨le_rfl, le_rfl⟩

omit [ToRat 𝕋] in
/-- The solved set holds `m + d` for every deviation that satisfies the expansion. -/
private theorem LevelSet.aux_solved {m r : Vec 𝕋 n} {var : Fin n} {f₀ : 𝕋} {g : Vec 𝕋 n}
    {H : Fin n → Fin n → 𝕋} {E : Interval (Vec 𝕋 1)} {x : Vec ℝ n} {d : Fin n → ℝ} {e : ℝ}
    (hg : ltStrict zero (g var) = true ∨ ltStrict (g var) zero = true)
    (hr : ∀ i, |d i| ≤ toReal (r i)) (hx : ∀ i, x i = toReal (m i) + d i)
    (he : LevelSet.aux_has E e)
    (heq : toReal f₀ + ∑ v, toReal (g v) * d v
      + (∑ v, ∑ w, toReal (H v w) * d v * d w) / 2 + e = 0) : -- --- CONCL ---
    x ∈ (LevelSet.step_solved m r var f₀ g H E).toSet := by -- --- PROOF ---
  have hg0 : toReal (g var) ≠ 0 := by
    rcases hg with h | h
    · have := toReal_lt_of_ltStrict h
      rw [toReal_zero] at this
      exact this.ne'
    · have := toReal_lt_of_ltStrict h
      rw [toReal_zero] at this
      exact this.ne
  -- the factors
  have h0 : ∀ i, 0 ≤ toReal (r i) := fun i => (abs_nonneg _).trans (hr i)
  have ha : ∀ i, |d i / toReal (r i)| ≤ 1 := by
    intro i
    rw [abs_div, abs_of_nonneg (h0 i)]
    exact div_le_one_of_le₀ (hr i) (h0 i)
  have hda : ∀ i, d i = toReal (r i) * (d i / toReal (r i)) := by
    intro i
    rcases eq_or_ne (toReal (r i)) 0 with h | h
    · have : d i = 0 := abs_nonpos_iff.mp (h ▸ hr i)
      rw [this, h, zero_mul]
    · rw [mul_div_cancel₀ _ h]
  have hdvar := LevelSet.aux_dvar (m₀ := m var) (a := fun i => d i / toReal (r i)) hg0 hda heq
  obtain ⟨β, hβ, hrow⟩ := LevelSet.aux_beta (r := r) (H := H) (m₀ := m var) (f₀ := f₀)
    (a := fun i => d i / toReal (r i)) ha hg he
  refine LevelSet.aux_mem_solved (a := fun i => d i / toReal (r i)) (β := β) ha hβ fun i => ?_
  rw [LevelSet.aux_row (d := d) hda i]
  by_cases hi : i = var
  · rw [if_pos hi, if_pos hi, if_pos hi, hx i, hi, hdvar]
    exact hrow
  · rw [if_neg hi, if_neg hi, if_neg hi, toReal_zero, zero_mul, add_zero, hx i]

/-- What a result of the intersection holds. -/
private abbrev LevelSet.aux_result
    (R : Interval (Vec 𝕋 n) ⊕ PolyZonotope (Vec 𝕋 n)) : Set (Vec ℝ n) :=
  R.elim (fun B => B.toSet) fun P => P.toSet

/-- The expansion keeps every point of the box on the level set. -/
private theorem LevelSet.aux_expand {p : ℕ} {f : DynExpr 𝕋} {B : Interval (Vec 𝕋 n)}
    (order : ℕ → Array (Array ℕ) → Array ℕ) {x : Vec ℝ n} (hx : x ∈ B.toSet)
    (hf : f.eval x (Fin.elim0 : Vec ℝ 0) = 0) : -- --- CONCL ---
    x ∈ LevelSet.aux_result (LevelSet.step_expand p f B order) := by -- --- PROOF ---
  unfold LevelSet.step_expand
  dsimp only
  set m := LevelSet.step_center B with hm_def
  split
  swap
  · exact hx
  next hreg =>
  simp only [Bool.and_eq_true] at hreg
  obtain ⟨⟨hB, hM⟩, hsix⟩ := hreg
  split
  swap
  · exact hx
  next hv =>
  split
  swap
  · exact hx
  next htest =>
  simp only [Bool.and_eq_true, Bool.or_eq_true] at htest
  set var : Fin n := ⟨_, hv⟩ with hvar
  -- the midpoint, the radius and the deviations
  have hlo : ∀ i, toReal (B.inf i) ≤ x i := fun i => (hx i).1
  have hhi : ∀ i, x i ≤ toReal (B.sup i) := fun i => (hx i).2
  have hmB : toRealVec m ∈ B.toSet := by
    intro i
    change toReal (B.inf i) ≤ toReal (m i) ∧ toReal (m i) ≤ toReal (B.sup i)
    simp only [hm_def, LevelSet.step_center, toReal_maximum, toReal_minimum]
    exact ⟨le_max_left _ _, max_le ((hlo i).trans (hhi i)) (min_le_left _ _)⟩
  set d : Fin n → ℝ := fun i => x i - toReal (m i) with hd_def
  have hreach : ∀ i, |d i| ≤ toReal (LevelSet.step_reach B m i) := by
    intro i
    have h1 := (sub_le_sub_left (hlo i) (toReal (m i))).trans (sub_le_subUp (m i) (B.inf i))
    have h2 := (sub_le_sub_right (hhi i) (toReal (m i))).trans (sub_le_subUp (B.sup i) (m i))
    simp only [LevelSet.step_reach, toReal_maximum, hd_def]
    have h3 := le_max_left (toReal (subUp (m i) (B.inf i))) (toReal (subUp (B.sup i) (m i)))
    have h4 := le_max_right (toReal (subUp (m i) (B.inf i))) (toReal (subUp (B.sup i) (m i)))
    exact abs_le.mpr ⟨by linarith, le_trans h2 h4⟩
  have hdev : ∀ i, LevelSet.aux_has (LevelSet.step_dev B m i) (d i) := by
    intro i
    exact ⟨(subDown_le_sub _ _).trans (sub_le_sub_right (hlo i) _),
      (sub_le_sub_right (hhi i) _).trans (sub_le_subUp _ _)⟩
  -- the values at the midpoint
  obtain ⟨hMf, hMg, hMH, -⟩ := LevelSet.aux_regular hM
  have hpt : toRealVec m ∈ (Interval.point m).toSet := Interval.mem_point (α := Vec 𝕋 n) m
  have hF := LevelSet.aux_value hMf hpt
  have hG := fun v : Fin n => LevelSet.aux_value (hMg v) hpt
  have hHv := fun v w : Fin n => LevelSet.aux_value (hMH v w) hpt
  obtain ⟨ξ, hξ, hexp⟩ := LevelSet.aux_expansion hB hx hmB
  -- the remainder
  have hsix1 : 0 < toReal (LevelSet.step_six (𝕋 := 𝕋)).1 := by
    have := toReal_lt_of_ltStrict hsix
    rwa [toReal_zero] at this
  have hsix6 : toReal (LevelSet.step_six (𝕋 := 𝕋)).1 ≤ 6
      ∧ 6 ≤ toReal (LevelSet.step_six (𝕋 := 𝕋)).2 := by
    have l1 := addDown_le_add (one : 𝕋) one
    have l2 := addDown_le_add (addDown (one : 𝕋) one) (addDown one one)
    have l3 := addDown_le_add (addDown (addDown (one : 𝕋) one) (addDown one one))
      (addDown one one)
    have u1 := add_le_addUp (one : 𝕋) one
    have u2 := add_le_addUp (addUp (one : 𝕋) one) (addUp one one)
    have u3 := add_le_addUp (addUp (addUp (one : 𝕋) one) (addUp one one)) (addUp one one)
    rw [toReal_one] at l1 u1
    simp only [LevelSet.step_six]
    exact ⟨by linarith, by linarith⟩
  -- 1/6 from the bounds of 6
  have hsixth : LevelSet.aux_has
      (⟨fun _ => divDown one (LevelSet.step_six (𝕋 := 𝕋)).2,
        fun _ => divUp one LevelSet.step_six.1⟩ : Interval (Vec 𝕋 1)) (1 / 6) := by
    constructor
    · have h := divDown_le_div (one : 𝕋) (LevelSet.step_six (𝕋 := 𝕋)).2
        (lt_of_lt_of_le (by norm_num) hsix6.2)
      rw [toReal_one] at h
      exact h.trans (one_div_le_one_div_of_le (by norm_num) hsix6.2)
    · have h := div_le_divUp (one : 𝕋) (LevelSet.step_six (𝕋 := 𝕋)).1 hsix1
      rw [toReal_one] at h
      exact (one_div_le_one_div_of_le hsix1 hsix6.1).trans h
  obtain ⟨-, -, -, hB3⟩ := LevelSet.aux_regular hB
  set rem : ℝ := (∑ u : Fin n, d u * ∑ v : Fin n, ∑ w : Fin n,
    (((f.diff n v).diff n w).diff n u).eval ξ (Fin.elim0 : Vec ℝ 0) * d v * d w) / 6 with hrem_def
  -- the remainder, summed over the third derivatives
  have hrem : LevelSet.aux_has (LevelSet.step_remainder p f B (LevelSet.step_dev B m)) rem := by
    have h := LevelSet.aux_foldl (List.finRange n) _
      (fun u => (1 / 6 * d u) * ∑ v : Fin n, ∑ w : Fin n,
        (((f.diff n v).diff n w).diff n u).eval ξ (Fin.elim0 : Vec ℝ 0) * d v * d w)
      _ 0 LevelSet.aux_zero fun u _ => SyntaxTree.contains_timesFloat
        (SyntaxTree.contains_timesFloat hsixth (hdev u))
        (LevelSet.aux_quad (fun v w => LevelSet.aux_value (hB3 v w u) hξ) hdev)
    rw [zero_add, ← Fin.sum_univ_def] at h
    have e : rem = ∑ u : Fin n, (1 / 6 * d u) * ∑ v : Fin n, ∑ w : Fin n,
        (((f.diff n v).diff n w).diff n u).eval ξ (Fin.elim0 : Vec ℝ 0) * d v * d w := by
      rw [hrem_def, Finset.sum_div]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [e]
    exact h
  -- what the stored values leave
  set f₀ := (LevelSet.step_value p m f).inf 0 with hf₀
  set g : Vec 𝕋 n := fun v => (LevelSet.step_value p m (f.diff n v)).inf 0 with hg_def
  set H := fun v w : Fin n => (LevelSet.step_value p m ((f.diff n v).diff n w)).inf 0 with hH_def
  set e : ℝ := (f.eval (toRealVec m) (Fin.elim0 : Vec ℝ 0) - toReal f₀)
    + ∑ v : Fin n, ((f.diff n v).eval (toRealVec m) (Fin.elim0 : Vec ℝ 0) - toReal (g v)) * d v
    + 1 / 2 * (∑ v : Fin n, ∑ w : Fin n,
        (((f.diff n v).diff n w).eval (toRealVec m) (Fin.elim0 : Vec ℝ 0) - toReal (H v w))
          * d v * d w) + rem with he_def
  -- the value, gradient and Hessian errors and the remainder
  have he : LevelSet.aux_has (LevelSet.step_left p f B m (LevelSet.step_dev B m)) e := by
    have hslope := LevelSet.aux_foldl (List.finRange n) _
      (fun v => ((f.diff n v).eval (toRealVec m) (Fin.elim0 : Vec ℝ 0) - toReal (g v)) * d v)
      _ 0 LevelSet.aux_zero fun v _ => SyntaxTree.contains_timesFloat
        (SyntaxTree.contains_minusFloat (hG v) (LevelSet.aux_pt (g v))) (hdev v)
    rw [zero_add, ← Fin.sum_univ_def] at hslope
    have hhalf : LevelSet.aux_has (LevelSet.step_pt (half (one : 𝕋))) (1 / 2) := by
      have h := LevelSet.aux_pt (half (one : 𝕋))
      rwa [toReal_half, toReal_one] at h
    exact SyntaxTree.contains_plusFloat (SyntaxTree.contains_plusFloat
      (SyntaxTree.contains_plusFloat
        (SyntaxTree.contains_minusFloat hF (LevelSet.aux_pt f₀)) hslope)
      (SyntaxTree.contains_timesFloat hhalf (LevelSet.aux_quad
        (fun v w => SyntaxTree.contains_minusFloat (hHv v w) (LevelSet.aux_pt (H v w))) hdev)))
      hrem
  have hxm : x - toRealVec m = d := rfl
  rw [hf, hxm] at hexp
  -- f(x) = 0 in the stored values
  have heq : toReal f₀ + ∑ v : Fin n, toReal (g v) * d v
      + (∑ v : Fin n, ∑ w : Fin n, toReal (H v w) * d v * d w) / 2 + e = 0 := by
    rw [he_def]
    simp only [sub_mul, Finset.sum_sub_distrib, hrem_def]
    linarith
  have hsolved := LevelSet.aux_solved (m := m) (r := LevelSet.step_reach B m) (var := var)
    (f₀ := f₀) (g := g) (H := H) (x := x) (d := d) (e := e) htest.1 hreach
    (fun i => by simp only [hd_def]; ring) he heq
  exact PolyZonotope.nonzeroIndepGens_outer _ (PolyZonotope.construct_outer _ order hsolved)

omit [ToRat 𝕋] in
/-- The box of the set holds its points. -/
private theorem LevelSet.aux_setBox {S : PolyZonotope (Vec 𝕋 n)} {x : Vec ℝ n}
    (hx : x ∈ S.toSet) : -- --- CONCL ---
    x ∈ (LevelSet.step_setBox S).toSet := by -- --- PROOF ---
  -- a set with extent has its interval
  unfold LevelSet.step_setBox
  split
  swap
  · exact PolyZonotope.interval_contains S hx
  next h =>
  obtain ⟨hq, hE⟩ := h
  obtain ⟨z, hz, e, he, rfl⟩ := Set.mem_add.mp hx
  obtain ⟨a, β, _, _, hzi⟩ := PolyZonotope.mem_nominalSet_iff.mp hz
  simp only [List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq] at hE
  intro i
  have hβ : ∑ j : Fin S.q, toReal (S.GI j i) * β j = 0 :=
    Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
  -- without extent every monomial is one
  have hsum : z i = toReal (S.c i) + ∑ l, toReal (S.G l i) := by
    have h1 : z i = toReal (S.c i)
        + (∑ l, toReal (S.G l i) * Real.PolyZonotope.monomial S.E a l)
        + ∑ j, toReal (S.GI j i) * β j := hzi i
    rw [h1, hβ, add_zero]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    have : Real.PolyZonotope.monomial S.E a l = 1 :=
      Finset.prod_eq_one fun k _ => by rw [hE k l, pow_zero]
    rw [this, mul_one]
  -- the rounded sums bound the point and its error
  have e1 : toReal (S.I_error.inf i) ≤ e i := (he i).1
  have e2 : e i ≤ toReal (S.I_error.sup i) := (he i).2
  show toReal (addDown (addDown (S.c i) (sumDown fun l => S.G l i)) (S.I_error.inf i))
      ≤ z i + e i
    ∧ z i + e i ≤ toReal (addUp (addUp (S.c i) (sumUp fun l => S.G l i)) (S.I_error.sup i))
  have d1 := addDown_le_add (addDown (S.c i) (sumDown fun l => S.G l i)) (S.I_error.inf i)
  have d2 := addDown_le_add (S.c i) (sumDown fun l => S.G l i)
  have d3 := sumDown_le_sum fun l => S.G l i
  have u1 := add_le_addUp (addUp (S.c i) (sumUp fun l => S.G l i)) (S.I_error.sup i)
  have u2 := add_le_addUp (S.c i) (sumUp fun l => S.G l i)
  have u3 := sum_le_sumUp fun l => S.G l i
  rw [hsum]
  exact ⟨by linarith, by linarith⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem LevelSet.intersectSoundFloat_outer (p k steps : ℕ) (f : DynExpr 𝕋) (tol : 𝕋)
    (order : ℕ → Array (Array ℕ) → Array ℕ) (S : PolyZonotope (Vec 𝕋 n)) {x : Vec ℝ n}
    (hx : x ∈ S.toSet) (hf : f.eval x (Fin.elim0 : Vec ℝ 0) = 0) : -- --- CONCL ---
    ∃ R, LevelSet.intersectSoundFloat p k steps f tol order S = some R
      ∧ x ∈ R.elim (fun B => B.toSet) fun P => P.toSet := by -- --- PROOF ---
  have hbox := LevelSet.aux_setBox hx
  unfold LevelSet.intersectSoundFloat
  dsimp only
  set box := LevelSet.step_setBox S
  split
  · -- a point: it is dropped only where `f` is certified nonzero
    have hex : ¬ LevelSet.step_pointExcluded p f tol box = true := by
      intro h
      simp only [LevelSet.step_pointExcluded, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨hreg, hne⟩, -⟩ := h
      have hv := LevelSet.aux_value hreg hbox
      rw [hf] at hv
      rcases hne with h | h
      · have := toReal_lt_of_ltStrict h
        rw [toReal_zero] at this
        linarith [hv.1]
      · have := toReal_lt_of_ltStrict h
        rw [toReal_zero] at this
        linarith [hv.2]
    exact ⟨.inl box, by rw [if_neg hex], hbox⟩
  · obtain ⟨B, hB, hxB⟩ := LevelSet.tightenDomainFloat_outer p k steps [f] box hbox
      (fun g hg => by rw [List.mem_singleton.mp hg]; exact hf)
    exact ⟨_, by rw [hB, Option.map_some], LevelSet.aux_expand order hxB hf⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
