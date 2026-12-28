module

public import CORALean.ContSet.HPolytope.Float.Theorems.MemToSet
public import CORALean.Global.Float.Instances.Real.Instances
public import CORALean.Specification.STL.Definitions.Tree
public import CORALean.Specification.STL.Operations.TreeConvert2setFloat
public import CORALean.Specification.STL.Operations.TreeToReal

@[expose] public section

/-!
# The polytope of a linear predicate holds its states, at the reals

Every comparison of the conjunction becomes one row, a strict one closed: a state satisfying the
predicate meets all rows.

## Inputs
* `φ` – formula over the reals
* `x` – state

## Hypotheses
* `h` – the predicate holds of the constant trace at `x`

## Conclusion
* the state, cut or padded with zeros to the polytope's dimension, lies in the polytope
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic
open scoped NNReal Matrix

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A linear expression is its coefficient row times the state plus its offset. -/
private theorem STL.Tree.aux_affine {k : ℕ} (x : Fin n → ℝ) (y : Fin k → ℝ)
    (hy : ∀ i : Fin n, ∀ hi : i.val < k, y ⟨i.val, hi⟩ = x i) (e : STL.Expr ℝ n)
    (hl : e.isLinear = true) (hk : STL.Tree.convert2setFloat.top e ≤ k) : -- --- CONCL ---
    (STL.Expr.toReal (𝕋 := ℝ) e).eval x
      = (∑ j : Fin k, (STL.Tree.convert2setFloat.affine (𝕋 := ℝ)
            (fun s a b => (fun j => a.1 j + s * b.1 j, a.2 + s * b.2)) e).1 j.val * y j)
        + (STL.Tree.convert2setFloat.affine (𝕋 := ℝ)
            (fun s a b => (fun j => a.1 j + s * b.1 j, a.2 + s * b.2)) e).2 := by -- --- PROOF ---
  set sumOf : ℝ → (ℕ → ℝ) × ℝ → (ℕ → ℝ) × ℝ → (ℕ → ℝ) × ℝ :=
    fun s a b => (fun j => a.1 j + s * b.1 j, a.2 + s * b.2) with hs
  -- a sum of two rows, the second times `s`
  have comb : ∀ (s : ℝ) (a b : (ℕ → ℝ) × ℝ),
      (∑ j : Fin k, (sumOf s a b).1 j.val * y j) + (sumOf s a b).2
        = ((∑ j : Fin k, a.1 j.val * y j) + a.2)
          + s * ((∑ j : Fin k, b.1 j.val * y j) + b.2) := fun s a b => by
    simp only [hs, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  -- a number times a row
  have scale : ∀ (c : ℝ) (a : (ℕ → ℝ) × ℝ),
      (∑ j : Fin k, c * a.1 j.val * y j) + c * a.2
        = c * ((∑ j : Fin k, a.1 j.val * y j) + a.2) := fun c a => by
    simp only [mul_assoc, ← Finset.mul_sum, mul_add]
  -- a variable reads its coordinate, a number is the offset
  induction e with
  | var i =>
    have hi : i.val < k := by simpa [STL.Tree.convert2setFloat.top, Nat.succ_le_iff] using hk
    change x i = (∑ j : Fin k, (if j.val = i.val then (1 : ℝ) else 0) * y j) + 0
    rw [add_zero, Finset.sum_eq_single (⟨i.val, hi⟩ : Fin k)]
    · rw [if_pos rfl, one_mul, hy i hi]
    · intro j _ hj
      rw [if_neg fun h => hj (Fin.ext h), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  | num c =>
    change c = (∑ j : Fin k, (0 : ℝ) * y j) + c
    simp
  | add a b iha ihb =>
    simp only [STL.Expr.isLinear, Bool.and_eq_true] at hl
    simp only [STL.Tree.convert2setFloat.top, max_le_iff] at hk
    change (STL.Expr.toReal (𝕋 := ℝ) a).eval x + (STL.Expr.toReal (𝕋 := ℝ) b).eval x = _
    rw [iha hl.1 hk.1, ihb hl.2 hk.2, ← one_mul ((∑ j : Fin k, (STL.Tree.convert2setFloat.affine
      (𝕋 := ℝ) sumOf b).1 j.val * y j) + _), ← comb]
    rfl
  -- a difference adds the second row times `-1`
  | sub a b iha ihb =>
    simp only [STL.Expr.isLinear, Bool.and_eq_true] at hl
    simp only [STL.Tree.convert2setFloat.top, max_le_iff] at hk
    change (STL.Expr.toReal (𝕋 := ℝ) a).eval x - (STL.Expr.toReal (𝕋 := ℝ) b).eval x = _
    rw [iha hl.1 hk.1, ihb hl.2 hk.2, sub_eq_add_neg, ← neg_one_mul ((∑ j : Fin k,
      (STL.Tree.convert2setFloat.affine (𝕋 := ℝ) sumOf b).1 j.val * y j) + _), ← comb]
    rfl
  -- a product has a number on one side
  | mul a b iha ihb =>
    simp only [STL.Tree.convert2setFloat.top, max_le_iff] at hk
    change (STL.Expr.toReal (𝕋 := ℝ) a).eval x * (STL.Expr.toReal (𝕋 := ℝ) b).eval x = _
    cases a with
    | num c =>
      simp only [STL.Expr.isLinear] at hl
      rw [ihb hl hk.2]
      exact (scale c _).symm
    | _ =>
      cases b with
      | num c =>
        rw [iha (by revert hl; simp [STL.Expr.isLinear]) hk.1, mul_comm]
        exact (scale c _).symm
      | _ => simp [STL.Expr.isLinear] at hl
  | pow a e _ => simp [STL.Expr.isLinear] at hl


-- =======================================  MAIN THEOREM  ======================================= --

theorem STL.Tree.mem_convert2setFloat (φ : STL.Tree ℝ ℝ n) (x : Fin n → ℝ)
    (h : (STL.Tree.toReal (𝕋 := ℝ) φ).Satisfies fun _ => x) : -- --- CONCL ---
    ∀ r ∈ φ.convert2setFloat,
      (fun j : Fin r.1 => if hj : j.val < n then x ⟨j.val, hj⟩ else 0)
        ∈ r.2.toSet := by -- --- PROOF ---
  intro r hr
  unfold STL.Tree.convert2setFloat at hr
  split_ifs at hr with hlin
  · exact absurd hr (by simp)
  obtain rfl := Option.mem_some_iff.mp hr
  -- the comparisons of the conjunction are linear and hold at `x`
  have hall : ∀ ψ : STL.Tree ℝ ℝ n, ψ.isLinearPredicate = true →
      (STL.Tree.toReal (𝕋 := ℝ) ψ).Satisfies (fun _ => x) →
      ∀ c ∈ STL.Tree.convert2setFloat.cube ψ, c.2.1.isLinear = true ∧ c.2.2.isLinear = true ∧
        c.1.Relates ((STL.Expr.toReal (𝕋 := ℝ) c.2.1).eval x)
          ((STL.Expr.toReal (𝕋 := ℝ) c.2.2).eval x) := by
    intro ψ
    induction ψ with
    | cmp op e₁ e₂ =>
      intro hl hs c hc
      obtain rfl := List.mem_singleton.mp hc
      simp only [STL.Tree.isLinearPredicate, Bool.and_eq_true] at hl
      exact ⟨hl.1, hl.2, hs⟩
    | and a b iha ihb =>
      intro hl hs c hc
      simp only [STL.Tree.isLinearPredicate, Bool.and_eq_true] at hl
      rcases List.mem_append.mp hc with hc | hc
      · exact iha hl.1 hs.1 c hc
      · exact ihb hl.2 hs.2 c hc
    | _ => intro hl; simp [STL.Tree.isLinearPredicate] at hl
  -- the dimension is past every variable
  have hφ := hall φ (by simpa using hlin) h
  set comps := STL.Tree.convert2setFloat.cube φ with hcomps
  set k := max 1 (comps.foldl (fun t (_, e₁, e₂) => max t
    (max (STL.Tree.convert2setFloat.top e₁) (STL.Tree.convert2setFloat.top e₂))) 0) with hkdef
  -- every variable of a comparison is a coordinate of the polytope
  have htop : ∀ c ∈ comps, STL.Tree.convert2setFloat.top c.2.1 ≤ k
      ∧ STL.Tree.convert2setFloat.top c.2.2 ≤ k := by
    intro c hc
    -- the running maximum is above its start and above every comparison folded in
    set step : ℕ → STL.Cmp × STL.Expr ℝ n × STL.Expr ℝ n → ℕ := fun t d =>
      max t (max (STL.Tree.convert2setFloat.top d.2.1) (STL.Tree.convert2setFloat.top d.2.2))
      with hstep
    have key : ∀ (l : List (STL.Cmp × STL.Expr ℝ n × STL.Expr ℝ n)) (t : ℕ),
        t ≤ l.foldl step t ∧ ∀ c ∈ l, max (STL.Tree.convert2setFloat.top c.2.1)
          (STL.Tree.convert2setFloat.top c.2.2) ≤ l.foldl step t := by
      intro l
      induction l with
      | nil => exact fun t => ⟨le_rfl, fun c hc => absurd hc List.not_mem_nil⟩
      | cons d l ih =>
        intro t
        refine ⟨le_trans (le_max_left _ _) (ih _).1, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_trans (le_max_right _ _) (ih _).1
        · exact (ih _).2 c hc
    exact max_le_iff.mp (le_trans ((key comps 0).2 c hc) (le_max_right _ _))
  set y : Fin k → ℝ := fun j => if hj : j.val < n then x ⟨j.val, hj⟩ else 0 with hy
  have hyx : ∀ i : Fin n, ∀ hi : i.val < k, y ⟨i.val, hi⟩ = x i := fun i _ => by simp [hy, i.isLt]
  -- the rows hold, and the set has no error and no equality
  refine (HPolytope.mem_toSet_iff ?_).mpr ⟨fun i => ?_, fun i => i.elim0⟩
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun i => i.elim0⟩
  -- row `i` is that of the `i`-th comparison
  have hi : i.val < comps.length := by simpa using i.isLt
  obtain ⟨hl1, hl2, hrel⟩ := hφ _ (List.getElem_mem hi)
  obtain ⟨hk1, hk2⟩ := htop _ (List.getElem_mem hi)
  dsimp only [Matrix.mulVec, dotProduct, toRealMat, toRealVec]
  simp only [List.get_eq_getElem, List.getElem_map]
  rcases hc : comps[i.val]'hi with ⟨op, e₁, e₂⟩
  simp only [hc] at hl1 hl2 hrel hk1 hk2
  have h1 := STL.Tree.aux_affine x y hyx e₁ hl1 hk1
  have h2 := STL.Tree.aux_affine x y hyx e₂ hl2 hk2
  -- both sides of the comparison as rows
  rw [h1, h2] at hrel
  -- the row is `± (e₁ - e₂) ≤ 0`, the sign turning `≥` around
  have key : ∀ (s : ℝ) (c₁ c₂ d : Fin k → ℝ), ∑ j, s * (c₁ j - c₂ j) * d j
      = s * (∑ j, c₁ j * d j) - s * ∑ j, c₂ j * d j := fun s c₁ c₂ d => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  cases op <;> refine (key _ _ _ _).trans_le ?_
  -- at the reals the roundings are the exact operations
  all_goals
    simp only [STL.Cmp.Relates] at hrel
    simp only [show ∀ a : ℝ, SoundFloatArithmetic.toReal a = a from fun _ => rfl,
      show (one : ℝ) = 1 from rfl, show (neg (1 : ℝ)) = -1 from rfl,
      show ∀ a b : ℝ, mulUp a b = a * b from fun _ _ => rfl,
      show ∀ a b : ℝ, subUp a b = a - b from fun _ _ => rfl,
      show ∀ a b : ℝ, addUp a b = a + b from fun _ _ => rfl] at h1 h2 hrel ⊢
    linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
