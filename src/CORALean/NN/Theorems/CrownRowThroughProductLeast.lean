module

public import CORALean.NN.Definitions.CrownChainTraces
public import CORALean.NN.Definitions.CrownRowLeast
public import CORALean.NN.Operations.CrownRowThroughProduct
public import CORALean.NN.Layers.Theorems.ProductBackwardLe
public import CORALean.NN.Layers.Theorems.ProductPlaneBackwardLe
public import CORALean.NN.Layers.Theorems.ProductPlaneHolds

@[expose] public section

/-!
# A row through a layer of products is a lower bound

The line of the operands (`productBackward_le`) or the mixed planes (`productPlane_holds`,
`productPlaneBackward_le`), and the gap received at `|a b| ≤ max(|l_a|, |u_a|) max(|l_b|, |u_b|)`.

## Inputs
* `l` – the lower bounds of the entries
* `u` – the upper bounds of the entries
* `m` – the slopes of the operands' line
* `bl` – the line's lower offsets
* `bu` – the line's upper offsets
* `w` – the margin of the planes
* `mix` – the share of McCormick's planes per product
* `side` – the share of the first of them
* `ρ` – the row on the outputs
* `x` – the entries

## Hypotheses
* `hw` – the margin is not negative
* `hρ` – the row's gap is not negative
* `hx` – the entries lie in their bounds
* `hline` – each product lies within the line
* `hzero` – the offsets of the second half hold zero

## Conclusion
* the gap is not negative, and the row on the entries lies below the one on the outputs
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {c q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownRow.throughProduct_least (l u : Vec 𝕋 (c + (q + q))) (m bl bu : Vec 𝕋 (q + q)) {w : 𝕋}
    (hw : 0 ≤ toReal w) (mix side : Array 𝕋) (ρ : CrownRow 𝕋 (c + (q + q)))
    (hρ : ∀ j, 0 ≤ toReal (ρ.gap j)) {x : Vec ℝ (c + (q + q))}
    (hx : ∀ j, toReal (l j) ≤ x j ∧ x j ≤ toReal (u j))
    (hline : ∀ i : Fin q, let a := Fin.natAdd c (Fin.castAdd q i)
      let b := Fin.natAdd c (Fin.natAdd q i)
      let r := x a * x b - (toReal (m (Fin.castAdd q i)) * x a + toReal (m (Fin.natAdd q i)) * x b)
      toReal (bl (Fin.castAdd q i)) ≤ r ∧ r ≤ toReal (bu (Fin.castAdd q i)))
    (hzero : ∀ i : Fin q, toReal (bl (Fin.natAdd q i)) ≤ 0 ∧ 0 ≤ toReal
      (bu (Fin.natAdd q i))) : -- --- CONCL ---
    (∀ j, 0 ≤ toReal ((ρ.throughProduct l u m bl bu w mix side).gap j)) ∧
      (ρ.throughProduct l u m bl bu w mix side).least x ≤ ρ.least
        (CrownChain.productAfter x) := by -- --- PROOF ---
  have get : ∀ {N : ℕ} {β : Type} (f : Fin N → β) (k : Fin N), (Vector.ofFn f).get k = f k :=
    fun f k => by rw [Vector.get]; simp
  set l₂ : Vec 𝕋 (q + q) := fun i => l (Fin.natAdd c i) with hl₂
  set u₂ : Vec 𝕋 (q + q) := fun i => u (Fin.natAdd c i) with hu₂
  set Λ : Vec 𝕋 (q + q) := fun i => ρ.row (Fin.natAdd c i) with hΛ
  set x₂ : Vec ℝ (q + q) := fun i => x (Fin.natAdd c i) with hx₂
  have hx₂' : ∀ k, toReal (l₂ k) ≤ x₂ k ∧ x₂ k ≤ toReal (u₂ k) := fun k => hx _
  set S := if mix.isEmpty then productBackward m bl bu l₂ u₂ Λ ρ.const else
    productPlaneBackward (CrownRow.step_planes l₂ u₂ m bl bu w mix side false).get
      (CrownRow.step_planes l₂ u₂ m bl bu w mix side true).get l₂ u₂ Λ ρ.const with hS
  -- the row through the lines
  have key : ∑ k, toReal (S.1 k) * x₂ k + toReal S.2 ≤ toReal ρ.const +
      ∑ i : Fin q, toReal (Λ (Fin.castAdd q i)) * (x₂ (Fin.castAdd q i) * x₂ (Fin.natAdd q i)) := by
    rw [hS]
    split_ifs with he
    · exact productBackward_le m bl bu l₂ u₂ Λ ρ.const hx₂' (fun i => hline i) hzero
    · refine productPlaneBackward_le _ _ l₂ u₂ Λ ρ.const hx₂' (fun i => ?_) fun i => ?_
      -- below
      · have := productPlane_holds hw false (mix.getD i zero) (side.getD i zero)
          (l₂ (Fin.castAdd q i)) (u₂ (Fin.castAdd q i)) (l₂ (Fin.natAdd q i)) (u₂ (Fin.natAdd q i))
          (m (Fin.castAdd q i)) (m (Fin.natAdd q i)) (bl (Fin.castAdd q i))
          (hx₂' _).1 (hx₂' _).2 (hx₂' _).1 (hx₂' _).2 (by
            have := (hline i).1
            simp only [Bool.false_eq_true, if_false, hx₂] at this ⊢
            linarith)
        simp only [CrownRow.step_planes, get, Bool.false_eq_true, if_false] at this ⊢
        exact this
      -- above
      · have := productPlane_holds hw true (mix.getD i zero) (side.getD i zero)
          (l₂ (Fin.castAdd q i)) (u₂ (Fin.castAdd q i)) (l₂ (Fin.natAdd q i)) (u₂ (Fin.natAdd q i))
          (m (Fin.castAdd q i)) (m (Fin.natAdd q i)) (bu (Fin.castAdd q i))
          (hx₂' _).1 (hx₂' _).2 (hx₂' _).1 (hx₂' _).2 (by
            have := (hline i).2
            simp only [if_true, hx₂] at this ⊢
            linarith)
        simp only [CrownRow.step_planes, get, if_true] at this ⊢
        exact this
  -- the gap at the products
  set top : Fin (q + q) → 𝕋 := fun i => maximum (absolute (l₂ i)) (absolute (u₂ i)) with htop
  have ht : ∀ i, |x₂ i| ≤ toReal (top i) := fun i => by
    simp only [htop, toReal_maximum, toReal_absolute]
    exact abs_le_max_abs_abs (hx₂' i).1 (hx₂' i).2
  set G := sumUp fun i : Fin q => mulUp (ρ.gap (Fin.natAdd c (Fin.castAdd q i)))
    (mulUp (top (Fin.castAdd q i)) (top (Fin.natAdd q i))) with hG
  have hgap : ∑ i : Fin q, toReal (ρ.gap (Fin.natAdd c (Fin.castAdd q i))) *
      |x₂ (Fin.castAdd q i) * x₂ (Fin.natAdd q i)| ≤ toReal G := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_le_sumUp _)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (hρ _)) (mul_le_mulUp _ _)
    rw [abs_mul]
    exact (mul_le_mul (ht _) (ht _) (abs_nonneg _) ((abs_nonneg _).trans (ht _))).trans
      (mul_le_mulUp _ _)
  -- the row's parts, the entries carried and the products
  have hs := add_le_addUp ρ.slack G
  have e : ρ.throughProduct l u m bl bu w mix side =
      ⟨fun j => (Vector.ofFn (Fin.addCases (fun i => ρ.row (Fin.castAdd _ i)) S.1)).get j,
        Fin.addCases (fun i => ρ.gap (Fin.castAdd _ i)) fun _ => zero, S.2, addUp ρ.slack G⟩ := rfl
  rw [e]
  refine ⟨Fin.addCases (fun i => by simpa using hρ _) fun i => by simp [toReal_zero], ?_⟩
  unfold CrownRow.least
  have split : ∀ f : Fin (c + (q + q)) → ℝ, ∑ j, f j =
      ∑ i : Fin c, f (Fin.castAdd _ i) + ∑ i : Fin (q + q), f (Fin.natAdd c i) :=
    fun f => Fin.sum_univ_add f
  simp only [get, split, Fin.addCases_left, Fin.addCases_right, toReal_zero, zero_mul,
    Finset.sum_const_zero, CrownChain.productAfter]
  -- the products are zero in the second half
  have h1 : ∑ i : Fin (q + q), toReal (ρ.row (Fin.natAdd c i)) * (Fin.addCases
      (fun i => x (Fin.natAdd c (Fin.castAdd q i)) * x (Fin.natAdd c (Fin.natAdd q i)))
      (fun _ => 0) i : ℝ) = ∑ i : Fin q, toReal (Λ (Fin.castAdd q i)) *
        (x₂ (Fin.castAdd q i) * x₂ (Fin.natAdd q i)) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero, add_zero, hΛ,
      hx₂]
  have h2 : ∑ i : Fin (q + q), toReal (ρ.gap (Fin.natAdd c i)) * |(Fin.addCases
      (fun i => x (Fin.natAdd c (Fin.castAdd q i)) * x (Fin.natAdd c (Fin.natAdd q i)))
      (fun _ => 0) i : ℝ)| = ∑ i : Fin q, toReal (ρ.gap (Fin.natAdd c (Fin.castAdd q i))) *
      |x₂ (Fin.castAdd q i) * x₂ (Fin.natAdd q i)| := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, abs_zero, mul_zero, Finset.sum_const_zero,
      add_zero, hx₂]
  rw [h1, h2]
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
