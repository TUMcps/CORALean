module

public import CORALean.NN.Operations.ReluChainSlopeGradient
public import CORALean.NN.Definitions.ReluChainIsSmoothAlong
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# The slopes' gradient is the derivative of the enclosure

The output zonotope of `ReluChain.enclose` enters a function by its derivatives `gc` in the center
and `gG j` in the generators, so by the pairing `⟨gc, c⟩ + ∑ⱼ ⟨gG j, Gⱼ⟩`. Its derivative in the
slope of neuron `i` of the ReLU layer `k` is that entry of `ReluChain.slopeGradient`. The reverse
pass is the adjoint of the derivative along any curve of slopes and input sets, layer by layer.

## Inputs
* `n` – the inputs
* `m` – the outputs
* `q` – the generators of the input set
* `r` – the network
* `α` – the slopes
* `c` – the center of the input set
* `G` – its generators
* `gc` – the derivatives in the output's center
* `gG` – the derivatives in its generators
* `k` – a ReLU layer
* `i` – a neuron of it

## Hypotheses
* `hs` – no line has a kink there as this slope moves; the layers before it do not move

## Conclusion
* the pairing's derivative in the slope is the gradient's entry
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix Topology Filter


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `|g|` along a curve that is not at zero, or stays there. -/
private theorem ReluLine.aux_abs {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t)
    (h : g t ≠ 0 ∨ ∀ᶠ s in 𝓝 t, g s = 0) : -- --- CONCL ---
    HasDerivAt (fun s => |g s|) (SignType.sign (g t) * g') t := by -- --- PROOF ---
  rcases h with h | h
  · exact (hasDerivAt_abs h).comp t hg
  · -- a function that stays zero has the derivative zero
    have h0 : g' = 0 := hg.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h)
    rw [h0, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (h.mono fun s hs => by simp [hs])

/-- One neuron: its slope and its `h` have derivatives, and the reverse pass is their adjoint. -/
private theorem ReluLine.aux_neuron {p : Bool} {a c : ℝ → ℝ} {q : ℕ} {g : ℝ → Fin q → ℝ}
    {a' c' : ℝ} {g' : Fin q → ℝ} {t : ℝ} (ha : HasDerivAt a a' t) (hc : HasDerivAt c c' t)
    (hg : ∀ j, HasDerivAt (fun s => g s j) (g' j) t)
    (hs : ReluLine.IsSmoothAlong p a c g t) : -- --- CONCL ---
    ∃ m' h' : ℝ,
      HasDerivAt (fun s => (ReluLine.atSlope p (a s) (c s) (g s)).slope) m' t ∧
      HasDerivAt (fun s => (ReluLine.atSlope p (a s) (c s) (g s)).gap) h' t ∧
      ∀ (d : ℝ) (D : Fin q → ℝ) (r : ℝ),
        let m := (ReluLine.atSlope p (a t) (c t) (g t)).slope
        let N := ReluLine.backprop p (a t) (c t) (g t) d D r
        d * (m' * c t + m * c' + h' / 2) + ∑ j, D j * (m' * g t j + m * g' j) + r * (h' / 2) =
          N.1 * c' + ∑ j, N.2.1 j * g' j + N.2.2 * a' := by -- --- PROOF ---
  -- a neuron whose slope and `h` stand still, and that does not cross or does not move
  have still : ∀ (hm : ∀ᶠ s in 𝓝 t, (ReluLine.atSlope p (a s) (c s) (g s)).slope =
        (ReluLine.atSlope p (a t) (c t) (g t)).slope)
      (hh : ∀ᶠ s in 𝓝 t, (ReluLine.atSlope p (a s) (c s) (g s)).gap =
        (ReluLine.atSlope p (a t) (c t) (g t)).gap),
      (¬(ReluLine.atSlope p (a t) (c t) (g t)).cross ∨ (a' = 0 ∧ c' = 0 ∧ g' = 0)) →
      ∃ m' h' : ℝ,
        HasDerivAt (fun s => (ReluLine.atSlope p (a s) (c s) (g s)).slope) m' t ∧
        HasDerivAt (fun s => (ReluLine.atSlope p (a s) (c s) (g s)).gap) h' t ∧
        ∀ (d : ℝ) (D : Fin q → ℝ) (r : ℝ),
          let m := (ReluLine.atSlope p (a t) (c t) (g t)).slope
          let N := ReluLine.backprop p (a t) (c t) (g t) d D r
          d * (m' * c t + m * c' + h' / 2) + ∑ j, D j * (m' * g t j + m * g' j) + r * (h' / 2) =
            N.1 * c' + ∑ j, N.2.1 j * g' j + N.2.2 * a' :=
    fun hm hh h => ⟨0, 0, (hasDerivAt_const t _).congr_of_eventuallyEq hm,
      (hasDerivAt_const t _).congr_of_eventuallyEq hh, fun d D r => by
          -- both sides without the derivatives of the line
          rcases h with h | ⟨h₁, h₂, h₃⟩
          · simp only [ReluLine.backprop, h, if_false, false_and, mul_zero, add_zero,
              sub_zero, zero_mul, zero_add, zero_div]
            congr 1
            · ring
            · exact Finset.sum_congr rfl fun j _ => by ring
          · simp [h₁, h₂, h₃]⟩
  rcases hs with hp | ⟨hl, hu, hx⟩ | hfix
  · -- carried on: the identity
    subst hp
    exact still (.of_forall fun s => by simp [ReluLine.atSlope])
      (.of_forall fun s => by simp [ReluLine.atSlope]) (.inl (by simp [ReluLine.atSlope]))
  · -- the bounds are continuous
    have hcs : ContinuousAt (fun s => ∑ j, |g s j|) t :=
      tendsto_finsetSum _ fun j _ => (hg j).continuousAt.abs
    have hlc : ContinuousAt (fun s => c s - ∑ j, |g s j|) t := hc.continuousAt.sub hcs
    have huc : ContinuousAt (fun s => c s + ∑ j, |g s j|) t := hc.continuousAt.add hcs
    change c t - ∑ j, |g t j| ≠ 0 at hl
    change c t + ∑ j, |g t j| ≠ 0 at hu
    cases p with
    | true =>
      exact still (.of_forall fun s => by simp [ReluLine.atSlope])
        (.of_forall fun s => by simp [ReluLine.atSlope]) (.inl (by simp [ReluLine.atSlope]))
    | false =>
      rcases lt_or_gt_of_ne hl with hl | hl
      · rcases lt_or_gt_of_ne hu with hu | hu
        · -- below zero, also near `t`
          have hev : ∀ᶠ s in 𝓝 t, c s - ∑ j, |g s j| < 0 ∧ c s + ∑ j, |g s j| < 0 :=
            (hlc.eventually_lt continuousAt_const hl).and
              (huc.eventually_lt continuousAt_const hu)
          exact still
            (hev.mono fun s h => by simp [ReluLine.atSlope, h.1, h.2.not_gt, hl, hu.not_gt])
            (hev.mono fun s h => by simp [ReluLine.atSlope, h.2.not_gt, hu.not_gt])
            (.inl (by simp [ReluLine.atSlope, hu.not_gt]))
        · -- crossing, also near `t`
          have hcross : (ReluLine.atSlope false (a t) (c t) (g t)).cross := ⟨rfl, hl, hu⟩
          have hev : ∀ᶠ s in 𝓝 t, c s - ∑ j, |g s j| < 0 ∧ 0 < c s + ∑ j, |g s j| :=
            (hlc.eventually_lt continuousAt_const hl).and
              (continuousAt_const.eventually_lt huc hu)
          obtain ⟨htie, hg0⟩ := hx hcross
          change c t + ∑ j, |g t j| - a t * (c t + ∑ j, |g t j|) ≠
            -(a t * (c t - ∑ j, |g t j|)) at htie
          -- the derivatives of the bounds
          set S := ∑ j, SignType.sign (g t j) * g' j with hS
          have hsum : HasDerivAt (fun s => ∑ j, |g s j|) S t :=
            HasDerivAt.fun_sum fun j _ => ReluLine.aux_abs (hg j) (hg0 j)
          have hld : HasDerivAt (fun s => c s - ∑ j, |g s j|) (c' - S) t := hc.sub hsum
          have hud : HasDerivAt (fun s => c s + ∑ j, |g s j|) (c' + S) t := hc.add hsum
          have hL := (ha.mul hld).neg
          have hR := hud.sub (ha.mul hud)
          have hslope : HasDerivAt
              (fun s => (ReluLine.atSlope false (a s) (c s) (g s)).slope) a' t :=
            ha.congr_of_eventuallyEq (hev.mono fun s h => by simp [ReluLine.atSlope, h.1, h.2])
          -- the sums of the two sides, split
          have e₁ : ∀ D : Fin q → ℝ, ∑ j, D j * (a' * g t j + a t * g' j) =
              a' * ∑ j, D j * g t j + a t * ∑ j, D j * g' j := fun D => by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          have e₂ : ∀ (D : Fin q → ℝ) (K : ℝ),
              ∑ j, (a t * D j + SignType.sign (g t j) * K) * g' j =
                a t * ∑ j, D j * g' j + K * S := fun D K => by
            rw [hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rcases lt_or_gt_of_ne htie with hlt | hgt
          · -- `-a l` is the larger end
            refine ⟨a', _, hslope, hL.congr_of_eventuallyEq ?_, fun d D r => ?_⟩
            · filter_upwards [hev, hR.continuousAt.eventually_lt hL.continuousAt hlt]
                with s h h'
              simp only [ReluLine.atSlope, h.1, h.2, and_self, if_true]
              exact max_eq_left h'.le
            · simp only [ReluLine.backprop, ReluLine.atSlope, hl, hu, hlt.le, and_self,
                if_true, not_true_eq_false, and_false, if_false, e₁, e₂]
              ring
          · -- `u - a u` is the larger end
            refine ⟨a', _, hslope, hR.congr_of_eventuallyEq ?_, fun d D r => ?_⟩
            · filter_upwards [hev, hL.continuousAt.eventually_lt hR.continuousAt hgt]
                with s h h'
              simp only [ReluLine.atSlope, h.1, h.2, and_self, if_true]
              exact max_eq_right h'.le
            · simp only [ReluLine.backprop, ReluLine.atSlope, hl, hu, hgt.not_ge, and_self,
                if_true, not_false_eq_true, and_false, if_false, e₁, e₂]
              ring
      · -- above zero, also near `t`
        have hev : ∀ᶠ s in 𝓝 t, 0 < c s - ∑ j, |g s j| :=
          continuousAt_const.eventually_lt hlc hl
        exact still (hev.mono fun s h => by simp [ReluLine.atSlope, h.not_gt, hl.not_gt])
          (hev.mono fun s h => by simp [ReluLine.atSlope, h.not_gt, hl.not_gt])
          (.inl (by simp [ReluLine.atSlope, hl.not_gt]))
  · -- nothing moves
    refine still (hfix.mono fun s h => by rw [h.1, h.2.1, h.2.2])
      (hfix.mono fun s h => by rw [h.1, h.2.1, h.2.2]) (.inr ⟨?_, ?_, funext fun j => ?_⟩)
    · exact ha.unique ((hasDerivAt_const t _).congr_of_eventuallyEq (hfix.mono fun s h => h.1))
    · exact hc.unique ((hasDerivAt_const t _).congr_of_eventuallyEq (hfix.mono fun s h => h.2.1))
    · exact (hg j).unique ((hasDerivAt_const t _).congr_of_eventuallyEq
        (hfix.mono fun s h => congrFun h.2.2 j))

/-- The gradient `γ` in the slopes, paired with a change `α'` of them. -/
private noncomputable def ReluChain.aux_paired : ∀ {n k : ℕ}, ReluChain ℝ n k → (ℕ → ℕ → ℝ) →
    (ℕ → ℕ → ℝ) → ℝ
  | _, _, .nil, _, _ => 0
  | _, _, .linear _ _ rest, γ, α' => rest.aux_paired γ α'
  | n, _, .relu _ rest, γ, α' =>
    ∑ i : Fin n, γ 0 i * α' 0 i + rest.aux_paired (fun k => γ (k + 1)) fun k => α' (k + 1)

/-- The transpose moves across the pairing. -/
private theorem aux_transpose {m n : ℕ} (W : Mat ℝ m n) (x : Vec ℝ m) (y : Vec ℝ n) :
    x ⬝ᵥ (W *ᵥ y) = (Wᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- Along any curve of slopes and input sets, the pairing's derivative is the reverse pass paired
with the curve's. -/
private theorem ReluChain.aux_adjoint : -- --- CONCL ---
    ∀ {n m : ℕ} (r : ReluChain ℝ n m) {q : ℕ} {α : ℝ → ℕ → ℕ → ℝ} {α' : ℕ → ℕ → ℝ}
      {c : ℝ → Vec ℝ n} {c' : Vec ℝ n} {G : ℝ → Fin q → Vec ℝ n} {G' : Fin q → Vec ℝ n} {t : ℝ}
      (gc : Vec ℝ m) (gG : ℕ → Vec ℝ m),
      (∀ k i, HasDerivAt (fun s => α s k i) (α' k i) t) →
      (∀ i, HasDerivAt (fun s => c s i) (c' i) t) →
      (∀ j i, HasDerivAt (fun s => G s j i) (G' j i) t) → r.IsSmoothAlong α c G t →
      let g := r.slopeGradient (α t) (c t) (G t) gc gG
      HasDerivAt (fun s => gc ⬝ᵥ (r.enclose (α s) (c s) (G s)).1 +
          ∑ j : Fin (r.gens q), gG j ⬝ᵥ (r.enclose (α s) (c s) (G s)).2 j)
        (g.1 ⬝ᵥ c' + ∑ j, g.2.1 j ⬝ᵥ G' j + r.aux_paired g.2.2 α') t := by -- --- PROOF ---
  -- a linear map along a curve, and a pairing
  have hmv : ∀ {m n : ℕ} (W : Mat ℝ m n) {v : ℝ → Vec ℝ n} {v' : Vec ℝ n} {t : ℝ},
      (∀ i, HasDerivAt (fun s => v s i) (v' i) t) →
      ∀ i, HasDerivAt (fun s => (W *ᵥ v s) i) ((W *ᵥ v') i) t := fun W v v' t hv i => by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ => (hv j).const_mul (W i j)
  have hdot : ∀ {n : ℕ} (x : Vec ℝ n) {v : ℝ → Vec ℝ n} {v' : Vec ℝ n} {t : ℝ},
      (∀ i, HasDerivAt (fun s => v s i) (v' i) t) →
      HasDerivAt (fun s => x ⬝ᵥ v s) (x ⬝ᵥ v') t := fun x v v' t hv =>
    HasDerivAt.fun_sum fun j _ => (hv j).const_mul (x j)
  intro n m r
  -- layer by layer, from the last one back
  induction r with
  | nil =>
    intro q α α' c c' G G' t gc gG _ hc hG _
    simp only [ReluChain.aux_paired, add_zero]
    exact (hdot gc hc).add (HasDerivAt.fun_sum fun j _ => hdot (gG j) (hG j))
  | linear W b rest ih =>
    intro q α α' c c' G G' t gc gG hα hc hG hs
    have h := ih (c := fun s => W *ᵥ c s + b) (c' := W *ᵥ c') (G' := fun j => W *ᵥ G' j) gc gG hα
      (fun i => (hmv W hc i).add_const (b i)) (fun j => hmv W (hG j)) hs
    exact h.congr_deriv (congrArg (· + _) (congrArg₂ (· + ·) (aux_transpose W _ _)
      (Finset.sum_congr rfl fun j _ => aux_transpose W _ _)))
  | @relu n m pass rest ih =>
    intro q α α' c c' G G' t gc gG hα hc hG hs
    -- the derivatives of every neuron's slope and `h`
    choose m' h' hm hh hadj using fun i : Fin n =>
      ReluLine.aux_neuron (hα 0 i) (hc i) (fun j => hG j i) (hs.1 i)
    set L := fun i => ReluLine.atSlope (pass i) (α t 0 i) (c t i) fun j => G t j i with hL
    -- those of the set after the layer
    have h := ih (c := fun s => (ReluChain.throughRelu pass (α s 0) (c s) (G s)).1)
      (G := fun s => (ReluChain.throughRelu pass (α s 0) (c s) (G s)).2)
      (c' := fun i => m' i * c t i + (L i).slope * c' i + h' i / 2)
      (G' := Fin.append (fun j i => m' i * G t j i + (L i).slope * G' j i)
        fun e i => if (ReluChain.errors pass).get e = i then h' i / 2 else 0)
      gc gG (fun k => hα (k + 1))
      (fun i => ((hm i).mul (hc i)).add ((hh i).div_const 2)) (fun j i => by
        refine Fin.addCases (fun j => ?_) (fun e => ?_) j
        · simp only [ReluChain.throughRelu, Fin.append_left]
          exact (hm i).mul (hG j i)
        · simp only [ReluChain.throughRelu, Fin.append_right]
          by_cases he : (ReluChain.errors pass).get e = i
          · simp only [he, if_true]
            exact (hh i).div_const 2
          · simp only [he, if_false]
            exact hasDerivAt_const t 0) hs.2
    refine h.congr_deriv ?_
    -- the pairing neuron by neuron
    set s := rest.slopeGradient (fun k => α t (k + 1))
      (ReluChain.throughRelu pass (α t 0) (c t) (G t)).1
      (ReluChain.throughRelu pass (α t 0) (c t) (G t)).2 gc gG with hsdef
    set reach : Fin n → ℝ := fun i =>
      ∑ e, if (ReluChain.errors pass).get e = i then s.2.1 (Fin.natAdd q e) i else 0 with hreach
    have hN : ∀ i, _ := fun i => hadj i (s.1 i) (fun j => s.2.1 (Fin.castAdd _ j) i) (reach i)
    have herr : ∑ e, ∑ i, s.2.1 (Fin.natAdd q e) i *
        (if (ReluChain.errors pass).get e = i then h' i / 2 else 0) =
        ∑ i, reach i * (h' i / 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hreach, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    -- the neurons' adjoints, summed, are the claim
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) fun i _ => hN i
    simp only [Finset.sum_add_distrib] at hsum
    rw [Finset.sum_comm (γ := Fin n) (α := Fin q),
      Finset.sum_comm (γ := Fin n) (α := Fin q)] at hsum
    simp only [ReluChain.slopeGradient, ReluChain.aux_paired, dotProduct, Fin.is_lt, dite_true]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [herr]
    linarith [hsum]

/-- Paired with a single slope's change, the gradient gives its entry there. -/
private theorem ReluChain.aux_paired_single : -- --- CONCL ---
    ∀ {n m : ℕ} (r : ReluChain ℝ n m) {q : ℕ} (α : ℕ → ℕ → ℝ) (c : Vec ℝ n)
      (G : Fin q → Vec ℝ n) (gc : Vec ℝ m) (gG : ℕ → Vec ℝ m) (k i : ℕ),
      r.aux_paired (r.slopeGradient α c G gc gG).2.2
          (fun k' i' => if k' = k ∧ i' = i then 1 else 0) =
        (r.slopeGradient α c G gc gG).2.2 k i := by -- --- PROOF ---
  intro n m r
  induction r with
  | nil => intros; rfl
  | linear W b rest ih => intros; exact ih _ _ _ _ _ _ _
  | @relu n m pass rest ih =>
    intro q α c G gc gG k i
    -- a layer without a change adds nothing
    have h0 : ∀ {n m : ℕ} (r : ReluChain ℝ n m) (γ : ℕ → ℕ → ℝ),
        r.aux_paired γ (fun _ _ => 0) = 0 := fun r => by
      induction r with
      | nil => intro; rfl
      | linear _ _ _ ih => intro γ; exact ih γ
      | relu _ _ ih => intro γ; simp [ReluChain.aux_paired, ih]
    cases k with
    | zero =>
      simp only [ReluChain.aux_paired, Nat.succ_ne_zero, false_and, if_false, h0, add_zero,
        true_and, mul_ite, mul_one, mul_zero]
      by_cases hi : i < n
      · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => if_neg fun h => hj (Fin.ext h)) (by simp)]
        exact if_pos rfl
      · rw [Finset.sum_eq_zero fun j _ => if_neg (by rintro rfl; exact hi j.isLt)]
        simp [ReluChain.slopeGradient, hi]
    | succ k =>
      simp only [ReluChain.aux_paired, (Nat.succ_ne_zero k).symm, false_and, if_false, mul_zero,
        Finset.sum_const_zero, zero_add, Nat.succ_inj]
      exact ih _ _ _ _ _ k i


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluChain.slopeGradient_hasDerivAt {n m q : ℕ} (r : ReluChain ℝ n m) (α : ℕ → ℕ → ℝ)
    (c : Vec ℝ n) (G : Fin q → Vec ℝ n) (gc : Vec ℝ m) (gG : ℕ → Vec ℝ m) (k i : ℕ)
    (hs : r.IsSmoothAlong (fun a => Function.update α k (Function.update (α k) i a))
      (fun _ => c) (fun _ => G) (α k i)) : -- --- CONCL ---
    let Z a := r.enclose (Function.update α k (Function.update (α k) i a)) c G
    HasDerivAt (fun a => gc ⬝ᵥ (Z a).1 + ∑ j : Fin (r.gens q), gG j ⬝ᵥ (Z a).2 j)
      ((r.slopeGradient α c G gc gG).2.2 k i) (α k i) := by -- --- PROOF ---
  intro Z
  -- the slopes move in one entry, the input set stands still
  have h := ReluChain.aux_adjoint r
    (α := fun a => Function.update α k (Function.update (α k) i a)) (c := fun _ => c)
    (G := fun _ => G) (α' := fun k' i' => if k' = k ∧ i' = i then 1 else 0)
    (c' := 0) (G' := 0) gc gG (fun k' i' => ?_) (fun _ => hasDerivAt_const _ _)
    (fun _ _ => hasDerivAt_const _ _) hs
  · simp only [Function.update_eq_self, dotProduct_zero, Pi.zero_apply, Finset.sum_const_zero,
      zero_add] at h
    rw [ReluChain.aux_paired_single] at h
    exact h
  · by_cases hk : k' = k
    · subst hk
      by_cases hi : i' = i
      · subst hi
        simpa using hasDerivAt_id' (α k' i')
      · simpa [hi] using hasDerivAt_const _ _
    · simpa [hk] using hasDerivAt_const _ _

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
