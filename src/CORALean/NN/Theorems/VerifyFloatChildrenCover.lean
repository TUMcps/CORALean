module

public import CORALean.NN.Operations.VerifyFloat
public import CORALean.NN.Definitions.SetBasedNetEnclosesSharing
public import CORALean.ContSet.ConZonotope.Float.Theorems.FourierMotzkinIterOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# The children of an open set hold its points the network sends into a polytope

[1, Prop. 2] with [1, Prop. 3], as `SetBasedNet.verify` runs them at a sound dtype on an open set
`(x, r)` of case `c` with output `Y` (`step_children`), loses no input `z` whose output lies in a
polytope `p` the check (8) left open. The rows of `p` hold at `f z`'s output weights, raised by the
error box and the rounding of `A_k G_y`; one combination of pieces (`step_digits`) holds `z`'s
weights; each pass keeps `z` (`fourierMotzkinIter_outer`, the rescaling's rounding in the error
radii, the rows rescaled outward). The child's box, rounded outward, holds `z`.

## Inputs
* `o` – the options
* `enclose` – the network's output zonotope of an input zonotope
* `f` – the real network
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `x` – the center of the set
* `r` – its radii
* `c` – its case
* `Y` – the set's output zonotope
* `excl` – the polytopes the check excluded
* `z` – an input of the set
* `β` – its weights in the set
* `γ` – its output's weights in `Y`
* `p` – a polytope of case `c`

## Hypotheses
* `hE` – `enclose` encloses `f`, sharing the input's weights
* `hβ` – `β` lies in `[-1, 1]`
* `hz` – `z` is the set's point `x + r β`
* `hnY` – `Y` has the input factors first
* `hγ` – `γ` lies in `[-1, 1]`
* `hγβ` – `γ` extends `β`
* `hY` – `f z` is `Y`'s point at `γ`
* `hp` – the check left `p` open
* `hbad` – `f z` lies in `p`, up to the margin

## Conclusion
* a child `(xc, rc, c)` of the set holds `z`

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A sound dtype does not round to nearest: `1 + 2⁻⁶⁴` rounds up above `1`. -/
private theorem SetBasedNet.aux_nearest : -- --- CONCL ---
    SetBasedNet.step_nearest (𝕋 := 𝕋) = false := by -- --- PROOF ---
  unfold SetBasedNet.step_nearest
  cases h : le (addUp (one : 𝕋) strictMargin) one
  · rfl
  · have h1 := toReal_le_of_le h
    have h2 := add_le_addUp (one : 𝕋) strictMargin
    have h3 := toReal_strictMargin_pos (𝕋 := 𝕋)
    rw [toReal_one] at h1 h2
    linarith

/-- An entry of a vector built entry by entry. -/
private theorem SetBasedNet.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

/-- The center and radii of a box hold it. -/
private theorem SetBasedNet.aux_box (l u : Vector 𝕋 n) (j : Fin n) : -- --- CONCL ---
    toReal ((SetBasedNet.step_box l u).1.get j) - toReal ((SetBasedNet.step_box l u).2.get j) ≤
        toReal (l.get j) ∧
      toReal (u.get j) ≤
        toReal ((SetBasedNet.step_box l u).1.get j) +
          toReal ((SetBasedNet.step_box l u).2.get j) := by -- --- PROOF ---
  simp only [SetBasedNet.step_box, SetBasedNet.aux_nearest, Bool.false_eq_true, if_false,
    SetBasedNet.aux_get_ofFn, toReal_half]
  have h1 := add_le_addUp (u.get j) (l.get j)
  have h2 := addDown_le_add (u.get j) (l.get j)
  have h3 := sub_le_subUp (u.get j) (l.get j)
  have h4 := sub_le_subUp (addUp (u.get j) (l.get j)) (addDown (u.get j) (l.get j))
  have h5 := add_le_addUp (subUp (u.get j) (l.get j))
    (subUp (addUp (u.get j) (l.get j)) (addDown (u.get j) (l.get j)))
  constructor <;> linarith

/-- A point within `r` of `c` is `c + r s` for an `s` in `[-1, 1]`. -/
private theorem SetBasedNet.aux_scale {t c r : ℝ} (h : |t - c| ≤ r) : -- --- CONCL ---
    ∃ s : ℝ, |s| ≤ 1 ∧ t = c + r * s := by -- --- PROOF ---
  rcases eq_or_lt_of_le ((abs_nonneg _).trans h) with hr | hr
  · refine ⟨0, by simp, ?_⟩
    rw [← hr] at h
    have := abs_nonpos_iff.mp h
    linarith
  · refine ⟨(t - c) / r, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hr, div_le_one hr]
      exact h
    · field_simp
      ring

/-- The error box bounds `|a e|` by `Σ_j |a_j| ρ_j`. -/
private theorem SetBasedNet.aux_errorBound (I : Interval (Vec 𝕋 k)) (a : Vec 𝕋 k) {e : Vec ℝ k}
    (he : e ∈ I.toSet) : -- --- CONCL ---
    |∑ j, toReal (a j) * e j| ≤ toReal (SetBasedNet.step_errorBound I a) := by -- --- PROOF ---
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_le_sumUp _))
  refine Finset.sum_le_sum fun j _ => ?_
  have hρ : |e j| ≤ toReal (maximum (I.sup j) (neg (I.inf j))) := by
    have h1 : toReal (I.inf j) ≤ e j := (he j).1
    have h2 : e j ≤ toReal (I.sup j) := (he j).2
    rw [toReal_maximum, toReal_neg, abs_le]
    constructor
    · linarith [le_max_right (toReal (I.sup j)) (-toReal (I.inf j))]
    · linarith [le_max_left (toReal (I.sup j)) (-toReal (I.inf j))]
  rw [abs_mul]
  refine le_trans ?_ (mul_le_mulUp _ _)
  rw [toReal_absolute]
  exact mul_le_mul_of_nonneg_left hρ (abs_nonneg _)

/-- A point of `Y` at `γ`, its row `a y - bb` at most `mg`: the row's weights `dotUp a G_g` meet
the offset of [1, Prop. 3], raised by the error box and the rounding of the weights. -/
private theorem SetBasedNet.aux_rowA (Y : Zonotope (Vec 𝕋 k)) (a : Vec 𝕋 k) (bb mg : 𝕋)
    {γ : Fin Y.h → ℝ} {y : Vec ℝ k} (hY : Y.ContainsAt γ y)
    (hrow : ∑ j, toReal (a j) * y j - toReal bb ≤ toReal mg) : -- --- CONCL ---
    ∑ g, toReal (dotUp a (Y.G g)) * γ g ≤ toReal (addUp (addUp (addUp (subUp bb (dotDown a Y.c)) mg)
      (SetBasedNet.step_errorBound Y.I_error a))
        (sumUp fun g => subUp (dotUp a (Y.G g)) (dotDown a (Y.G g)))) := by -- --- PROOF ---
  obtain ⟨hγ, e, he, hy⟩ := hY
  -- the row at `y`: the center's, the generators' and the error's parts
  have hsplit : ∑ j, toReal (a j) * y j = ∑ j, toReal (a j) * toReal (Y.c j) +
      ∑ g, (∑ j, toReal (a j) * toReal (Y.G g j)) * γ g + ∑ j, toReal (a j) * e j := by
    simp only [hy, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun j g => toReal (a j) * (toReal (Y.G g j) * γ g))]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hc := dotDown_le a Y.c
  have he' := neg_abs_le (∑ j, toReal (a j) * e j)
  have hE := SetBasedNet.aux_errorBound Y.I_error a he
  -- each weight rounded up, at most its gap above the exact one
  have hg : ∑ g, toReal (dotUp a (Y.G g)) * γ g ≤
      ∑ g, (∑ j, toReal (a j) * toReal (Y.G g j)) * γ g +
        ∑ g, toReal (subUp (dotUp a (Y.G g)) (dotDown a (Y.G g))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    have hu := le_dotUp a (Y.G g)
    have hd := dotDown_le a (Y.G g)
    have hs := sub_le_subUp (dotUp a (Y.G g)) (dotDown a (Y.G g))
    have hγg := abs_le.mp (hγ g)
    nlinarith
  have hsum := sum_le_sumUp fun g => subUp (dotUp a (Y.G g)) (dotDown a (Y.G g))
  have h1 := sub_le_subUp bb (dotDown a Y.c)
  have h2 := add_le_addUp (subUp bb (dotDown a Y.c)) mg
  have h3 := add_le_addUp (addUp (subUp bb (dotDown a Y.c)) mg)
    (SetBasedNet.step_errorBound Y.I_error a)
  have h4 := add_le_addUp (addUp (addUp (subUp bb (dotDown a Y.c)) mg)
    (SetBasedNet.step_errorBound Y.I_error a))
      (sumUp fun g => subUp (dotUp a (Y.G g)) (dotDown a (Y.G g)))
  linarith

/-- A fold keeping the least value so far ends at most at every value and at the start's. -/
private theorem SetBasedNet.aux_foldLeast (F : Option 𝕋 → 𝕋 → Option 𝕋)
    (hF₀ : ∀ x, F none x = some x) (hF₁ : ∀ a x, F (some a) x = some (minimum a x))
    (xs : List 𝕋) : -- --- CONCL ---
    ∀ (m : Option 𝕋),
    (∀ x ∈ xs, ∃ v, xs.foldl F m = some v ∧ toReal v ≤ toReal x) ∧
    (∀ a, m = some a → ∃ v, xs.foldl F m = some v ∧ toReal v ≤ toReal a) := by -- --- PROOF ---
  induction xs with
  | nil => exact fun m => ⟨fun x hx => absurd hx (List.not_mem_nil), fun a ha => ⟨a, ha, le_rfl⟩⟩
  | cons x xs ih =>
    intro m
    -- the next partial value is at most `x` and at most `m`'s
    have hnext : ∃ w, F m x = some w ∧ toReal w ≤ toReal x ∧
        ∀ a, m = some a → toReal w ≤ toReal a := by
      cases m with
      | none => exact ⟨x, hF₀ x, le_rfl, fun a ha => absurd ha (by simp)⟩
      | some a =>
        refine ⟨minimum a x, hF₁ a x, ?_, fun a' ha' => ?_⟩
        · rw [toReal_minimum]
          exact min_le_right _ _
        · cases ha'
          rw [toReal_minimum]
          exact min_le_left _ _
    -- the rest of the fold, from the new value
    obtain ⟨w, hw, hwx, hwm⟩ := hnext
    rw [List.foldl_cons, hw]
    obtain ⟨ih₁, ih₂⟩ := ih (some w)
    obtain ⟨v, hv, hvw⟩ := ih₂ w rfl
    refine ⟨fun y hy => ?_, fun a ha => ⟨v, hv, hvw.trans (hwm a ha)⟩⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨v, hv, hvw.trans hwx⟩
    · exact ih₁ y hy

/-- A fold keeping the largest value so far ends at least at every value and at the start's. -/
private theorem SetBasedNet.aux_foldLargest (F : Option 𝕋 → 𝕋 → Option 𝕋)
    (hF₀ : ∀ x, F none x = some x) (hF₁ : ∀ a x, F (some a) x = some (maximum x a))
    (xs : List 𝕋) : -- --- CONCL ---
    ∀ (m : Option 𝕋),
    (∀ x ∈ xs, ∃ v, xs.foldl F m = some v ∧ toReal x ≤ toReal v) ∧
    (∀ a, m = some a → ∃ v, xs.foldl F m = some v ∧ toReal a ≤ toReal v) := by -- --- PROOF ---
  induction xs with
  | nil => exact fun m => ⟨fun x hx => absurd hx (List.not_mem_nil), fun a ha => ⟨a, ha, le_rfl⟩⟩
  | cons x xs ih =>
    intro m
    have hnext : ∃ w, F m x = some w ∧ toReal x ≤ toReal w ∧
        ∀ a, m = some a → toReal a ≤ toReal w := by
      cases m with
      | none => exact ⟨x, hF₀ x, le_rfl, fun a ha => absurd ha (by simp)⟩
      | some a =>
        refine ⟨maximum x a, hF₁ a x, ?_, fun a' ha' => ?_⟩
        · rw [toReal_maximum]
          exact le_max_left _ _
        · cases ha'
          rw [toReal_maximum]
          exact le_max_right _ _
    -- the rest of the fold, from the new value
    obtain ⟨w, hw, hwx, hwm⟩ := hnext
    rw [List.foldl_cons, hw]
    obtain ⟨ih₁, ih₂⟩ := ih (some w)
    obtain ⟨v, hv, hvw⟩ := ih₂ w rfl
    refine ⟨fun y hy => ?_, fun a ha => ⟨v, hv, (hwm a ha).trans hvw⟩⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨v, hv, hwx.trans hvw⟩
    · exact ih₁ y hy

/-- `step_least` is at most each value. -/
private theorem SetBasedNet.aux_least {xs : List 𝕋} {x : 𝕋} (hx : x ∈ xs) : -- --- CONCL ---
    toReal ((SetBasedNet.step_least xs).getD zero) ≤ toReal x := by -- --- PROOF ---
  have key : ∀ F : Option 𝕋 → 𝕋 → Option 𝕋, (∀ x, F none x = some x) →
      (∀ a x, F (some a) x = some (minimum a x)) →
      toReal ((xs.foldl F none).getD zero) ≤ toReal x := fun F h₀ h₁ => by
    obtain ⟨v, hv, hle⟩ := (SetBasedNet.aux_foldLeast F h₀ h₁ xs none).1 x hx
    rw [hv]
    exact hle
  unfold SetBasedNet.step_least
  exact key _ (by intro _; rfl) (by intro _ _; rfl)

/-- `step_largest` is at least each value. -/
private theorem SetBasedNet.aux_largest {xs : List 𝕋} {x : 𝕋} (hx : x ∈ xs) : -- --- CONCL ---
    toReal x ≤ toReal ((SetBasedNet.step_largest xs).getD zero) := by -- --- PROOF ---
  have key : ∀ F : Option 𝕋 → 𝕋 → Option 𝕋, (∀ x, F none x = some x) →
      (∀ a x, F (some a) x = some (maximum x a)) →
      toReal x ≤ toReal ((xs.foldl F none).getD zero) := fun F h₀ h₁ => by
    obtain ⟨v, hv, hle⟩ := (SetBasedNet.aux_foldLargest F h₀ h₁ xs none).1 x hx
    rw [hv]
    exact hle
  unfold SetBasedNet.step_largest
  exact key _ (by intro _; rfl) (by intro _ _; rfl)

/-- An entry of an array before the appended one. -/
private theorem SetBasedNet.aux_getD_append_left {α : Type} (a b : Array α) (i : ℕ) (x : α)
    (h : i < a.size) : (a ++ b).getD i x = a.getD i x := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left h]

/-- An entry of the appended array. -/
private theorem SetBasedNet.aux_getD_append_right {α : Type} (a b : Array α) (i : ℕ) (x : α)
    (h : a.size ≤ i) : (a ++ b).getD i x = b.getD (i - a.size) x := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_right h]

/-- An entry of an array built entry by entry. -/
private theorem SetBasedNet.aux_getD_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (x : α) {i : ℕ}
    (h : i < m) : (Array.ofFn f).getD i x = f ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- A point of a box is between its bounds. -/
private theorem SetBasedNet.aux_memBox {m : ℕ} {I : Interval (Vec 𝕋 m)} {x : Vec ℝ m}
    (h : x ∈ I.toSet) (g : Fin m) : toReal (I.inf g) ≤ x g ∧ x g ≤ toReal (I.sup g) :=
  h g

/-- A point of `Y` at `γ` whose output lies in the open polytope `p`, the child's rows `C β ≤ d`
holding at `γ`: the factor box of the child holds `γ`. -/
private theorem SetBasedNet.aux_bounds (o : SetBasedNet.VerifyOptions 𝕋) (A : Fin P → Mat 𝕋 K k)
    (b : Fin P → Vec 𝕋 K) (Y : Zonotope (Vec 𝕋 k)) (C : Array (Array 𝕋)) (d : Array 𝕋)
    (members : List (Fin P)) {p : Fin P} (hp : p ∈ members) {γ : ℕ → ℝ} {y : Vec ℝ k}
    (hγ : ∀ g, |γ g| ≤ 1) (hY : Y.ContainsAt (fun g => γ g.1) y)
    (hrow : ∀ r, ∑ j, toReal (A p r j) * y j - toReal (b p r) ≤ toReal o.margin)
    (hCd : C.size = d.size)
    (hC : ∀ i < C.size, ∑ g ∈ Finset.range Y.h, toReal ((C.getD i #[]).getD g zero) * γ g ≤
      toReal (d.getD i zero)) : -- --- CONCL ---
    ∃ bl bu, SetBasedNet.step_bounds o A b Y C d members = some (bl, bu) ∧
      ∀ g : Fin Y.h, toReal (bl.get g) ≤ γ g ∧ γ g ≤ toReal (bu.get g) := by -- --- PROOF ---
  -- the rows of `p` hold at `γ`: its unsafe outputs, then the child's rows
  have hrows : ∀ i, ∑ g, toReal ((SetBasedNet.step_polyRows o A b Y C d p).1 i g) * γ g ≤
      toReal ((SetBasedNet.step_polyRows o A b Y C d p).2 i) := by
    intro i
    simp only [SetBasedNet.step_polyRows, SetBasedNet.aux_nearest, Bool.false_eq_true, if_false]
    by_cases hi : i.val < K
    · -- a row of the polytope
      have hs : i.val < (Array.ofFn fun r : Fin K => Array.ofFn fun g : Fin Y.h =>
          dotUp (A p r) (Y.G g)).size := by simpa using hi
      have hs' : i.val < (Array.ofFn fun r : Fin K =>
          addUp (addUp (addUp (subUp (b p r) (dotDown (A p r) Y.c)) o.margin)
            (SetBasedNet.step_errorBound Y.I_error (A p r)))
            (sumUp fun g : Fin Y.h =>
              subUp (dotUp (A p r) (Y.G g)) (dotDown (A p r) (Y.G g)))).size :=
        by simpa using hi
      rw [SetBasedNet.aux_getD_append_left _ _ _ _ hs', SetBasedNet.aux_getD_ofFn _ _ hi]
      simp only [SetBasedNet.aux_getD_append_left _ _ _ _ hs, SetBasedNet.aux_getD_ofFn _ _ hi,
        SetBasedNet.aux_getD_ofFn _ _ (Fin.isLt _)]
      exact SetBasedNet.aux_rowA Y (A p ⟨i.val, hi⟩) (b p ⟨i.val, hi⟩) o.margin hY
        (hrow ⟨i.val, hi⟩)
    · -- a row of the child
      have hK : K ≤ i.val := not_lt.mp hi
      have hiC : i.val - K < C.size := by omega
      have hs : (Array.ofFn fun r : Fin K => Array.ofFn fun g : Fin Y.h =>
          dotUp (A p r) (Y.G g)).size ≤ i.val := by simpa using hK
      have hs' : (Array.ofFn fun r : Fin K =>
          addUp (addUp (addUp (subUp (b p r) (dotDown (A p r) Y.c)) o.margin)
            (SetBasedNet.step_errorBound Y.I_error (A p r)))
            (sumUp fun g : Fin Y.h =>
              subUp (dotUp (A p r) (Y.G g)) (dotDown (A p r) (Y.G g)))).size ≤
          i.val := by simpa using hK
      rw [SetBasedNet.aux_getD_append_right _ _ _ _ hs']
      simp only [SetBasedNet.aux_getD_append_right _ _ _ _ hs, Array.size_ofFn]
      have := hC _ hiC
      rw [Finset.sum_range (fun g => toReal ((C.getD (i.val - K) #[]).getD g zero) * γ g)] at this
      exact this
  -- so `p`'s factor box holds `γ`, and is not crossed
  have hmem := ConZonotope.fourierMotzkinIter_outer _ _ o.passes (fun g => hγ g.1) hrows
  have hJ : SetBasedNet.step_polyBox o A b Y C d p = some
      (Vector.ofFn (ConZonotope.fourierMotzkinIter (SetBasedNet.step_polyRows o A b Y C d p).1
        (SetBasedNet.step_polyRows o A b Y C d p).2 o.passes).inf,
       Vector.ofFn (ConZonotope.fourierMotzkinIter (SetBasedNet.step_polyRows o A b Y C d p).1
        (SetBasedNet.step_polyRows o A b Y C d p).2 o.passes).sup) := by
    unfold SetBasedNet.step_polyBox
    rw [if_neg]
    simp only [List.any_eq_true, List.mem_finRange, true_and, not_exists, SetBasedNet.aux_get_ofFn]
    intro g hg
    have h1 := toReal_lt_of_ltStrict hg
    have h2 := (SetBasedNet.aux_memBox hmem g).1
    have h3 := (SetBasedNet.aux_memBox hmem g).2
    linarith
  -- the hull of the boxes holds `p`'s
  have hpb := List.mem_filterMap.mpr ⟨p, hp, hJ⟩
  unfold SetBasedNet.step_bounds
  dsimp only
  split
  · rename_i heq
    rw [heq] at hpb
    exact absurd hpb List.not_mem_nil
  · refine ⟨_, _, rfl, fun g => ⟨?_, ?_⟩⟩
    · rw [SetBasedNet.aux_get_ofFn]
      refine (SetBasedNet.aux_least (List.mem_map_of_mem (f := fun J => J.1.get g) hpb)).trans ?_
      simpa [SetBasedNet.aux_get_ofFn] using (SetBasedNet.aux_memBox hmem g).1
    · rw [SetBasedNet.aux_get_ofFn]
      refine le_trans ?_
        (SetBasedNet.aux_largest (List.mem_map_of_mem (f := fun J => J.2.get g) hpb))
      simpa [SetBasedNet.aux_get_ofFn] using (SetBasedNet.aux_memBox hmem g).2

/-- The rows `C β ≤ d` of a child at the input weights `β`, the other factors' columns at their
absolute values (any weight in `[-1, 1]`). -/
private def SetBasedNet.aux_Valid (n : ℕ) (C : Array (Array 𝕋)) (d : Array 𝕋) (β : ℕ → ℝ) :
    Prop :=
  C.size = d.size ∧ ∀ i < C.size,
    ∑ g ∈ Finset.range n, toReal ((C.getD i #[]).getD g zero) * β g +
      ∑ g ∈ Finset.range (C.getD i #[]).size,
        (if n ≤ g then |toReal ((C.getD i #[]).getD g zero)| else 0) ≤ toReal (d.getD i zero)

/-- The rows have no weight on the factors from `n` on. -/
private def SetBasedNet.aux_Stale (n : ℕ) (C : Array (Array 𝕋)) : Prop :=
  ∀ i g, n ≤ g → toReal ((C.getD i #[]).getD g zero) = 0

/-- A row at weights `γ` that extend `β` on the first `n`: its first `n` columns at `β`, the rest at
most their absolute values. -/
private theorem SetBasedNet.aux_tail (F γ β : ℕ → ℝ) {n N S : ℕ} (hF : ∀ g, S ≤ g → F g = 0)
    (hγ : ∀ g, |γ g| ≤ 1) (hn : n ≤ N) (hγβ : ∀ g < n, γ g = β g) : -- --- CONCL ---
    ∑ g ∈ Finset.range N, F g * γ g ≤ ∑ g ∈ Finset.range n, F g * β g +
      ∑ g ∈ Finset.range S, (if n ≤ g then |F g| else 0) := by -- --- PROOF ---
  -- the first `n` columns, then the others
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Finset.sum_range_add]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun g hg => by
    rw [hγβ g (Finset.mem_range.mp hg)])) ?_
  -- each other column at most its absolute value, those past `S` zero
  have h1 : ∑ g ∈ Finset.range m, F (n + g) * γ (n + g) ≤ ∑ g ∈ Finset.range m, |F (n + g)| :=
    Finset.sum_le_sum fun g _ => by
      have := hγ (n + g)
      calc F (n + g) * γ (n + g) ≤ |F (n + g) * γ (n + g)| := le_abs_self _
        _ = |F (n + g)| * |γ (n + g)| := abs_mul _ _
        _ ≤ |F (n + g)| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = |F (n + g)| := mul_one _
  refine h1.trans ?_
  have h2 : ∑ g ∈ Finset.range m, |F (n + g)| =
      ∑ g ∈ Finset.range (n + m), (if n ≤ g then |F g| else 0) := by
    rw [Finset.sum_range_add]
    have hz : ∑ g ∈ Finset.range n, (if n ≤ g then |F g| else 0) = 0 :=
      Finset.sum_eq_zero fun g hg => if_neg (not_le.mpr (Finset.mem_range.mp hg))
    rw [hz, zero_add]
    exact Finset.sum_congr rfl fun g _ => (if_pos (Nat.le_add_right n g)).symm
  rw [h2]
  -- past `S` the terms vanish, before it they are among `S`'s
  have h3 : ∀ M, ∑ g ∈ Finset.range M, (if n ≤ g then |F g| else 0) ≤
      ∑ g ∈ Finset.range S, (if n ≤ g then |F g| else 0) := by
    intro M
    rcases le_total M S with hM | hM
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hM)
        fun g _ _ => by split_ifs <;> simp
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hM
      rw [Finset.sum_range_add]
      rw [Finset.sum_eq_zero (s := Finset.range t) fun g _ => by
        rw [hF (S + g) (Nat.le_add_right _ _)]
        simp, add_zero]
  exact h3 _

/-- The child's rows hold at weights `γ` extending `β`, row by row over `N ≥ n` columns. -/
private theorem SetBasedNet.aux_validRows {C : Array (Array 𝕋)} {d : Array 𝕋} {β γ : ℕ → ℝ}
    {N : ℕ} (hV : SetBasedNet.aux_Valid n C d β) (hγ : ∀ g, |γ g| ≤ 1) (hn : n ≤ N)
    (hγβ : ∀ g < n, γ g = β g) : -- --- CONCL ---
    ∀ i < C.size, ∑ g ∈ Finset.range N, toReal ((C.getD i #[]).getD g zero) * γ g ≤
      toReal (d.getD i zero) := by -- --- PROOF ---
  intro i hi
  refine (SetBasedNet.aux_tail (fun g => toReal ((C.getD i #[]).getD g zero)) γ β
    (S := (C.getD i #[]).size) (fun g hg => ?_) hγ hn hγβ).trans (hV.2 i hi)
  show toReal ((C.getD i #[]).getD g zero) = 0
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hg, Option.getD_none, toReal_zero]

/-- `z` is the input set `(cx, Gx)` at the weights `β` in `[-1, 1]`, up to the error radii `s`. -/
private def SetBasedNet.aux_Covers (z : Vec ℝ n) (cx : Vector 𝕋 n) (Gx : Vector (Vector 𝕋 n) n)
    (s : Vector 𝕋 n) (β : ℕ → ℝ) : Prop :=
  (∀ g, |β g| ≤ 1) ∧ ∀ j : Fin n,
    |z j - (toReal (cx.get j) + ∑ g : Fin n, toReal ((Gx.get g).get j) * β g)| ≤ toReal (s.get j)

/-- The input set rescaled to `β = β_c + β_r β'`, its rounding added to the error radii, holds `z`
at `β'`. -/
private theorem SetBasedNet.aux_rescaleSet {z : Vec ℝ n} {cx : Vector 𝕋 n}
    {Gx : Vector (Vector 𝕋 n) n} {s : Vector 𝕋 n} {β β' : ℕ → ℝ} (bcv brv : ℕ → 𝕋)
    (hcov : SetBasedNet.aux_Covers z cx Gx s β) (hβ' : ∀ g, |β' g| ≤ 1)
    (hres : ∀ g < n, β g = toReal (bcv g) + toReal (brv g) * β' g) (cx' : Vector 𝕋 n)
    (Gx' : Vector (Vector 𝕋 n) n) (s' : Vector 𝕋 n)
    (hcx : ∀ j, cx'.get j =
      addUp (cx.get j) (sumUp fun g : Fin n => mulUp (bcv g.val) ((Gx.get g).get j)))
    (hGx : ∀ g j, (Gx'.get g).get j = mulUp ((Gx.get g).get j) (brv g.val))
    (hs : ∀ j, s'.get j = addUp (addUp (s.get j) (subUp (cx'.get j) (addDown (cx.get j)
        (sumDown fun g : Fin n => mulDown (bcv g.val) ((Gx.get g).get j)))))
      (sumUp fun g : Fin n => subUp (mulUp ((Gx.get g).get j) (brv g.val))
        (mulDown ((Gx.get g).get j) (brv g.val)))) : -- --- CONCL ---
    SetBasedNet.aux_Covers z cx' Gx' s' β' := by -- --- PROOF ---
  refine ⟨hβ', fun j => ?_⟩
  have hzj := abs_le.mp (hcov.2 j)
  set lo := addDown (cx.get j) (sumDown fun g : Fin n => mulDown (bcv g.val) ((Gx.get g).get j))
  set gap := sumUp fun g : Fin n => subUp (mulUp ((Gx.get g).get j) (brv g.val))
    (mulDown ((Gx.get g).get j) (brv g.val))
  -- the old weights, split at the new ones
  have hsplit : ∑ g : Fin n, toReal ((Gx.get g).get j) * β g =
      ∑ g : Fin n, toReal (bcv g) * toReal ((Gx.get g).get j) +
        ∑ g : Fin n, toReal ((Gx.get g).get j) * toReal (brv g) * β' g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hres g g.2]
    ring
  -- the center rounded up and down
  have hU : toReal (cx.get j) + ∑ g : Fin n, toReal (bcv g) * toReal ((Gx.get g).get j) ≤
      toReal (cx'.get j) := by
    rw [hcx j]
    refine le_trans ?_ (add_le_addUp _ _)
    exact add_le_add le_rfl ((Finset.sum_le_sum fun g _ => mul_le_mulUp _ _).trans
      (sum_le_sumUp _))
  have hL : toReal lo ≤
      toReal (cx.get j) + ∑ g : Fin n, toReal (bcv g) * toReal ((Gx.get g).get j) :=
    (addDown_le_add _ _).trans (add_le_add le_rfl ((sumDown_le_sum _).trans
      (Finset.sum_le_sum fun g _ => mulDown_le_mul _ _)))
  -- the generators rounded up, each within its gap
  have hG : |∑ g : Fin n, toReal ((Gx.get g).get j) * toReal (brv g) * β' g -
      ∑ g : Fin n, toReal ((Gx'.get g).get j) * β' g| ≤ toReal gap := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_le_sumUp _))
    refine Finset.sum_le_sum fun g _ => ?_
    rw [hGx, ← sub_mul, abs_mul]
    have hu := mul_le_mulUp ((Gx.get g).get j) (brv g.val)
    have hd := mulDown_le_mul ((Gx.get g).get j) (brv g.val)
    have hgap := sub_le_subUp (mulUp ((Gx.get g).get j) (brv g.val))
      (mulDown ((Gx.get g).get j) (brv g.val))
    have h1 : |toReal ((Gx.get g).get j) * toReal (brv g) -
        toReal (mulUp ((Gx.get g).get j) (brv g.val))| ≤
        toReal (subUp (mulUp ((Gx.get g).get j) (brv g.val))
          (mulDown ((Gx.get g).get j) (brv g.val))) := by
      rw [abs_le]
      constructor <;> linarith
    calc _ ≤ _ * 1 := mul_le_mul h1 (hβ' g) (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = _ := mul_one _
  have hGab := abs_le.mp hG
  -- the error radii grow by both
  have hc := sub_le_subUp (cx'.get j) lo
  have ha1 := add_le_addUp (s.get j) (subUp (cx'.get j) lo)
  have ha2 := add_le_addUp (addUp (s.get j) (subUp (cx'.get j) lo)) gap
  rw [hs j, abs_le]
  rw [hsplit] at hzj
  constructor <;> linarith [hzj.1, hzj.2, hGab.1, hGab.2]

/-- An entry of an array mapped with its indices. -/
private theorem SetBasedNet.aux_getD_mapIdx {α β : Type} (row : Array α) (f : ℕ → α → β) (g : ℕ)
    (y : β) : (row.mapIdx f).getD g y = if h : g < row.size then f g row[g] else y := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
  split_ifs with h
  · simp [h]
  · simp [Array.getElem?_eq_none (not_lt.mp h)]

/-- An entry of a mapped zip. -/
private theorem SetBasedNet.aux_getD_zipMap {α β γ : Type} (C : Array α) (d : Array β)
    (F : α × β → γ) {i : ℕ} (hi : i < C.size) (hd : i < d.size) (x : α) (y : β) (z : γ) :
    ((C.zip d).map F).getD i z = F (C.getD i x, d.getD i y) := by
  simp [Array.getD_eq_getD_getElem?, hi, hd]

/-- An entry of a mapped array. -/
private theorem SetBasedNet.aux_getD_map {α β : Type} (C : Array α) (F : α → β) {i : ℕ}
    (hi : i < C.size) (x : α) (z : β) : (C.map F).getD i z = F (C.getD i x) := by
  simp [Array.getD_eq_getD_getElem?, hi]

omit [SoundFloatArithmetic 𝕋] in
/-- An entry of a row rescaled by `β_r` with the columns from `n` on dropped. -/
private theorem SetBasedNet.aux_rowEntry (row : Array 𝕋) (brv : ℕ → 𝕋) (n g : ℕ) :
    ((row.mapIdx fun g v => mulUp v (brv g)).mapIdx fun g v => if g < n then v else zero).getD g
      zero = if g < row.size ∧ g < n then mulUp (row.getD g zero) (brv g) else zero := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
  by_cases h : g < row.size
  · simp [h]
  · simp [h]

/-- Rows with larger offsets still hold. -/
private theorem SetBasedNet.aux_validMono {C : Array (Array 𝕋)} {d d' : Array 𝕋} {β : ℕ → ℝ}
    (hV : SetBasedNet.aux_Valid n C d β) (hs : d'.size = d.size)
    (hd : ∀ i < d.size, toReal (d.getD i zero) ≤ toReal (d'.getD i zero)) :
    SetBasedNet.aux_Valid n C d' β :=
  ⟨hV.1.trans hs.symm, fun i hi => (hV.2 i hi).trans (hd i (hV.1 ▸ hi))⟩

/-- The rows rescaled to `β = β_c + β_r β'`, their rounding added to the offsets and the other
factors' columns dropped, hold at `β'`. -/
private theorem SetBasedNet.aux_rescaleRows {C : Array (Array 𝕋)} {d : Array 𝕋} {N : ℕ}
    {β β' : ℕ → ℝ} (bcv brv : ℕ → 𝕋) (hV : SetBasedNet.aux_Valid n C d β)
    (hS : SetBasedNet.aux_Stale n C) (hN : n ≤ N) (hβ' : ∀ g, |β' g| ≤ 1)
    (hres : ∀ g < n, β g = toReal (bcv g) + toReal (brv g) * β' g) : -- --- CONCL ---
    SetBasedNet.aux_Valid n
      ((C.map fun row => row.mapIdx fun g v => mulUp v (brv g)).map
        fun row => row.mapIdx fun g v => if g < n then v else zero)
      ((C.zip d).map fun (row, e) =>
        addUp (subUp e (sumDown fun g : Fin N => mulDown (row.getD g.val zero) (bcv g.val)))
          (sumUp fun g : Fin n => subUp (mulUp (row.getD g.val zero) (brv g.val))
            (mulDown (row.getD g.val zero) (brv g.val)))) β' := by -- --- PROOF ---
  -- row `i` of the new rows and offsets
  refine ⟨by simp [hV.1], fun i hi => ?_⟩
  simp only [Array.size_map] at hi
  have hid : i < d.size := hV.1 ▸ hi
  rw [SetBasedNet.aux_getD_map _ _ (by simpa using hi) #[],
    SetBasedNet.aux_getD_map _ _ hi #[],
    SetBasedNet.aux_getD_zipMap _ _ _ hi hid #[] zero]
  set row := C.getD i #[] with hrow
  -- the dropped columns are zero
  simp only [SetBasedNet.aux_rowEntry]
  have htail : ∀ N, ∑ g ∈ Finset.range N, (if n ≤ g then |toReal
      (if g < row.size ∧ g < n then mulUp (row.getD g zero) (brv g) else zero)| else 0) = 0 :=
    fun N => Finset.sum_eq_zero fun g _ => by
      split_ifs with h1 h2
      · omega
      · rw [toReal_zero, abs_zero]
      · rfl
  rw [htail, add_zero]
  -- each kept column within its gap of `row_g β_r,g`, which is `row_g (β_g - β_c,g)`
  have hcol : ∀ g < n, toReal
      (if g < row.size ∧ g < n then mulUp (row.getD g zero) (brv g) else zero) * β' g ≤
      toReal (row.getD g zero) * (β g - toReal (bcv g)) +
        toReal (subUp (mulUp (row.getD g zero) (brv g)) (mulDown (row.getD g zero) (brv g))) := by
    intro g hg
    have hu := mul_le_mulUp (row.getD g zero) (brv g)
    have hd := mulDown_le_mul (row.getD g zero) (brv g)
    have hgap := sub_le_subUp (mulUp (row.getD g zero) (brv g)) (mulDown (row.getD g zero) (brv g))
    have hb := abs_le.mp (hβ' g)
    have hβg : β g - toReal (bcv g) = toReal (brv g) * β' g := by rw [hres g hg]; ring
    rw [hβg]
    -- a column of the row, or one past its end
    by_cases hs : g < row.size
    · rw [if_pos ⟨hs, hg⟩]
      set m := toReal (mulUp (row.getD g zero) (brv g))
      set e := toReal (row.getD g zero) * toReal (brv g)
      have : (m - e) * β' g ≤ m - e := by nlinarith
      nlinarith
    · have h0 : row.getD g zero = zero := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (not_lt.mp hs)]
        rfl
      rw [if_neg (fun h => hs h.1), toReal_zero, zero_mul]
      rw [h0] at hu hd hgap ⊢
      rw [toReal_zero, zero_mul] at hu hd ⊢
      linarith
  -- summed, against the old row and the offset rounded up
  have hold := hV.2 i hi
  rw [← hrow] at hold
  have hnn : 0 ≤ ∑ g ∈ Finset.range row.size,
      (if n ≤ g then |toReal (row.getD g zero)| else 0) :=
    Finset.sum_nonneg fun g _ => by split_ifs <;> simp
  have hsum := Finset.sum_le_sum (s := Finset.range n) fun g hg => hcol g (Finset.mem_range.mp hg)
  rw [Finset.sum_add_distrib] at hsum
  have e₁ : ∑ g ∈ Finset.range n, toReal (row.getD g zero) * (β g - toReal (bcv g)) =
      ∑ g ∈ Finset.range n, toReal (row.getD g zero) * β g -
        ∑ g ∈ Finset.range n, toReal (row.getD g zero) * toReal (bcv g) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  -- the center's part over all factors, rounded down, is that of the first `n`; the gaps up
  have e₂ := Fin.sum_univ_eq_sum_range (fun g => toReal (row.getD g zero) * toReal (bcv g)) n
  have e₄ := Fin.sum_univ_eq_sum_range (fun g => toReal (row.getD g zero) * toReal (bcv g)) N
  have e₅ : ∑ g ∈ Finset.range n, toReal (row.getD g zero) * toReal (bcv g) =
      ∑ g ∈ Finset.range N, toReal (row.getD g zero) * toReal (bcv g) :=
    Finset.sum_subset (Finset.range_subset_range.mpr hN) fun g _ hg => by
      rw [hrow, hS i g (not_lt.mp (Finset.mem_range.not.mp hg)), zero_mul]
  have e₃ := Fin.sum_univ_eq_sum_range (fun g => toReal (subUp (mulUp (row.getD g zero) (brv g))
    (mulDown (row.getD g zero) (brv g)))) n
  have hdn : toReal (sumDown fun g : Fin N => mulDown (row.getD g.val zero) (bcv g.val)) ≤
      ∑ g : Fin N, toReal (row.getD g.val zero) * toReal (bcv g.val) :=
    (sumDown_le_sum _).trans (Finset.sum_le_sum fun g _ => mulDown_le_mul _ _)
  have hup := sum_le_sumUp fun g : Fin n => subUp (mulUp (row.getD g.val zero) (brv g.val))
    (mulDown (row.getD g.val zero) (brv g.val))
  have h1 := sub_le_subUp (d.getD i zero)
    (sumDown fun g : Fin N => mulDown (row.getD g.val zero) (bcv g.val))
  have h2 := add_le_addUp (subUp (d.getD i zero)
    (sumDown fun g : Fin N => mulDown (row.getD g.val zero) (bcv g.val)))
    (sumUp fun g : Fin n => subUp (mulUp (row.getD g.val zero) (brv g.val))
      (mulDown (row.getD g.val zero) (brv g.val)))
  linarith

/-- Offsets raised by absolute values are no lower. -/
private theorem SetBasedNet.aux_raised {m : ℕ} (C : Array (Array 𝕋)) (d : Array 𝕋) {i : ℕ}
    (hC : i < C.size) (hd : i < d.size) :
    toReal (d.getD i zero) ≤ toReal (((C.zip d).map fun x =>
      addUp x.2 (sumUp fun g : Fin m => absolute (x.1.getD (n + g.val) zero))).getD i zero) := by
  rw [SetBasedNet.aux_getD_zipMap _ _ _ hC hd #[] zero]
  refine le_trans (le_add_of_nonneg_right ?_) (add_le_addUp _ _)
  exact le_trans (Finset.sum_nonneg fun g _ => by rw [toReal_absolute]; exact abs_nonneg _)
    (sum_le_sumUp _)

/-- Rows rescaled with the columns from `n` on dropped have no weight there. -/
private theorem SetBasedNet.aux_staleProj (C : Array (Array 𝕋)) (brv : ℕ → 𝕋) : -- --- CONCL ---
    SetBasedNet.aux_Stale n ((C.map fun row => row.mapIdx fun g v => mulUp v (brv g)).map
      fun row => row.mapIdx fun g v => if g < n then v else zero) := by -- --- PROOF ---
  intro i g hg
  by_cases hi : i < C.size
  · rw [SetBasedNet.aux_getD_map _ _ (by simpa using hi) #[],
      SetBasedNet.aux_getD_map _ _ hi #[], SetBasedNet.aux_rowEntry,
      if_neg (fun h => by omega), toReal_zero]
  · have : ((C.map fun row => row.mapIdx fun g v => mulUp v (brv g)).map
        fun row => row.mapIdx fun g v => if g < n then v else zero).getD i #[] = #[] := by
      simp [Array.getD_eq_getD_getElem?, hi]
    rw [this]
    simp [Array.getD_eq_getD_getElem?, toReal_zero]

/-- One pass keeps `z`: the input set rescaled to the factor box holds it at new weights `β'`,
which the rows keep, and the old output weights are `β_c + β_r β'`. -/
private theorem SetBasedNet.aux_rescale (o : SetBasedNet.VerifyOptions 𝕋)
    {z : Vec ℝ n} {cx : Vector 𝕋 n} {Gx : Vector (Vector 𝕋 n) n} {s : Vector 𝕋 n}
    {C : Array (Array 𝕋)} {d : Array 𝕋} {Y : Zonotope (Vec 𝕋 k)} {bl bu : Vector 𝕋 Y.h}
    {β γ : ℕ → ℝ} (hcov : SetBasedNet.aux_Covers z cx Gx s β) (hV : SetBasedNet.aux_Valid n C d β)
    (hS : SetBasedNet.aux_Stale n C) (hnY : n ≤ Y.h) (hγβ : ∀ g < n, γ g = β g)
    (hbb : ∀ g : Fin Y.h, toReal (bl.get g) ≤ γ g ∧ γ g ≤ toReal (bu.get g)) : -- --- CONCL ---
    ∃ β', SetBasedNet.aux_Covers z (SetBasedNet.step_rescale o cx Gx s C d Y bl bu).1
        (SetBasedNet.step_rescale o cx Gx s C d Y bl bu).2.1
        (SetBasedNet.step_rescale o cx Gx s C d Y bl bu).2.2.1 β' ∧
      SetBasedNet.aux_Valid n (SetBasedNet.step_rescale o cx Gx s C d Y bl bu).2.2.2.1
        (SetBasedNet.step_rescale o cx Gx s C d Y bl bu).2.2.2.2.1 β' := by -- --- PROOF ---
  -- the factor box's center and radii hold it
  have hbox := SetBasedNet.aux_box bl bu
  unfold SetBasedNet.step_rescale
  rcases hb : SetBasedNet.step_box bl bu with ⟨bc, br⟩
  rw [hb] at hbox
  simp only [SetBasedNet.aux_nearest, Bool.false_eq_true, if_false]
  -- the new weights: `γ = β_c + β_r β'` on the factor box
  have hsc : ∀ g : Fin Y.h, ∃ σ : ℝ, |σ| ≤ 1 ∧ γ g = toReal (bc.get g) + toReal (br.get g) * σ :=
    fun g => SetBasedNet.aux_scale (abs_le.mpr ⟨by linarith [(hbox g).1, (hbb g).1],
      by linarith [(hbox g).2, (hbb g).2]⟩)
  choose σ hσ using hsc
  -- zero past the output's factors
  let β' : ℕ → ℝ := fun g => if h : g < Y.h then σ ⟨g, h⟩ else 0
  have hβ' : ∀ g, |β' g| ≤ 1 := fun g => by
    simp only [β']
    split_ifs with h
    · exact (hσ _).1
    · simp
  have hres : ∀ g < n, β g = toReal (if h : g < Y.h then bc.get ⟨g, h⟩ else zero) +
      toReal (if h : g < Y.h then br.get ⟨g, h⟩ else zero) * β' g := fun g hg => by
    have hgY : g < Y.h := lt_of_lt_of_le hg hnY
    simp only [β', dif_pos hgY]
    rw [← hγβ g hg]
    exact (hσ ⟨g, hgY⟩).2
  -- the input set rescaled
  refine ⟨β', SetBasedNet.aux_rescaleSet _ _ hcov hβ' hres _ _ _
    (fun j => SetBasedNet.aux_get_ofFn _ _) (fun g j => ?_) (fun j => SetBasedNet.aux_get_ofFn _ _),
    ?_⟩
  · rw [SetBasedNet.aux_get_ofFn]
    simp [Vector.get]
  -- the rows, raised by the dropped factors
  have hR := SetBasedNet.aux_rescaleRows _ _ hV hS hnY hβ' hres
  split_ifs with hpj
  · refine SetBasedNet.aux_validMono hR (by simp) fun i hi => ?_
    simp only [Array.size_map, Array.size_zip] at hi
    exact SetBasedNet.aux_raised _ _ (by simp; omega) (by simp; omega)
  · exact hR

/-- A pass leaves rows with no weight on the factors from `n` on. -/
private theorem SetBasedNet.aux_rescaleStale (o : SetBasedNet.VerifyOptions 𝕋) (cx : Vector 𝕋 n)
    (Gx : Vector (Vector 𝕋 n) n) (s : Vector 𝕋 n) (C : Array (Array 𝕋)) (d : Array 𝕋)
    (Y : Zonotope (Vec 𝕋 k)) (bl bu : Vector 𝕋 Y.h) : -- --- CONCL ---
    SetBasedNet.aux_Stale n
      (SetBasedNet.step_rescale o cx Gx s C d Y bl bu).2.2.2.1 := by -- --- PROOF ---
  unfold SetBasedNet.step_rescale
  exact SetBasedNet.aux_staleProj _ _

/-- A row with one nonzero column `g`, of value `v`, holds when `v β_g` is below its offset. -/
private theorem SetBasedNet.aux_rowSingle (row : Array 𝕋) (e : 𝕋) (g : Fin n) (v : ℝ) (β : ℕ → ℝ)
    (hrow : ∀ g', toReal (row.getD g' zero) = if g' = g.val then v else 0)
    (h : v * β g ≤ toReal e) : -- --- CONCL ---
    ∑ g' ∈ Finset.range n, toReal (row.getD g' zero) * β g' +
      ∑ g' ∈ Finset.range row.size,
        (if n ≤ g' then |toReal (row.getD g' zero)| else 0) ≤ toReal e := by -- --- PROOF ---
  simp only [hrow]
  have h1 : ∑ g' ∈ Finset.range n, (if g' = g.val then v else 0) * β g' = v * β g := by
    simp [ite_mul, Finset.sum_ite_eq', g.isLt]
  have h2 : ∑ g' ∈ Finset.range row.size,
      (if n ≤ g' then |if g' = g.val then v else 0| else 0) = 0 :=
    Finset.sum_eq_zero fun g' _ => by
      split_ifs with ha hb
      · omega
      · simp
      · rfl
  rw [h1, h2, add_zero]
  exact h

/-- The unit row of factor `g`. -/
private theorem SetBasedNet.aux_hot (q : ℕ) (g : Fin n) (hq : n ≤ q) (g' : ℕ) : -- --- CONCL ---
    toReal ((Array.ofFn fun c : Fin q => if c.val = g.val then (one : 𝕋) else zero).getD g' zero) =
      if g' = g.val then 1 else 0 := by -- --- PROOF ---
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases h : g' < q
  · simp only [h, dif_pos, Option.getD_some]
    split_ifs <;> simp [toReal_one, toReal_zero]
  · have : g' ≠ g.val := by omega
    simp [h, this, toReal_zero]

/-- The negated unit row of factor `g`. -/
private theorem SetBasedNet.aux_hotNeg (q : ℕ) (g : Fin n) (hq : n ≤ q) (g' : ℕ) : -- --- CONCL ---
    toReal (((Array.ofFn fun c : Fin q => if c.val = g.val then (one : 𝕋) else zero).map neg).getD
      g' zero) = if g' = g.val then -1 else 0 := by -- --- PROOF ---
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_ofFn]
  by_cases h : g' < q
  · simp only [h, dif_pos, Option.map_some, Option.getD_some, toReal_neg]
    split_ifs <;> simp [toReal_one, toReal_zero]
  · have : g' ≠ g.val := by omega
    simp [h, this, toReal_zero]

/-- The zero row. -/
private theorem SetBasedNet.aux_rep (q g' : ℕ) :
    toReal ((Array.replicate q (zero : 𝕋)).getD g' zero) = 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> simp [toReal_zero]

/-- The rows of the pieces chosen by `choose` hold at `β` when each factor lies in its piece. -/
private theorem SetBasedNet.aux_pieces (q : ℕ) (hq : n ≤ q) (cuts : List 𝕋) (top : List (Fin n))
    (choose : Fin n → ℕ) (β : ℕ → ℝ)
    (hlow : ∀ g ∈ top, choose g ≠ 0 → toReal (cuts.getD (choose g - 1) zero) ≤ β g)
    (hup : ∀ g ∈ top, choose g + 1 ≠ cuts.length + 1 →
      β g ≤ toReal (cuts.getD (choose g) zero)) : -- --- CONCL ---
    SetBasedNet.aux_Valid n (SetBasedNet.step_pieceRows q cuts top (top.map choose)).1
      (SetBasedNet.step_pieceRows q cuts top (top.map choose)).2 β := by -- --- PROOF ---
  -- the factors zipped with their pieces
  have hz : ∀ l : List (Fin n), l.zip (l.map choose) = l.map fun g => (g, choose g) := by
    intro l; induction l <;> simp_all
  unfold SetBasedNet.step_pieceRows
  rw [hz]
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [List.size_toArray, List.length_map] at hi
  -- every row is a single input factor's bound, or zero
  have key : ∀ x ∈ (top.map fun g => (g, choose g)).flatMap (fun x : Fin n × ℕ =>
      [if x.2 = 0 then (Array.replicate q (zero : 𝕋), (zero : 𝕋)) else
        ((Array.ofFn fun c : Fin q => if c.val = x.1.val then one else zero).map neg,
          neg (cuts.getD (x.2 - 1) zero)),
       if x.2 + 1 = cuts.length + 1 then (Array.replicate q zero, zero) else
        (Array.ofFn fun c : Fin q => if c.val = x.1.val then one else zero, cuts.getD x.2 zero)]),
      ∑ g' ∈ Finset.range n, toReal (x.1.getD g' zero) * β g' +
        ∑ g' ∈ Finset.range x.1.size,
          (if n ≤ g' then |toReal (x.1.getD g' zero)| else 0) ≤ toReal x.2 := by
    -- the lower and the upper row of a factor `g'` in its piece
    intro x hx
    obtain ⟨⟨g, ii⟩, hgi, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨g', hg', heq⟩ := List.mem_map.mp hgi
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · split_ifs with h0
      · exact SetBasedNet.aux_rowSingle _ _ g' 0 β (fun g'' => by
          rw [SetBasedNet.aux_rep]; split_ifs <;> rfl) (by simp [toReal_zero])
      · exact SetBasedNet.aux_rowSingle _ _ g' (-1) β (SetBasedNet.aux_hotNeg q g' hq)
          (by rw [toReal_neg]; linarith [hlow g' hg' h0])
    · -- the upper row
      split_ifs with h0
      · exact SetBasedNet.aux_rowSingle _ _ g' 0 β (fun g'' => by
          rw [SetBasedNet.aux_rep]; split_ifs <;> rfl) (by simp [toReal_zero])
      · exact SetBasedNet.aux_rowSingle _ _ g' 1 β (SetBasedNet.aux_hot q g' hq)
          (by linarith [hup g' hg' h0])
  have := key _ (List.getElem_mem hi)
  simpa only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] using this

/-- The rows of the pieces have no weight on the factors from `n` on. -/
private theorem SetBasedNet.aux_piecesStale (q : ℕ) (hq : n ≤ q) (cuts : List 𝕋)
    (top : List (Fin n)) (t : List ℕ) : -- --- CONCL ---
    SetBasedNet.aux_Stale n (SetBasedNet.step_pieceRows q cuts top t).1 := by -- --- PROOF ---
  intro i g hg
  unfold SetBasedNet.step_pieceRows
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  -- row `i`, if any, is zero, or a unit row of an input factor, negated or not
  rcases h : ((top.zip t).flatMap fun x : Fin n × ℕ =>
      [if x.2 = 0 then (Array.replicate q (zero : 𝕋), (zero : 𝕋)) else
        ((Array.ofFn fun c : Fin q => if c.val = x.1.val then one else zero).map neg,
          neg (cuts.getD (x.2 - 1) zero)),
       if x.2 + 1 = cuts.length + 1 then (Array.replicate q zero, zero) else
        (Array.ofFn fun c : Fin q => if c.val = x.1.val then one else zero,
          cuts.getD x.2 zero)])[i]? with _ | x
  · simp [toReal_zero]
  · have hx := List.mem_of_getElem? h
    obtain ⟨⟨g', ii⟩, _, hx⟩ := List.mem_flatMap.mp hx
    have hne : g ≠ g'.val := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [Option.map_some, Option.getD_some, ← Array.getD_eq_getD_getElem?]
    rcases hx with rfl | rfl <;> split_ifs
    all_goals first
      | exact SetBasedNet.aux_rep q g
      | (rw [SetBasedNet.aux_hotNeg q g' hq g, if_neg hne])
      | (rw [SetBasedNet.aux_hot q g' hq g, if_neg hne])

/-- Every combination of digits below `m` is one `step_digits` produces: the fold of the last
split fastest, from a number `q m^s + v`, leaves `q`. -/
private theorem SetBasedNet.aux_digitsFold (m : ℕ) (F : List ℕ × ℕ → ℕ → List ℕ × ℕ)
    (hF : ∀ acc rest x, F (acc, rest) x = ((rest % m) :: acc, rest / m)) (t : List ℕ)
    (ht : ∀ a ∈ t, a < m) : -- --- CONCL ---
    ∃ v < m ^ t.length, ∀ l : List ℕ, l.length = t.length →
      ∀ acc q, l.foldl F (acc, q * m ^ t.length + v) = (t ++ acc, q) := by -- --- PROOF ---
  induction t using List.reverseRecOn with
  | nil =>
    refine ⟨0, by simp, fun l hl acc q => ?_⟩
    have : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst this
    simp
  | append_singleton t a ih =>
    -- the last digit is the remainder, the others those of the quotient
    obtain ⟨v, hv, hfold⟩ := ih fun x hx => ht x (List.mem_append_left _ hx)
    have ha : a < m := ht a (by simp)
    refine ⟨v * m + a, ?_, fun l hl acc q => ?_⟩
    · rw [List.length_append, List.length_singleton, pow_succ]
      calc v * m + a < v * m + m := by omega
        _ = (v + 1) * m := by ring
        _ ≤ m ^ t.length * m := Nat.mul_le_mul_right _ hv
    · obtain ⟨x, l', rfl⟩ : ∃ x l', l = x :: l' := by
        cases l with
        | nil => simp at hl
        | cons x l' => exact ⟨x, l', rfl⟩
      have hl' : l'.length = t.length := by simpa using hl
      have e : q * m ^ (t ++ [a]).length + (v * m + a) = (q * m ^ t.length + v) * m + a := by
        rw [List.length_append, List.length_singleton, pow_succ]; ring
      have h1 : ((q * m ^ t.length + v) * m + a) % m = a := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
      have h2 : ((q * m ^ t.length + v) * m + a) / m = q * m ^ t.length + v := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
      rw [e, List.foldl_cons, hF, h1, h2, hfold l' hl']
      simp

/-- Every combination of pieces is a combination `h` of `step_digits`. -/
private theorem SetBasedNet.aux_digits (m : ℕ) (t : List ℕ) (ht : ∀ a ∈ t, a < m) : -- --- CONCL ---
    ∃ h < m ^ t.length, SetBasedNet.step_digits m t.length h = t := by -- --- PROOF ---
  obtain ⟨v, hv, hfold⟩ := SetBasedNet.aux_digitsFold m
    (fun (acc, rest) _ => ((rest % m) :: acc, rest / m)) (fun _ _ _ => rfl) t ht
  refine ⟨v, hv, ?_⟩
  have h := hfold (List.range t.length) (by simp) [] 0
  simp only [zero_mul, zero_add, List.append_nil] at h
  exact congrArg Prod.fst h

/-- The passes of [1, Prop. 2] keep `z`: the child is not empty and its input set holds `z`. -/
private theorem SetBasedNet.aux_refine (o : SetBasedNet.VerifyOptions 𝕋)
    {enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k)} {f : Vec ℝ n → Vec ℝ k}
    (hE : SetBasedNet.EnclosesSharing enclose f) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (members : List (Fin P)) {p : Fin P} (hp : p ∈ members) {z : Vec ℝ n}
    (hrow : ∀ r, ∑ j, toReal (A p r j) * f z j - toReal (b p r) ≤
      toReal o.margin) : -- --- CONCL ---
    ∀ fuel it cx Gx s C d (Y : Zonotope (Vec 𝕋 k)) (β γ : ℕ → ℝ),
      SetBasedNet.aux_Covers z cx Gx s β → SetBasedNet.aux_Valid n C d β →
      SetBasedNet.aux_Stale n C → n ≤ Y.h → (∀ g, |γ g| ≤ 1) → (∀ g < n, γ g = β g) →
      Y.ContainsAt (fun g => γ g.1) (f z) →
      (SetBasedNet.step_refine o enclose A b members fuel it cx Gx s C d Y).2.2.2 = false ∧
        ∃ β', SetBasedNet.aux_Covers z (SetBasedNet.step_refine o enclose A b members fuel it cx Gx
          s C d Y).1 (SetBasedNet.step_refine o enclose A b members fuel it cx Gx s C d Y).2.1
          (SetBasedNet.step_refine o enclose A b members fuel it cx Gx s C d Y).2.2.1
          β' := by -- --- PROOF ---
  intro fuel
  induction fuel with
  | zero =>
    intro it cx Gx s C d Y β γ hcov _ _ _ _ _ _
    exact ⟨rfl, β, hcov⟩
  | succ fuel ih =>
    intro it cx Gx s C d Y β γ hcov hV hS hnY hγ hγβ hY
    rw [SetBasedNet.step_refine]
    by_cases hit : o.refineIter ≤ it
    · rw [if_pos hit]
      exact ⟨rfl, β, hcov⟩
    rw [if_neg hit]
    -- the factor box of the child holds its output weights
    obtain ⟨bl, bu, hbd, hbb⟩ := SetBasedNet.aux_bounds o A b Y C d members hp hγ hY hrow hV.1
      (SetBasedNet.aux_validRows hV hγ hnY hγβ)
    simp only [hbd, SetBasedNet.aux_nearest, Bool.false_eq_true, if_false]
    -- the pass keeps `z`
    obtain ⟨β', hcov', hV'⟩ := SetBasedNet.aux_rescale o hcov hV hS hnY hγβ hbb
    have hS' := SetBasedNet.aux_rescaleStale o cx Gx s C d Y bl bu
    rcases hR : SetBasedNet.step_rescale o cx Gx s C d Y bl bu with
      ⟨cx', Gx', s', C'', d'', still⟩
    rw [hR] at hcov' hV' hS'
    simp only []
    split_ifs with hc
    · exact ⟨rfl, β', hcov'⟩
    -- the rescaled set holds `z` at `β'`, so the next output holds `f z`
    have hX : Zonotope.ContainsAt (⟨n, fun j => cx'.get j, fun g j => (Gx'.get g).get j,
        ⟨-(fun j => s'.get j), fun j => s'.get j⟩⟩ : Zonotope (Vec 𝕋 n)) (fun j => β' j.1) z := by
      refine ⟨fun j => hcov'.1 j, fun i => z i - (toReal (cx'.get i) +
        ∑ g : Fin n, toReal ((Gx'.get g).get i) * β' g), fun i => ?_, fun i => by ring⟩
      have := abs_le.mp (hcov'.2 i)
      show toReal (-(s'.get i)) ≤ z i - (toReal (cx'.get i) +
          ∑ g : Fin n, toReal ((Gx'.get g).get i) * β' g) ∧ z i - (toReal (cx'.get i) +
          ∑ g : Fin n, toReal ((Gx'.get g).get i) * β' g) ≤ toReal (s'.get i)
      rw [toReal_neg']
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hh, β'', hβ'', hagree, hY'⟩ := hE _ β' z hcov'.1 hX
    rw [Zonotope.materialise_eq]
    exact ih (it + 1) cx' Gx' s' C'' d'' _ β' β'' hcov' hV' hS' hh hβ'' hagree hY'

/-- The box of the refined input set, its error radii added, holds `z`. -/
private theorem SetBasedNet.aux_radius {z : Vec ℝ n} {cx : Vector 𝕋 n}
    {G : Vector (Vector 𝕋 n) n} {s : Vector 𝕋 n} {β : ℕ → ℝ}
    (hcov : SetBasedNet.aux_Covers z cx G s β) (j : Fin n) : -- --- CONCL ---
    toReal (subDown (cx.get j) (addUp (sumUp fun g : Fin n => absolute ((G.get g).get j))
        (s.get j))) ≤ z j ∧
      z j ≤ toReal (addUp (cx.get j) (addUp (sumUp fun g : Fin n => absolute ((G.get g).get j))
        (s.get j))) := by -- --- PROOF ---
  have hz := abs_le.mp (hcov.2 j)
  -- the generators at weights in `[-1, 1]` are at most their absolute values
  have hG : |∑ g : Fin n, toReal ((G.get g).get j) * β g| ≤
      toReal (sumUp fun g : Fin n => absolute ((G.get g).get j)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_le_sumUp _))
    refine Finset.sum_le_sum fun g _ => ?_
    rw [abs_mul, toReal_absolute]
    exact mul_le_of_le_one_right (abs_nonneg _) (hcov.1 g)
  have hGa := abs_le.mp hG
  have h1 := add_le_addUp (sumUp fun g : Fin n => absolute ((G.get g).get j)) (s.get j)
  have h2 := subDown_le_sub (cx.get j)
    (addUp (sumUp fun g : Fin n => absolute ((G.get g).get j)) (s.get j))
  have h3 := add_le_addUp (cx.get j)
    (addUp (sumUp fun g : Fin n => absolute ((G.get g).get j)) (s.get j))
  constructor <;> linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verify_children_cover (o : SetBasedNet.VerifyOptions 𝕋)
    {enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k)} {f : Vec ℝ n → Vec ℝ k}
    (hE : SetBasedNet.EnclosesSharing enclose f) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (x r : Vector 𝕋 n) (c : ℕ) (Y : Zonotope (Vec 𝕋 k)) (excl : List Bool) {z : Vec ℝ n}
    {β γ : ℕ → ℝ} (hβ : ∀ g, |β g| ≤ 1)
    (hz : ∀ j : Fin n, z j = toReal (x.get j) + toReal (r.get j) * β j) (hnY : n ≤ Y.h)
    (hγ : ∀ g, |γ g| ≤ 1) (hγβ : ∀ g < n, γ g = β g) (hY : Y.ContainsAt (fun g => γ g.1) (f z))
    {p : Fin P} (hp : excl.getD p.val true = false)
    (hbad : ∀ i, ∑ j, toReal (A p i j) * f z j - toReal (b p i) ≤
      toReal o.margin) : -- --- CONCL ---
    ∃ xc rc, some (xc, rc, c) ∈ SetBasedNet.step_children o enclose A b x r c Y excl ∧
      ∀ j, |z j - toReal (xc.get j)| ≤ toReal (rc.get j) := by -- --- PROOF ---
  classical
  unfold SetBasedNet.step_children
  simp only [SetBasedNet.aux_nearest, Bool.false_eq_true, if_false]
  -- the split factors, the cuts and the open polytopes
  have htop : ∀ g ∈ (if (decide (1 < o.pieces) && decide (0 < o.dims)) = true then
      SetBasedNet.step_top o Y x r else []), 1 < o.pieces := fun g hg => by
    split_ifs at hg with hs
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.1
    · simp at hg
  generalize (if (decide (1 < o.pieces) && decide (0 < o.dims)) = true then
      SetBasedNet.step_top o Y x r else []) = top at htop ⊢
  have hcl : (List.map (fun i => addUp (neg one) (mulUp (SetBasedNet.step_nat (i + 1))
      (divUp (SetBasedNet.step_nat 2) (SetBasedNet.step_nat o.pieces)))) (List.range (o.pieces - 1))
      : List 𝕋).length = o.pieces - 1 := by simp
  generalize (List.map (fun i => addUp (neg one) (mulUp (SetBasedNet.step_nat (i + 1))
      (divUp (SetBasedNet.step_nat 2) (SetBasedNet.step_nat o.pieces)))) (List.range (o.pieces - 1))
      : List 𝕋) = cuts at hcl ⊢
  have hpm : p ∈ List.filter (fun p : Fin P => !excl.getD p.val true) (List.finRange P) :=
    List.mem_filter.mpr ⟨List.mem_finRange p, by simpa [List.getD_eq_getElem?_getD] using hp⟩
  generalize List.filter (fun p : Fin P => !excl.getD p.val true) (List.finRange P) = members
    at hpm ⊢
  -- each split factor in the first piece whose upper cut is above it
  have hex : ∀ g : Fin n, ∃ i, i = o.pieces - 1 ∨ β g ≤ toReal (cuts.getD i zero) :=
    fun _ => ⟨o.pieces - 1, Or.inl rfl⟩
  let choose : Fin n → ℕ := fun g => Nat.find (hex g)
  have hle : ∀ g, choose g ≤ o.pieces - 1 := fun g => Nat.find_min' _ (Or.inl rfl)
  have hup : ∀ g ∈ top, choose g + 1 ≠ cuts.length + 1 →
      β g ≤ toReal (cuts.getD (choose g) zero) := fun g _ hne => by
    rcases Nat.find_spec (hex g) with h | h
    · exact absurd (by simp only [choose]; omega) hne
    · exact h
  -- and above the cut below it, by the choice of the least
  have hlow : ∀ g ∈ top, choose g ≠ 0 → toReal (cuts.getD (choose g - 1) zero) ≤ β g :=
    fun g _ h0 => by
    have := Nat.find_min (hex g) (m := choose g - 1) (by simp only [choose] at h0 ⊢; omega)
    exact (not_le.mp (not_or.mp this).2).le
  -- that combination is one of the children
  obtain ⟨h, hh, hdig⟩ := SetBasedNet.aux_digits o.pieces (top.map choose) fun a ha => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    have := htop g hg
    have := hle g
    omega
  rw [List.length_map] at hh hdig
  have hval := SetBasedNet.aux_pieces Y.h hnY cuts top choose β hlow hup
  rw [← hdig] at hval
  rcases hP : SetBasedNet.step_pieceRows Y.h cuts top
    (SetBasedNet.step_digits o.pieces top.length h) with ⟨C, d⟩
  rw [hP] at hval
  have hS0 : SetBasedNet.aux_Stale n C := by
    have := SetBasedNet.aux_piecesStale Y.h hnY cuts top
      (SetBasedNet.step_digits o.pieces top.length h)
    rwa [hP] at this
  -- the refinement keeps `z`
  set Gx0 : Vector (Vector 𝕋 n) n :=
    Vector.ofFn fun g => Vector.ofFn fun j => if g = j then r.get g else zero with hGx0
  have hcov0 : SetBasedNet.aux_Covers z x Gx0 (Vector.ofFn fun _ => zero) β := by
    refine ⟨hβ, fun j => ?_⟩
    simp only [hGx0, SetBasedNet.aux_get_ofFn, toReal_zero]
    rw [hz j]
    have : ∑ g : Fin n, toReal (if g = j then r.get g else zero) * β g =
        toReal (r.get j) * β j := by
      rw [Finset.sum_eq_single j (fun g _ hg => by rw [if_neg hg, toReal_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ j) h), if_pos rfl]
    rw [this]
    simp
  obtain ⟨hemp, β', hcov⟩ := SetBasedNet.aux_refine o hE A b members hpm hbad o.refineIter 1 x _ _
    C d Y β γ hcov0 hval hS0 hnY hγ hγβ hY
  rcases hR : SetBasedNet.step_refine o enclose A b members o.refineIter 1 x Gx0
    (Vector.ofFn fun _ => zero) C d Y with ⟨cx, G, s, empty⟩
  rw [hR] at hemp hcov
  simp only at hemp
  subst hemp
  have hrad := SetBasedNet.aux_radius hcov
  -- its box holds `z`
  let rad : Vector 𝕋 n :=
    Vector.ofFn fun j => addUp (sumUp fun g : Fin n => absolute ((G.get g).get j)) (s.get j)
  let L : Vector 𝕋 n := Vector.ofFn fun j => subDown (cx.get j) (rad.get j)
  let U : Vector 𝕋 n := Vector.ofFn fun j => addUp (cx.get j) (rad.get j)
  have hb := SetBasedNet.aux_box L U
  have hLU : ∀ j, toReal (L.get j) ≤ z j ∧ z j ≤ toReal (U.get j) := fun j => by
    simp only [L, U, rad, SetBasedNet.aux_get_ofFn]
    exact hrad j
  refine ⟨(SetBasedNet.step_box L U).1, (SetBasedNet.step_box L U).2,
    List.mem_map.mpr ⟨h, List.mem_range.mpr hh, ?_⟩, fun j => ?_⟩
  · simp only [hP, hR]
    rw [if_neg]
    simp only [Bool.false_or, List.any_eq_true, List.mem_finRange, true_and, not_exists,
      SetBasedNet.aux_get_ofFn]
    intro j hlt
    have := toReal_lt_of_ltStrict hlt
    linarith [(hrad j).1, (hrad j).2]
  · rw [abs_le]
    constructor <;> linarith [(hLU j).1, (hLU j).2, (hb j).1, (hb j).2]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
