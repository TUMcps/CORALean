module

public import CORALean.NN.Operations.VerifyFloat
public import CORALean.NN.Theorems.ZonotopeContainsAtOfRadii
public import CORALean.NN.Theorems.SetBasedNetCenterBoxHolds
public import CORALean.NN.Theorems.SetBasedNetErrorBoundLe
public import CORALean.NN.Theorems.VerifyOptionsCutKeepsHalfspace
public import CORALean.ContSet.ConZonotope.Float.Theorems.FourierMotzkinPassesOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# The children of an open set hold its points the network sends into a polytope

[1, Props. 2 and 3], as `SetBasedNet.verify` runs them on an open set `(x, r)` of case `c` with
output `Y` (`step_children`), lose no input `z` whose output lies in a polytope `p` the check left
open. The rows of `p` hold at `f z`'s output weights, raised by the error box and the rounding of
`A_k G_y`; one combination of pieces (`step_digits`) holds `z`'s weights; each pass keeps `z`
(`fourierMotzkinPasses_outer`), the rescaling's rounding in the error radii and the offsets.

A form's value is at most the cut above the first piece where that is so, and above the cut below
it; `z` is on one side of a split neuron, whose row holds and which the child remembers.

## Inputs
* `o` – the options
* `enclose` – the network's output zonotope of an input zonotope
* `f` – the real network
* `H` – which inputs are on a side of a neuron
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `gens` – the input dimensions with a generator
* `splits` – the splits, of any kind
* `rows` – further rows over the factors
* `sideRow` – the row of a side of a neuron
* `x` – the center of the set
* `r` – its radii
* `c` – its case
* `σ` – the sides it remembers
* `Y` – the set's output zonotope
* `excl` – the polytopes the check excluded
* `z` – an input of the set
* `β` – its weights in the set
* `γ` – its output's weights in `Y`
* `p` – a polytope of case `c`

## Hypotheses
* `hE` – `enclose` encloses `f` on the sides it is given, sharing the input's weights
* `hσ` – `z` is on the sides of the set
* `hH` – `z` is on one side of every neuron
* `hβ` – `β` lies in `[-1, 1]`
* `hz` – `z` is the point of the set at `β`
* `hnY` – `Y` has the input factors first
* `hγ` – `γ` lies in `[-1, 1]`
* `hγβ` – `γ` extends `β`
* `hY` – `f z` is `Y`'s point at `γ`
* `hrows` – the further rows hold at `γ`
* `hside` – so does the row of each side of a split neuron that `z` is on
* `hp` – the check left `p` open
* `hbad` – `f z` lies in `p`, up to the margin

## Conclusion
* a child `(xc, rc, c, σ')` of the set holds `z`, and `z` is on its sides

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a vector built entry by entry. -/
private theorem SetBasedNet.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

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

/-- A point of `Y` at `γ`, its row `a y - bb` at most `mg`: the row's weights `dotUp a G_g` meet
the offset of [1, Prop. 3], raised by the error box and the rounding of the weights. -/
private theorem SetBasedNet.aux_rowA (Y : Zonotope (Vec 𝕋 k)) (a : Vec 𝕋 k) (bb mg : 𝕋)
    {γ : Fin Y.h → ℝ} {y : Vec ℝ k} (hY : Y.ContainsAt γ y)
    (hrow : ∑ j, toReal (a j) * y j - toReal bb ≤ toReal mg) : -- --- CONCL ---
    ∑ g, toReal (dotUp a (Y.G g)) * γ g ≤ toReal (addUp (addUp (addUp (subUp bb (dotDown a Y.c)) mg)
      (SetBasedNet.errorBound Y.I_error a))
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
  have hE := SetBasedNet.errorBound_le Y.I_error a he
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
    (SetBasedNet.errorBound Y.I_error a)
  have h4 := add_le_addUp (addUp (addUp (subUp bb (dotDown a Y.c)) mg)
    (SetBasedNet.errorBound Y.I_error a))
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
    toReal ((SetBasedNet.least xs).getD zero) ≤ toReal x := by -- --- PROOF ---
  have key : ∀ F : Option 𝕋 → 𝕋 → Option 𝕋, (∀ x, F none x = some x) →
      (∀ a x, F (some a) x = some (minimum a x)) →
      toReal ((xs.foldl F none).getD zero) ≤ toReal x := fun F h₀ h₁ => by
    obtain ⟨v, hv, hle⟩ := (SetBasedNet.aux_foldLeast F h₀ h₁ xs none).1 x hx
    rw [hv]
    exact hle
  unfold SetBasedNet.least
  exact key _ (by intro _; rfl) (by intro _ _; rfl)

/-- `step_largest` is at least each value. -/
private theorem SetBasedNet.aux_largest {xs : List 𝕋} {x : 𝕋} (hx : x ∈ xs) : -- --- CONCL ---
    toReal x ≤ toReal ((SetBasedNet.largest xs).getD zero) := by -- --- PROOF ---
  have key : ∀ F : Option 𝕋 → 𝕋 → Option 𝕋, (∀ x, F none x = some x) →
      (∀ a x, F (some a) x = some (maximum x a)) →
      toReal x ≤ toReal ((xs.foldl F none).getD zero) := fun F h₀ h₁ => by
    obtain ⟨v, hv, hle⟩ := (SetBasedNet.aux_foldLargest F h₀ h₁ xs none).1 x hx
    rw [hv]
    exact hle
  unfold SetBasedNet.largest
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
    (hC : ∀ i < C.size, ∑ g ∈ Finset.range Y.h, toReal ((C.getD i #[]).getD g zero) * γ g ≤
      toReal (d.getD i zero)) : -- --- CONCL ---
    ∃ bl bu, SetBasedNet.step_bounds o A b Y C d members = some (bl, bu) ∧
      ∀ g : Fin Y.h, toReal (bl.get g) ≤ γ g ∧ γ g ≤ toReal (bu.get g) := by -- --- PROOF ---
  -- the rows of `p` hold at `γ`: its unsafe outputs, then the child's rows
  have hrows : ∀ i, ∑ g, toReal ((SetBasedNet.step_polyRows o A b Y C d p).1 i g) * γ g ≤
      toReal ((SetBasedNet.step_polyRows o A b Y C d p).2 i) := by
    intro i
    simp only [SetBasedNet.step_polyRows]
    by_cases hi : i.val < K
    · -- a row of the polytope
      have hs : i.val < (Array.ofFn fun r : Fin K => Array.ofFn fun g : Fin Y.h =>
          dotUp (A p r) (Y.G g)).size := by simpa using hi
      have hs' : i.val < (Array.ofFn fun r : Fin K =>
          addUp (addUp (addUp (subUp (b p r) (dotDown (A p r) Y.c)) o.margin)
            (SetBasedNet.errorBound Y.I_error (A p r)))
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
            (SetBasedNet.errorBound Y.I_error (A p r)))
            (sumUp fun g : Fin Y.h =>
              subUp (dotUp (A p r) (Y.G g)) (dotDown (A p r) (Y.G g)))).size ≤
          i.val := by simpa using hK
      rw [SetBasedNet.aux_getD_append_right _ _ _ _ hs']
      simp only [SetBasedNet.aux_getD_append_right _ _ _ _ hs, Array.size_ofFn]
      have := hC _ hiC
      rw [Finset.sum_range (fun g => toReal ((C.getD (i.val - K) #[]).getD g zero) * γ g)] at this
      exact this
  -- so `p`'s factor box holds `γ`, and is not crossed
  have hmem := ConZonotope.fourierMotzkinPasses_outer o.cut_keepsHalfspace _ _ o.passes
    (fun g => hγ g.1) hrows
  set J := ConZonotope.fourierMotzkinPasses o.cut (SetBasedNet.step_polyRows o A b Y C d p).1
    (SetBasedNet.step_polyRows o A b Y C d p).2 o.passes with hJdef
  have hJ : SetBasedNet.step_polyBox o A b Y C d p =
      some (Vector.ofFn J.inf, Vector.ofFn J.sup) := by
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

/-- The rows `C β ≤ d` of a child hold at the weights `β` of `N` factors. -/
private def SetBasedNet.aux_Valid (N : ℕ) (C : Array (Array 𝕋)) (d : Array 𝕋) (β : ℕ → ℝ) :
    Prop :=
  C.size = d.size ∧ ∀ i < C.size,
    ∑ g ∈ Finset.range N, toReal ((C.getD i #[]).getD g zero) * β g ≤ toReal (d.getD i zero)

/-- The rows have no weight on the factors from `n` on. -/
private def SetBasedNet.aux_Stale (n : ℕ) (C : Array (Array 𝕋)) : Prop :=
  ∀ i g, n ≤ g → toReal ((C.getD i #[]).getD g zero) = 0

/-- Rows on the first `n` factors hold at more factors whose weights extend these. -/
private theorem SetBasedNet.aux_validExtend {C : Array (Array 𝕋)} {d : Array 𝕋} {β γ : ℕ → ℝ}
    {N : ℕ} (hV : SetBasedNet.aux_Valid n C d β) (hS : SetBasedNet.aux_Stale n C) (hn : n ≤ N)
    (hγβ : ∀ g < n, γ g = β g) : -- --- CONCL ---
    SetBasedNet.aux_Valid N C d γ := by -- --- PROOF ---
  refine ⟨hV.1, fun i hi => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range m) fun g _ => by
    rw [hS i (n + g) (Nat.le_add_right _ _), zero_mul], add_zero]
  rw [Finset.sum_congr rfl fun g hg => by rw [hγβ g (Finset.mem_range.mp hg)]]
  exact hV.2 i hi

/-- `z` is the input set `(cx, Gx)` at the weights `β` in `[-1, 1]`, up to the error radii `s`. -/
private def SetBasedNet.aux_Covers {q : ℕ} (z : Vec ℝ n) (cx : Vector 𝕋 n)
    (Gx : Vector (Vector 𝕋 n) q)
    (s : Vector 𝕋 n) (β : ℕ → ℝ) : Prop :=
  (∀ g, |β g| ≤ 1) ∧ ∀ j : Fin n,
    |z j - (toReal (cx.get j) + ∑ g : Fin q, toReal ((Gx.get g).get j) * β g)| ≤ toReal (s.get j)

/-- The input set rescaled to `β = β_c + β_r β'`, its rounding added to the error radii, holds `z`
at `β'`. -/
private theorem SetBasedNet.aux_rescaleSet {q : ℕ} {z : Vec ℝ n} {cx : Vector 𝕋 n}
    {Gx : Vector (Vector 𝕋 n) q} {s : Vector 𝕋 n} {β β' : ℕ → ℝ} (bcv brv : ℕ → 𝕋)
    (hcov : SetBasedNet.aux_Covers z cx Gx s β) (hβ' : ∀ g, |β' g| ≤ 1)
    (hres : ∀ g < q, β g = toReal (bcv g) + toReal (brv g) * β' g) (cx' : Vector 𝕋 n)
    (Gx' : Vector (Vector 𝕋 n) q) (s' : Vector 𝕋 n)
    (hcx : ∀ j, cx'.get j =
      addUp (cx.get j) (sumUp fun g : Fin q => mulUp (bcv g.val) ((Gx.get g).get j)))
    (hGx : ∀ g j, (Gx'.get g).get j = mulUp ((Gx.get g).get j) (brv g.val))
    (hs : ∀ j, s'.get j = addUp (addUp (s.get j) (subUp (cx'.get j) (addDown (cx.get j)
        (sumDown fun g : Fin q => mulDown (bcv g.val) ((Gx.get g).get j)))))
      (sumUp fun g : Fin q => subUp (mulUp ((Gx.get g).get j) (brv g.val))
        (mulDown ((Gx.get g).get j) (brv g.val)))) : -- --- CONCL ---
    SetBasedNet.aux_Covers z cx' Gx' s' β' := by -- --- PROOF ---
  refine ⟨hβ', fun j => ?_⟩
  have hzj := abs_le.mp (hcov.2 j)
  set lo := addDown (cx.get j) (sumDown fun g : Fin q => mulDown (bcv g.val) ((Gx.get g).get j))
  set gap := sumUp fun g : Fin q => subUp (mulUp ((Gx.get g).get j) (brv g.val))
    (mulDown ((Gx.get g).get j) (brv g.val))
  -- the old weights, split at the new ones
  have hsplit : ∑ g : Fin q, toReal ((Gx.get g).get j) * β g =
      ∑ g : Fin q, toReal (bcv g) * toReal ((Gx.get g).get j) +
        ∑ g : Fin q, toReal ((Gx.get g).get j) * toReal (brv g) * β' g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hres g g.2]
    ring
  -- the center rounded up and down
  have hU : toReal (cx.get j) + ∑ g : Fin q, toReal (bcv g) * toReal ((Gx.get g).get j) ≤
      toReal (cx'.get j) := by
    rw [hcx j]
    refine le_trans ?_ (add_le_addUp _ _)
    exact add_le_add le_rfl ((Finset.sum_le_sum fun g _ => mul_le_mulUp _ _).trans
      (sum_le_sumUp _))
  have hL : toReal lo ≤
      toReal (cx.get j) + ∑ g : Fin q, toReal (bcv g) * toReal ((Gx.get g).get j) :=
    (addDown_le_add _ _).trans (add_le_add le_rfl ((sumDown_le_sum _).trans
      (Finset.sum_le_sum fun g _ => mulDown_le_mul _ _)))
  -- the generators rounded up, each within its gap
  have hG : |∑ g : Fin q, toReal ((Gx.get g).get j) * toReal (brv g) * β' g -
      ∑ g : Fin q, toReal ((Gx'.get g).get j) * β' g| ≤ toReal gap := by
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

/-- The rows rescaled to `γ = β_c + β_r β'` over `N` factors, their rounding added to the offsets
and the columns from `n` on moved there, hold at `β'` on the first `n`. -/
private theorem SetBasedNet.aux_rescaleRow (row : Array 𝕋) (e : 𝕋) {N : ℕ} {γ β' : ℕ → ℝ}
    (bcv brv : ℕ → 𝕋) (hN : n ≤ N)
    (hrow : ∑ g ∈ Finset.range N, toReal (row.getD g zero) * γ g ≤ toReal e)
    (hβ' : ∀ g, |β' g| ≤ 1)
    (hres : ∀ g < N, γ g = toReal (bcv g) + toReal (brv g) * β' g) {off : 𝕋}
    (hoff : toReal (addUp
      (subUp e (sumDown fun g : Fin N => mulDown (row.getD g.val zero) (bcv g.val)))
      (sumUp fun g : Fin N => subUp (mulUp (row.getD g.val zero) (brv g.val))
        (mulDown (row.getD g.val zero) (brv g.val)))) +
      ∑ g ∈ Finset.range (N - n),
        |toReal ((row.mapIdx fun g v => mulUp v (brv g)).getD (n + g) zero)| ≤
      toReal off) : -- --- CONCL ---
    ∑ g ∈ Finset.range n, toReal (((row.mapIdx fun g v => mulUp v (brv g)).mapIdx
      fun g v => if g < n then v else zero).getD g zero) * β' g ≤ toReal off := by -- --- PROOF ---
  set r : ℕ → ℝ := fun g => toReal (row.getD g zero) with hr
  set gap : ℕ → 𝕋 := fun g => subUp (mulUp (row.getD g zero) (brv g))
    (mulDown (row.getD g zero) (brv g)) with hgap
  set w : ℕ → ℝ := fun g => toReal ((row.mapIdx fun g v => mulUp v (brv g)).getD g zero) with hw
  -- a rescaled entry is within its gap above the exact one
  have hent : ∀ g, r g * toReal (brv g) ≤ w g + toReal (gap g) ∧
      w g ≤ r g * toReal (brv g) + toReal (gap g) ∧ r g * toReal (brv g) ≤ w g := by
    intro g
    have hu := mul_le_mulUp (row.getD g zero) (brv g)
    have hd := mulDown_le_mul (row.getD g zero) (brv g)
    have hs := sub_le_subUp (mulUp (row.getD g zero) (brv g)) (mulDown (row.getD g zero) (brv g))
    simp only [hr, hw, hgap, SetBasedNet.aux_getD_mapIdx]
    by_cases h : g < row.size
    · have hg : row.getD g zero = row[g] := by simp [Array.getD_eq_getD_getElem?, h]
      rw [dif_pos h, ← hg]
      exact ⟨by linarith, by linarith, hu⟩
    · have h0 : row.getD g zero = zero := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (not_lt.mp h)]
        rfl
      rw [dif_neg h, h0, toReal_zero, zero_mul]
      rw [h0] at hu hd hs
      exact ⟨by linarith, by linarith, le_rfl⟩
  -- the kept columns at most the exact ones, their gaps apart
  set kept : ℕ → ℝ := fun g => toReal (((row.mapIdx fun g v => mulUp v (brv g)).mapIdx
    fun g v => if g < n then v else zero).getD g zero) with hkept
  have hkeep : ∑ g ∈ Finset.range n, kept g * β' g ≤
      ∑ g ∈ Finset.range n, (r g * toReal (brv g) * β' g + toReal (gap g)) := by
    refine Finset.sum_le_sum fun g hg => ?_
    have h1 : kept g = w g := by
      simp only [hkept, hw, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
      by_cases h : g < row.size <;> simp [h, Finset.mem_range.mp hg]
    rw [h1]
    have hb := abs_le.mp (hβ' g)
    obtain ⟨-, h2, h3⟩ := hent g
    nlinarith
  -- the dropped columns at least minus their absolute values and gaps
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hdrop : -∑ g ∈ Finset.range m, |w (n + g)| ≤ ∑ g ∈ Finset.range m,
      (r (n + g) * toReal (brv (n + g)) * β' (n + g) + toReal (gap (n + g))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    have hb := abs_le.mp (hβ' (n + g))
    obtain ⟨h1, h2, h3⟩ := hent (n + g)
    have habs : |r (n + g) * toReal (brv (n + g))| ≤ |w (n + g)| + toReal (gap (n + g)) := by
      have h4 := abs_le.mp (le_refl |w (n + g)|)
      rw [abs_le]
      constructor <;> linarith
    have h5 : |r (n + g) * toReal (brv (n + g)) * β' (n + g)| ≤
        |r (n + g) * toReal (brv (n + g))| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hβ' (n + g))
    linarith [neg_abs_le (r (n + g) * toReal (brv (n + g)) * β' (n + g))]
  -- all of them are the old row less the center's part
  have hall : ∑ g ∈ Finset.range (n + m), r g * toReal (brv g) * β' g =
      ∑ g ∈ Finset.range (n + m), r g * γ g -
        ∑ g ∈ Finset.range (n + m), r g * toReal (bcv g) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [hres g (Finset.mem_range.mp hg)]
    ring
  -- the sums as computed bound the exact ones
  set low : 𝕋 := sumDown fun g : Fin (n + m) => mulDown (row.getD g.val zero) (bcv g.val)
  have hdn : toReal low ≤
      ∑ g ∈ Finset.range (n + m), r g * toReal (bcv g) := by
    rw [Finset.sum_range]
    exact (sumDown_le_sum _).trans (Finset.sum_le_sum fun g _ => mulDown_le_mul _ _)
  have hup : ∑ g ∈ Finset.range (n + m), toReal (gap g) ≤
      toReal (sumUp fun g : Fin (n + m) => gap g.val) := by
    rw [Finset.sum_range]
    exact sum_le_sumUp _
  -- the offset pays for all of it
  have h1 := sub_le_subUp e low
  have h2 := add_le_addUp (subUp e low)
    (sumUp fun g : Fin (n + m) => gap g.val)
  rw [Nat.add_sub_cancel_left] at hoff
  have h3 := Finset.sum_range_add (fun g => r g * toReal (brv g) * β' g) n m
  have h4 := Finset.sum_range_add (fun g => toReal (gap g)) n m
  rw [Finset.sum_add_distrib] at hkeep hdrop
  linarith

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
private theorem SetBasedNet.aux_rescale (o : SetBasedNet.VerifyOptions 𝕋) {q : ℕ}
    {z : Vec ℝ n} {cx : Vector 𝕋 n} {Gx : Vector (Vector 𝕋 n) q} {s : Vector 𝕋 n}
    {C : Array (Array 𝕋)} {d : Array 𝕋} {Y : Zonotope (Vec 𝕋 k)} {bl bu : Vector 𝕋 Y.h}
    {β γ : ℕ → ℝ} (hcov : SetBasedNet.aux_Covers z cx Gx s β)
    (hV : SetBasedNet.aux_Valid Y.h C d γ) (hnY : q ≤ Y.h) (hγβ : ∀ g < q, γ g = β g)
    (hbb : ∀ g : Fin Y.h, toReal (bl.get g) ≤ γ g ∧ γ g ≤ toReal (bu.get g)) : -- --- CONCL ---
    ∃ β', SetBasedNet.aux_Covers z (SetBasedNet.step_rescale o cx Gx s C d Y bl bu).1
        (SetBasedNet.step_rescale o cx Gx s C d Y bl bu).2.1
        (SetBasedNet.step_rescale o cx Gx s C d Y bl bu).2.2.1 β' ∧
      SetBasedNet.aux_Valid q (SetBasedNet.step_rescale o cx Gx s C d Y bl bu).2.2.2.1
        (SetBasedNet.step_rescale o cx Gx s C d Y bl bu).2.2.2.2.1 β' := by -- --- PROOF ---
  -- the factor box's center and radii hold it
  have hbox := SetBasedNet.centerBox_holds bl bu
  unfold SetBasedNet.step_rescale
  rcases hb : SetBasedNet.centerBox bl bu with ⟨bc, br⟩
  rw [hb] at hbox
  dsimp only at hbox ⊢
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
  have hall : ∀ g < Y.h, γ g = toReal (if h : g < Y.h then bc.get ⟨g, h⟩ else zero) +
      toReal (if h : g < Y.h then br.get ⟨g, h⟩ else zero) * β' g := fun g hg => by
    simp only [β', dif_pos hg]
    exact (hσ ⟨g, hg⟩).2
  have hres : ∀ g < q, β g = toReal (if h : g < Y.h then bc.get ⟨g, h⟩ else zero) +
      toReal (if h : g < Y.h then br.get ⟨g, h⟩ else zero) * β' g := fun g hg => by
    rw [← hγβ g hg]
    exact hall g (lt_of_lt_of_le hg hnY)
  -- the input set rescaled
  refine ⟨β', SetBasedNet.aux_rescaleSet _ _ hcov hβ' hres _ _ _
    (fun j => SetBasedNet.aux_get_ofFn _ _) (fun g j => ?_) (fun j => SetBasedNet.aux_get_ofFn _ _),
    ?_⟩
  · rw [SetBasedNet.aux_get_ofFn]
    simp [Vector.get]
  -- the rows, raised by the dropped factors, row by row
  refine ⟨by split_ifs <;> simp [hV.1], fun i hi => ?_⟩
  simp only [Array.size_map] at hi
  have hid : i < d.size := hV.1 ▸ hi
  rw [SetBasedNet.aux_getD_map _ _ (by simpa using hi) #[], SetBasedNet.aux_getD_map _ _ hi #[]]
  have hrow := hV.2 i hi
  by_cases hpj : q < Y.h
  · -- with factors past the input's, which the offset pays for
    rw [if_pos hpj, SetBasedNet.aux_getD_zipMap _ _ _ (by simpa using hi) (by simp; omega) #[] zero,
      SetBasedNet.aux_getD_zipMap _ _ _ hi hid #[] zero, SetBasedNet.aux_getD_map _ _ hi #[]]
    generalize C.getD i #[] = row at hrow ⊢
    generalize d.getD i zero = e at hrow ⊢
    refine SetBasedNet.aux_rescaleRow row e _ _ hnY hrow hβ' hall ?_
    refine le_trans (add_le_add le_rfl ?_) (add_le_addUp _ _)
    rw [Finset.sum_range]
    refine le_trans (Finset.sum_le_sum fun g _ => ?_) (sum_le_sumUp _)
    rw [toReal_absolute]
  · rw [if_neg hpj, SetBasedNet.aux_getD_zipMap _ _ _ hi hid #[] zero]
    generalize C.getD i #[] = row at hrow ⊢
    generalize d.getD i zero = e at hrow ⊢
    refine SetBasedNet.aux_rescaleRow row e _ _ hnY hrow hβ' hall ?_
    rw [Nat.sub_eq_zero_of_le (not_lt.mp hpj)]
    simp

/-- A pass leaves rows with no weight on the factors from `n` on. -/
private theorem SetBasedNet.aux_rescaleStale (o : SetBasedNet.VerifyOptions 𝕋) {q : ℕ}
    (cx : Vector 𝕋 n) (Gx : Vector (Vector 𝕋 n) q) (s : Vector 𝕋 n) (C : Array (Array 𝕋))
    (d : Array 𝕋) (Y : Zonotope (Vec 𝕋 k)) (bl bu : Vector 𝕋 Y.h) : -- --- CONCL ---
    SetBasedNet.aux_Stale q
      (SetBasedNet.step_rescale o cx Gx s C d Y bl bu).2.2.2.1 := by -- --- PROOF ---
  unfold SetBasedNet.step_rescale
  exact SetBasedNet.aux_staleProj _ _

/-- A zero row over `N` factors. -/
private theorem SetBasedNet.aux_emptyRow (N : ℕ) (β : ℕ → ℝ) :
    ∑ g ∈ Finset.range N, toReal ((#[] : Array 𝕋).getD g zero) * β g = 0 :=
  Finset.sum_eq_zero fun g _ => by simp [Array.getD_eq_getD_getElem?, toReal_zero]

/-- The row negated is the negative of the row's value. -/
private theorem SetBasedNet.aux_negRow (row : Array 𝕋) (N : ℕ) (β : ℕ → ℝ) : -- --- CONCL ---
    ∑ g ∈ Finset.range N, toReal ((row.map neg).getD g zero) * β g =
      -∑ g ∈ Finset.range N, toReal (row.getD g zero) * β g := by -- --- PROOF ---
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  rcases row[g]? with _ | v
  · simp [toReal_zero]
  · simp [toReal_neg]

/-- A list zipped with its image. -/
private theorem SetBasedNet.aux_zipMap {α β : Type} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map fun a => (a, f a) := by
  induction l <;> simp_all

/-- The rows of the pieces that `choose` picks hold at `β` when each form lies in its piece and the
rows of each neuron's side do. -/
private theorem SetBasedNet.aux_pieces (m N : ℕ) (splits : List (SetBasedNet.Split 𝕋))
    (sideRow : SetBasedNet.Side → Array 𝕋 × 𝕋) (choose : SetBasedNet.Split 𝕋 → ℕ) (β : ℕ → ℝ)
    (hlow : ∀ row cuts, choose (.form row cuts) ≠ 0 →
      toReal (cuts.getD (choose (.form row cuts) - 1) zero) ≤
        ∑ g ∈ Finset.range N, toReal (row.getD g zero) * β g)
    (hup : ∀ row cuts, choose (.form row cuts) + 1 ≠ m →
      ∑ g ∈ Finset.range N, toReal (row.getD g zero) * β g ≤
        toReal (cuts.getD (choose (.form row cuts)) zero))
    (hge : ∀ l i, .neuron l i ∈ splits → choose (.neuron l i) ≠ 0 →
      SetBasedNet.RowsHoldAt [sideRow (l, i, true)] N β)
    (hle : ∀ l i, .neuron l i ∈ splits → choose (.neuron l i) = 0 ∧ m ≠ 1 →
      SetBasedNet.RowsHoldAt [sideRow (l, i, false)] N β) : -- --- CONCL ---
    SetBasedNet.RowsHoldAt (SetBasedNet.step_pieceRows m
      (splits.map fun S => (S, SetBasedNet.step_sides sideRow S)) (splits.map choose)) N
      β := by -- --- PROOF ---
  intro R hR
  unfold SetBasedNet.step_pieceRows at hR
  rw [List.zip_map'] at hR
  obtain ⟨T, hT, hR⟩ := List.mem_flatMap.mp hR
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
  cases S with
  | form row cuts =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · -- the lower row, or none
      split_ifs with h0
      · rw [SetBasedNet.aux_emptyRow, toReal_zero]
      · rw [SetBasedNet.aux_negRow, toReal_neg]
        exact neg_le_neg (hlow row cuts h0)
    · -- the upper row, or none
      split_ifs with h0
      · rw [SetBasedNet.aux_emptyRow, toReal_zero]
      · exact hup row cuts h0
  | neuron l i =>
    simp only [SetBasedNet.step_sides, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · -- the row of the side at least zero, or none
      split_ifs with h0
      · rw [SetBasedNet.aux_emptyRow, toReal_zero]
      · exact hge l i hS h0 _ (List.mem_singleton_self _)
    · -- of the side at most zero, or none
      split_ifs with h0
      · exact hle l i hS h0 _ (List.mem_singleton_self _)
      · rw [SetBasedNet.aux_emptyRow, toReal_zero]

/-- Rows as the arrays of their coefficients and offsets. -/
private theorem SetBasedNet.aux_validOfHold {rows : List (Array 𝕋 × 𝕋)} {N : ℕ} {β : ℕ → ℝ}
    (h : SetBasedNet.RowsHoldAt rows N β) :
    SetBasedNet.aux_Valid N (rows.map (·.1)).toArray (rows.map (·.2)).toArray β := by
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [List.size_toArray, List.length_map] at hi
  have := h _ (List.getElem_mem hi)
  simpa [Array.getD_eq_getD_getElem?, hi] using this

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
    {D : Vec ℝ n → Prop} (hE : SetBasedNet.EnclosesSharing D enclose f) (A : Fin P → Mat 𝕋 K k)
    (b : Fin P → Vec 𝕋 K)
    (members : List (Fin P)) {q : ℕ} {p : Fin P} (hp : p ∈ members) {z : Vec ℝ n} (hD : D z)
    (hrow : ∀ r, ∑ j, toReal (A p r j) * f z j - toReal (b p r) ≤
      toReal o.margin) : -- --- CONCL ---
    ∀ fuel it cx (Gx : Vector (Vector 𝕋 n) q) s C d (Y : Zonotope (Vec 𝕋 k)) (β γ : ℕ → ℝ),
      SetBasedNet.aux_Covers z cx Gx s β → SetBasedNet.aux_Valid Y.h C d γ →
      q ≤ Y.h → (∀ g, |γ g| ≤ 1) → (∀ g < q, γ g = β g) →
      Y.ContainsAt (fun g => γ g.1) (f z) →
      (SetBasedNet.step_refine o enclose A b members fuel it cx Gx s C d Y).2.2.2 = false ∧
        ∃ β', SetBasedNet.aux_Covers z (SetBasedNet.step_refine o enclose A b members fuel it cx Gx
          s C d Y).1 (SetBasedNet.step_refine o enclose A b members fuel it cx Gx s C d Y).2.1
          (SetBasedNet.step_refine o enclose A b members fuel it cx Gx s C d Y).2.2.1
          β' := by -- --- PROOF ---
  intro fuel
  induction fuel with
  | zero =>
    intro it cx Gx s C d Y β γ hcov _ _ _ _ _
    exact ⟨rfl, β, hcov⟩
  | succ fuel ih =>
    intro it cx Gx s C d Y β γ hcov hV hnY hγ hγβ hY
    rw [SetBasedNet.step_refine]
    by_cases hit : o.refineIter ≤ it
    · rw [if_pos hit]
      exact ⟨rfl, β, hcov⟩
    rw [if_neg hit]
    -- the factor box of the child holds its output weights
    obtain ⟨bl, bu, hbd, hbb⟩ := SetBasedNet.aux_bounds o A b Y C d members hp hγ hY hrow
      hV.2
    simp only [hbd]
    -- the pass keeps `z`
    obtain ⟨β', hcov', hV'⟩ := SetBasedNet.aux_rescale o hcov hV hnY hγβ hbb
    have hS' := SetBasedNet.aux_rescaleStale o cx Gx s C d Y bl bu
    rcases hR : SetBasedNet.step_rescale o cx Gx s C d Y bl bu with
      ⟨cx', Gx', s', C'', d'', still⟩
    rw [hR] at hcov' hV' hS'
    simp only []
    split_ifs with hc
    · exact ⟨rfl, β', hcov'⟩
    -- the rescaled set holds `z` at `β'`, so the next output holds `f z`
    have hX : Zonotope.ContainsAt (⟨q, fun j => cx'.get j, fun g j => (Gx'.get g).get j,
        ⟨-(fun j => s'.get j), fun j => s'.get j⟩⟩ : Zonotope (Vec 𝕋 n)) (fun j => β' j.1) z := by
      refine ⟨fun j => hcov'.1 j, fun i => z i - (toReal (cx'.get i) +
        ∑ g : Fin q, toReal ((Gx'.get g).get i) * β' g), fun i => ?_, fun i => by ring⟩
      have := abs_le.mp (hcov'.2 i)
      show toReal (-(s'.get i)) ≤ z i - (toReal (cx'.get i) +
          ∑ g : Fin q, toReal ((Gx'.get g).get i) * β' g) ∧ z i - (toReal (cx'.get i) +
          ∑ g : Fin q, toReal ((Gx'.get g).get i) * β' g) ≤ toReal (s'.get i)
      rw [toReal_neg']
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hh, β'', hβ'', hagree, hY'⟩ := hE _ β' z hcov'.1 hX hD
    rw [Zonotope.materialise_eq]
    exact ih (it + 1) cx' Gx' s' C'' d'' _ β' β'' hcov'
      (SetBasedNet.aux_validExtend hV' hS' hh hagree) hh hβ'' hagree hY'

/-- The box of the refined input set, its error radii added, holds `z`. -/
private theorem SetBasedNet.aux_radius {q : ℕ} {z : Vec ℝ n} {cx : Vector 𝕋 n}
    {G : Vector (Vector 𝕋 n) q} {s : Vector 𝕋 n} {β : ℕ → ℝ}
    (hcov : SetBasedNet.aux_Covers z cx G s β) (j : Fin n) : -- --- CONCL ---
    toReal (subDown (cx.get j) (addUp (sumUp fun g : Fin q => absolute ((G.get g).get j))
        (s.get j))) ≤ z j ∧
      z j ≤ toReal (addUp (cx.get j) (addUp (sumUp fun g : Fin q => absolute ((G.get g).get j))
        (s.get j))) := by -- --- PROOF ---
  have hz := abs_le.mp (hcov.2 j)
  -- the generators at weights in `[-1, 1]` are at most their absolute values
  have hG : |∑ g : Fin q, toReal ((G.get g).get j) * β g| ≤
      toReal (sumUp fun g : Fin q => absolute ((G.get g).get j)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_le_sumUp _))
    refine Finset.sum_le_sum fun g _ => ?_
    rw [abs_mul, toReal_absolute]
    exact mul_le_of_le_one_right (abs_nonneg _) (hcov.1 g)
  have hGa := abs_le.mp hG
  have h1 := add_le_addUp (sumUp fun g : Fin q => absolute ((G.get g).get j)) (s.get j)
  have h2 := subDown_le_sub (cx.get j)
    (addUp (sumUp fun g : Fin q => absolute ((G.get g).get j)) (s.get j))
  have h3 := add_le_addUp (cx.get j)
    (addUp (sumUp fun g : Fin q => absolute ((G.get g).get j)) (s.get j))
  constructor <;> linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verify_children_cover (o : SetBasedNet.VerifyOptions 𝕋)
    {enclose : List SetBasedNet.Side → Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k)}
    {f : Vec ℝ n → Vec ℝ k} {H : SetBasedNet.Side → Vec ℝ n → Prop}
    (hE : ∀ σ, SetBasedNet.EnclosesSharing (fun z => ∀ a ∈ σ, H a z) (enclose σ) f)
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (gens : List (Fin n)) (splits : List (SetBasedNet.Split 𝕋)) (rows : List (Array 𝕋 × 𝕋))
    (sideRow : SetBasedNet.Side → Array 𝕋 × 𝕋) (x r : Vector 𝕋 n) (c : ℕ)
    (σ : List SetBasedNet.Side) (Y : Zonotope (Vec 𝕋 k)) (excl : List Bool)
    {z : Vec ℝ n} (hσ : ∀ a ∈ σ, H a z) (hH : ∀ l i, H (l, i, false) z ∨ H (l, i, true) z)
    {β γ : ℕ → ℝ} (hβ : ∀ g, |β g| ≤ 1)
    (hz : (Zonotope.ofRadii gens x r).ContainsAt (fun g => β g.1) z) (hnY : gens.length ≤ Y.h)
    (hγ : ∀ g, |γ g| ≤ 1) (hγβ : ∀ g < gens.length, γ g = β g)
    (hY : Y.ContainsAt (fun g => γ g.1) (f z)) (hrows : SetBasedNet.RowsHoldAt rows Y.h γ)
    (hside : ∀ l i, .neuron l i ∈ splits → ∀ s, H (l, i, s) z →
      SetBasedNet.RowsHoldAt [sideRow (l, i, s)] Y.h γ)
    {p : Fin P} (hp : excl.getD p.val true = false)
    (hbad : ∀ i, ∑ j, toReal (A p i j) * f z j - toReal (b p i) ≤
      toReal o.margin) : -- --- CONCL ---
    ∃ xc rc σ', some (xc, rc, c, σ') ∈ SetBasedNet.step_children o enclose A b gens splits rows
        sideRow x r c σ Y excl ∧
      (∀ j, |z j - toReal (xc.get j)| ≤ toReal (rc.get j)) ∧ ∀ a ∈ σ', H a z := by -- --- PROOF ---
  classical
  unfold SetBasedNet.step_children
  dsimp only
  -- the pieces and the open polytopes
  have hm : 1 ≤ max 1 o.pieces := le_max_left _ _
  generalize max 1 o.pieces = m at hm ⊢
  have hpm : p ∈ List.filter (fun p : Fin P => !excl.getD p.val true) (List.finRange P) :=
    List.mem_filter.mpr ⟨List.mem_finRange p, by simpa [List.getD_eq_getElem?_getD] using hp⟩
  generalize List.filter (fun p : Fin P => !excl.getD p.val true) (List.finRange P) = members
    at hpm ⊢
  -- a form in the first piece whose upper cut is above it, a neuron on a side that holds
  let form : Array 𝕋 → ℝ := fun row => ∑ g ∈ Finset.range Y.h, toReal (row.getD g zero) * γ g
  have hex : ∀ (row : Array 𝕋) (cuts : List 𝕋), ∃ i, i = m - 1 ∨
      form row ≤ toReal (cuts.getD i zero) := fun _ _ => ⟨m - 1, Or.inl rfl⟩
  let choose : SetBasedNet.Split 𝕋 → ℕ := fun
    | .form row cuts => Nat.find (hex row cuts)
    | .neuron l i => if m ≠ 1 ∧ ¬H (l, i, false) z then 1 else 0
  have hle : ∀ S, choose S ≤ m - 1 := fun
    | .form row cuts => Nat.find_min' _ (Or.inl rfl)
    | .neuron l i => by simp only [choose]; split_ifs <;> omega
  have hup : ∀ row cuts, choose (.form row cuts) + 1 ≠ m →
      form row ≤ toReal (cuts.getD (choose (.form row cuts)) zero) := fun row cuts hne => by
    rcases Nat.find_spec (hex row cuts) with h | h
    · exact absurd (by simp only [choose]; omega) hne
    · exact h
  -- and above the cut below it, by the choice of the least
  have hlow : ∀ row cuts, choose (.form row cuts) ≠ 0 →
      toReal (cuts.getD (choose (.form row cuts) - 1) zero) ≤ form row := fun row cuts h0 => by
    have := Nat.find_min (hex row cuts) (m := choose (.form row cuts) - 1)
      (by simp only [choose] at h0 ⊢; omega)
    exact (not_le.mp (not_or.mp this).2).le
  have hge0 : ∀ l i, choose (.neuron l i) ≠ 0 → H (l, i, true) z := fun l i h0 => by
    simp only [choose] at h0
    split_ifs at h0 with h
    · exact (hH l i).resolve_left h.2
    · exact absurd rfl h0
  have hle0 : ∀ l i, choose (.neuron l i) = 0 ∧ m ≠ 1 → H (l, i, false) z := fun l i h0 => by
    simp only [choose] at h0
    by_contra h
    rw [if_pos ⟨h0.2, h⟩] at h0
    exact absurd h0.1 (by simp)
  -- that combination is one of the children
  obtain ⟨h, hh, hdig⟩ := SetBasedNet.aux_digits m (splits.map choose) fun a ha => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp ha
    have := hle S
    omega
  rw [List.length_map] at hh hdig
  have hval := SetBasedNet.aux_validOfHold (rows := SetBasedNet.step_pieceRows m
      (splits.map fun S => (S, SetBasedNet.step_sides sideRow S))
      (SetBasedNet.step_digits m splits.length h) ++ rows) (N := Y.h) (β := γ) fun R hR => by
    rcases List.mem_append.mp hR with hR | hR
    · rw [hdig] at hR
      exact SetBasedNet.aux_pieces m Y.h splits sideRow choose γ hlow hup
        (fun l i hS h0 => hside l i hS true (hge0 l i h0))
        (fun l i hS h0 => hside l i hS false (hle0 l i h0)) R hR
    · exact hrows R hR
  -- the sides it remembers hold
  have hσ' : ∀ a ∈ σ ++ SetBasedNet.step_pieceSides m splits
      (SetBasedNet.step_digits m splits.length h), H a z := fun a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · exact hσ a ha
    rw [hdig, SetBasedNet.step_pieceSides] at ha
    obtain ⟨⟨S, j⟩, hSj, ha⟩ := List.mem_filterMap.mp ha
    obtain ⟨rfl⟩ : j = choose S := by
      rw [SetBasedNet.aux_zipMap] at hSj
      obtain ⟨_, -, heq⟩ := List.mem_map.mp hSj
      rw [Prod.mk.injEq] at heq
      rw [← heq.1, heq.2]
    cases S with
    | form row cuts => simp at ha
    | neuron l i =>
      dsimp only at ha
      split_ifs at ha with h0 h1
      · cases ha; exact hge0 l i h0
      · cases ha; exact hle0 l i ⟨not_not.mp h0, h1⟩
  -- the refinement keeps `z`
  set Gx0 : Vector (Vector 𝕋 n) (Zonotope.ofRadii gens x r).h :=
    Vector.ofFn fun g => Vector.ofFn ((Zonotope.ofRadii gens x r).G g) with hGx0
  have hcov0 : SetBasedNet.aux_Covers z x Gx0
      (Vector.ofFn (Zonotope.ofRadii gens x r).I_error.sup) β := by
    obtain ⟨-, e, he, hze⟩ := hz
    refine ⟨hβ, fun j => ?_⟩
    simp only [hGx0, SetBasedNet.aux_get_ofFn]
    rw [hze j, abs_le]
    -- the error box is symmetric
    have h1 : -toReal ((Zonotope.ofRadii gens x r).I_error.sup j) ≤ e j := by
      rw [← toReal_neg]
      exact (he j).1
    have h2 : e j ≤ toReal ((Zonotope.ofRadii gens x r).I_error.sup j) := (he j).2
    have h3 : (Zonotope.ofRadii gens x r).c j = x.get j := rfl
    rw [h3]
    constructor <;> linarith
  obtain ⟨hemp, β', hcov⟩ := SetBasedNet.aux_refine o (hE _) A b members hpm hσ' hbad
    o.refineIter 1 x _ _
    _ _ Y β γ hcov0 hval hnY hγ hγβ hY
  -- the refined set, not empty
  rcases hR : SetBasedNet.step_refine o (enclose (σ ++ SetBasedNet.step_pieceSides m splits
    (SetBasedNet.step_digits m splits.length h))) A b members o.refineIter 1 x Gx0
    (Vector.ofFn (Zonotope.ofRadii gens x r).I_error.sup)
    ((SetBasedNet.step_pieceRows m
      (splits.map fun S => (S, SetBasedNet.step_sides sideRow S))
        (SetBasedNet.step_digits m splits.length h) ++
      rows).map (·.1)).toArray ((SetBasedNet.step_pieceRows m
      (splits.map fun S => (S, SetBasedNet.step_sides sideRow S))
        (SetBasedNet.step_digits m splits.length h) ++ rows).map (·.2)).toArray Y with
    ⟨cx, G, s, empty⟩
  rw [hR] at hemp hcov
  simp only at hemp
  subst hemp
  have hrad := SetBasedNet.aux_radius hcov
  -- its box holds `z`
  let rad : Vector 𝕋 n :=
    Vector.ofFn fun j => addUp (sumUp fun g => absolute ((G.get g).get j)) (s.get j)
  let L : Vector 𝕋 n := Vector.ofFn fun j => subDown (cx.get j) (rad.get j)
  let U : Vector 𝕋 n := Vector.ofFn fun j => addUp (cx.get j) (rad.get j)
  have hb := SetBasedNet.centerBox_holds L U
  have hLU : ∀ j, toReal (L.get j) ≤ z j ∧ z j ≤ toReal (U.get j) := fun j => by
    simp only [L, U, rad, SetBasedNet.aux_get_ofFn]
    exact hrad j
  refine ⟨(SetBasedNet.centerBox L U).1, (SetBasedNet.centerBox L U).2, _,
    List.mem_map.mpr ⟨h, List.mem_range.mpr hh, ?_⟩, fun j => ?_, hσ'⟩
  · simp only [hR]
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
