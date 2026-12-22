module

public import CORALean.NN.Operations.FrozenNetReluBab
public import CORALean.NN.Theorems.WeakDualBoundLe
public import CORALean.NN.Theorems.SetBasedNetErrorBoundLe
public import CORALean.ContSet.Zonotope.Float.Definitions.ContainsAt

@[expose] public section

/-!
# A search on a frozen zonotope that closes every node proves its polytope excluded

At the weights where the zonotope holds the output and its crossing neurons their values, some row
of the polytope is above the margin. A split neuron is on one side of zero, so one child of an open
node holds the point; there every row of a node holds, and weak duality bounds the polytope's rows
at any multipliers. An unsplit neuron meets its triangle: `ReLU(v)` is at least `0` and `v`, and at
most the chord, as `ReLU(v) - s v` is convex.

## Inputs
* `R` – the frozen chain
* `A` – the rows of the polytope
* `b` – their offsets
* `margin` – what a row's bound must exceed
* `faces` – the unsplit neurons of a node with faces, at most
* `guide` – the order of the splits and the multipliers
* `β` – the weights
* `y` – the output that the zonotope holds

## Hypotheses
* `hv` – every node is closed
* `hβ` – the weights lie in `[-1, 1]`
* `hy` – the zonotope holds the output at them
* `hN` – every crossing neuron has a value that its forms hold at them

## Conclusion
* a row of the polytope is above the margin at the output
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Whether the value `v` is on the side, if there is one. -/
private def FactorNeuron.aux_On (side : Option Bool) (v : ℝ) : Prop :=
  (side = some false → v ≤ 0) ∧ (side = some true → 0 ≤ v)

/-- `ReLU` less a line of slope at least zero is at most its larger value at the ends of an interval
that reaches below zero. -/
private theorem FactorNeuron.aux_chord {l u v s : ℝ} (hl : l ≤ v) (hu : v ≤ u) (h0 : l ≤ 0)
    (hs : 0 ≤ s) : -- --- CONCL ---
    Real.relu v - s * v ≤ max (-(s * l)) (u - s * u) := by -- --- PROOF ---
  rcases le_total v 0 with hv | hv
  · rw [Real.relu, max_eq_right hv] at *
    exact le_max_of_le_left (by nlinarith)
  · rw [Real.relu, max_eq_left hv]
    rcases le_total s 1 with h1 | h1
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)

/-- The three rows of a neuron hold at the weights that hold its value, on its side. -/
private theorem FactorNeuron.aux_rows {q : ℕ} {ν : FactorNeuron 𝕋} {s : 𝕋} (hs : 0 ≤ toReal s)
    {β : ℕ → ℝ} {v : ℝ} (h : ν.Holds q β v) {side : Option Bool}
    (hside : FactorNeuron.aux_On side v) : -- --- CONCL ---
    ∀ R ∈ ν.step_rows q s side, ∃ C : Fin q → ℝ, (∀ g, (R.2.1 g).Holds (C g)) ∧
      ∑ g, C g * β g ≤ toReal R.2.2 := by -- --- PROOF ---
  obtain ⟨⟨hl, hu, h0⟩, hin, hout⟩ := h
  rw [Finset.sum_range] at hin hout
  rw [abs_le] at hin hout
  -- the exact coefficients
  let V : Fin q → ℝ := fun g => toReal (ν.rowIn.getD g.val zero)
  let Y : Fin q → ℝ := fun g => toReal (ν.rowOut.getD g.val zero)
  have hV : ∀ g, (Bracket.point (ν.rowIn.getD g.val zero)).Holds (V g) := fun g =>
    Bracket.holds_point _
  have hY : ∀ g, (Bracket.point (ν.rowOut.getD g.val zero)).Holds (Y g) := fun g =>
    Bracket.holds_point _
  -- the sums of the combinations
  have hsub : ∀ (a c : Fin q → ℝ), ∑ g, (a g - c g) * β g = ∑ g, a g * β g - ∑ g, c g * β g :=
    fun a c => by simp only [sub_mul, Finset.sum_sub_distrib]
  have hneg : ∀ a : Fin q → ℝ, ∑ g, -a g * β g = -∑ g, a g * β g := fun a => by
    simp only [neg_mul, Finset.sum_neg_distrib]
  have hy0 : 0 ≤ Real.relu v := le_max_right _ _
  have hyv : v ≤ Real.relu v := le_max_left _ _
  -- the offsets, rounded up
  have a1 := add_le_addUp (neg ν.cIn) ν.rIn
  have a2 := add_le_addUp (addUp (neg ν.cIn) ν.rIn) ν.cOut
  have a3 := add_le_addUp (addUp (addUp (neg ν.cIn) ν.rIn) ν.cOut) ν.rOut
  have a4 := add_le_addUp ν.cOut ν.rOut
  rw [toReal_neg] at a1
  intro R hR
  unfold FactorNeuron.step_rows at hR
  match side with
  | some false =>
    -- at most zero: the output is zero
    have hv0 : v ≤ 0 := hside.1 rfl
    have hy : Real.relu v = 0 := max_eq_right hv0
    have a5 := add_le_addUp (neg ν.cOut) ν.rOut
    rw [toReal_neg] at a5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact ⟨V, hV, by dsimp only; linarith⟩
    · exact ⟨Y, hY, by dsimp only; linarith⟩
    · exact ⟨fun g => -Y g, fun g => (hY g).neg, by dsimp only; rw [hneg]; linarith⟩
  | some true =>
    -- at least zero: the output is the input
    have hv0 : 0 ≤ v := hside.2 rfl
    have hy : Real.relu v = v := max_eq_left hv0
    have b1 := add_le_addUp ν.cIn ν.rIn
    have b2 := add_le_addUp (addUp ν.cIn ν.rIn) (neg ν.cOut)
    have b3 := add_le_addUp (addUp (addUp ν.cIn ν.rIn) (neg ν.cOut)) ν.rOut
    rw [toReal_neg] at b2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact ⟨fun g => -V g, fun g => (hV g).neg, by dsimp only; rw [hneg]; linarith⟩
    · exact ⟨fun g => Y g - V g, fun g => (hY g).sub (hV g), by dsimp only; rw [hsub]; linarith⟩
    · exact ⟨fun g => V g - Y g, fun g => (hV g).sub (hY g), by dsimp only; rw [hsub]; linarith⟩
  | none =>
    -- the faces of the triangle
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact ⟨fun g => -Y g, fun g => (hY g).neg, by dsimp only; rw [hneg]; linarith⟩
    · exact ⟨fun g => V g - Y g, fun g => (hV g).sub (hY g), by dsimp only; rw [hsub]; linarith⟩
    · -- the chord above
      refine ⟨fun g => Y g - toReal s * V g,
        fun g => (hY g).sub ((Bracket.holds_point s).mul (hV g)), ?_⟩
      have hc := FactorNeuron.aux_chord hl hu h0 hs
      have hchord : max (-(toReal s * toReal ν.l)) (toReal ν.u - toReal s * toReal ν.u) ≤
          toReal (maximum (neg (mulDown s ν.l)) (subUp ν.u (mulDown s ν.u))) := by
        rw [toReal_maximum, toReal_neg]
        have := sub_le_subUp ν.u (mulDown s ν.u)
        exact max_le_max (neg_le_neg (mulDown_le_mul _ _))
          (by linarith [mulDown_le_mul s ν.u])
      -- the offset, rounded up
      have c1 := mul_le_mulUp s ν.cIn
      have c2 := mul_le_mulUp s ν.rIn
      have c3 := add_le_addUp (mulUp s ν.cIn) (mulUp s ν.rIn)
      have c4 := add_le_addUp (addUp (mulUp s ν.cIn) (mulUp s ν.rIn)) (neg ν.cOut)
      have c5 := add_le_addUp (addUp (addUp (mulUp s ν.cIn) (mulUp s ν.rIn)) (neg ν.cOut)) ν.rOut
      have c6 := add_le_addUp (addUp (addUp (addUp (mulUp s ν.cIn) (mulUp s ν.rIn)) (neg ν.cOut))
        ν.rOut) (maximum (neg (mulDown s ν.l)) (subUp ν.u (mulDown s ν.u)))
      rw [toReal_neg] at c4
      have hsv : toReal s * (v - (toReal ν.cIn + ∑ g, V g * β g)) ≤ toReal s * toReal ν.rIn :=
        mul_le_mul_of_nonneg_left hin.2 hs
      have hmul : ∑ g, toReal s * V g * β g = toReal s * ∑ g, V g * β g := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
      dsimp only
      rw [hsub, hmul]
      have hsv' : toReal s * (v - (toReal ν.cIn + ∑ g, V g * β g)) =
        toReal s * v - toReal s * toReal ν.cIn - toReal s * ∑ g, V g * β g := by ring
      linarith

/-- The bound of a row at a node holds at a point on the node's sides. -/
private theorem FrozenNet.aux_bound {q : ℕ} {w : Vector (Bracket 𝕋) q} {w' : Fin q → ℝ}
    (hw : ∀ g, (w.get g).Holds (w' g)) (base : 𝕋) {N : Array (FactorNeuron 𝕋 × 𝕋)} {β : ℕ → ℝ}
    (hβ : ∀ g, |β g| ≤ 1) {v : ℕ → ℝ} {path : List Bool}
    (hN : ∀ (j : ℕ) (P : FactorNeuron 𝕋 × 𝕋), N[j]? = some P → 0 ≤ toReal P.2 ∧
      P.1.Holds q β (v j) ∧ FactorNeuron.aux_On path[j]? (v j))
    (count : ℕ) (mult : ℕ → 𝕋 × 𝕋 × 𝕋) : -- --- CONCL ---
    toReal (FrozenNet.step_bound w base N count path mult) ≤
      toReal base + ∑ g, w' g * β g := by -- --- PROOF ---
  unfold FrozenNet.step_bound
  refine (addDown_le_add _ _).trans (add_le_add le_rfl ?_)
  refine weakDualBound_le _ _ (β := fun g => β g) hw (fun g => hβ g) fun R hR => ?_
  -- a row used is one of a neuron, its multiplier above zero
  obtain ⟨block, -, hR⟩ := List.mem_flatMap.mp hR
  obtain ⟨R', hR', rfl⟩ := List.mem_map.mp hR
  obtain ⟨hR', hpos⟩ := List.mem_filter.mp (List.mem_filter.mp hR').1
  have hp := toReal_lt_of_ltStrict hpos
  rw [toReal_zero] at hp
  refine ⟨hp.le, ?_⟩
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hR'
  split at hj
  · simp at hj
  · rename_i ν s hNj
    obtain ⟨h0, hν, hside⟩ := hN j _ hNj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
    rw [List.getElem_zipWith]
    exact FactorNeuron.aux_rows h0 hν hside _ (List.getElem_mem _)

omit [SoundFloatArithmetic 𝕋] in
/-- A closed search from a node that holds the point has a row whose bound, at some node that holds
the point, is above the margin. -/
private theorem FrozenNet.aux_search
    {bounds : List Bool → (ℕ → ℕ → 𝕋 × 𝕋 × 𝕋) → List 𝕋} {margin : 𝕋}
    {node : List Bool → Option (ℕ → ℕ → 𝕋 × 𝕋 × 𝕋)} {v : ℕ → ℝ} (fuel : ℕ) (path : List Bool)
    (hpath : ∀ j, FactorNeuron.aux_On path[j]? (v j))
    (hv : (FrozenNet.step_search bounds margin node fuel path).closed = true) : -- --- CONCL ---
    ∃ path' mult, (∀ j, FactorNeuron.aux_On path'[j]? (v j)) ∧
      ∃ m ∈ bounds path' mult, ltStrict margin m = true := by -- --- PROOF ---
  induction fuel generalizing path with
  | zero =>
    unfold FrozenNet.step_search at hv
    split at hv
    · simp at hv
    · rename_i mult _
      dsimp only at hv
      split at hv
      · rename_i h
        exact ⟨path, mult, hpath, List.any_eq_true.mp h⟩
      · simp at hv
  | succ fuel ih =>
    unfold FrozenNet.step_search at hv
    split at hv
    · simp at hv
    · rename_i mult _
      dsimp only at hv
      split at hv
      · rename_i h
        exact ⟨path, mult, hpath, List.any_eq_true.mp h⟩
      · -- the child on the side of the next neuron's value
        obtain ⟨hf, ht⟩ := Bool.and_eq_true_iff.mp hv
        have hchild : ∀ s : Bool, FactorNeuron.aux_On (some s) (v path.length) →
            ∀ j, FactorNeuron.aux_On (path ++ [s])[j]? (v j) := fun s hs j => by
          rcases lt_trichotomy j path.length with h | rfl | h
          · rw [List.getElem?_append_left h]
            exact hpath j
          · rw [List.getElem?_append_right le_rfl, Nat.sub_self]
            exact hs
          · rw [List.getElem?_eq_none (by simp; omega)]
            exact ⟨by simp, by simp⟩
        rcases le_total (v path.length) 0 with h | h
        · exact ih _ (hchild false ⟨fun _ => h, by simp⟩) hf
        · exact ih _ (hchild true ⟨by simp, fun _ => h⟩) ht


-- =======================================  MAIN THEOREM  ======================================= --

theorem FrozenNet.reluBab_verified (R : FrozenNet 𝕋 n k) (A : Mat 𝕋 K k) (b : Vec 𝕋 K)
    (margin : 𝕋) (faces : ℕ) (guide : ReluBab.Guide 𝕋)
    (hv : (R.reluBab A b margin faces guide).closed = true) {β : ℕ → ℝ} {y : Vec ℝ k}
    (hβ : ∀ j, |β j| ≤ 1) (hy : R.set.ContainsAt (fun j => β j.1) y)
    (hN : ∀ L ∈ R.neurons, ∀ (i : ℕ) (ν : FactorNeuron 𝕋), L[i]? = some (some ν) →
      ∃ v, ν.Holds R.set.h β v) : -- --- CONCL ---
    ∃ i, toReal margin < ∑ j, toReal (A i j) * y j - toReal (b i) := by -- --- PROOF ---
  classical
  unfold FrozenNet.reluBab at hv
  extract_lets N rows at hv
  -- a value of every neuron of the order
  have hval : ∀ j : ℕ, ∃ v : ℝ, ∀ P, N[j]? = some P → 0 ≤ toReal P.2 ∧
      P.1.Holds R.set.h β v := fun j => by
    rcases hj : N[j]? with _ | P
    · exact ⟨0, fun P h => by simp at h⟩
    have hmem : P ∈ N.toList := by
      rw [Array.mem_toList_iff]
      exact Array.mem_of_getElem? hj
    simp only [N, List.mem_filterMap] at hmem
    obtain ⟨⟨l, i, s⟩, -, hP⟩ := hmem
    obtain ⟨ν, hν, rfl⟩ := Option.map_eq_some_iff.mp hP
    rw [Option.join_eq_some_iff] at hν
    obtain ⟨L, hL, hi⟩ := Option.bind_eq_some_iff.mp hν
    obtain ⟨v, hv⟩ := hN L (List.mem_of_getElem? hL) i ν hi
    -- the order's slope is raised to zero
    refine ⟨v, fun P h => ?_⟩
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨by rw [toReal_maximum, toReal_zero]; exact le_max_right _ _, hv⟩
  -- a node of the search that holds them has a row above the margin
  choose v hv' using hval
  obtain ⟨path, mult, hpath, m, hm, hlt⟩ :=
    FrozenNet.aux_search (v := v) N.size [] (fun j => by simp [FactorNeuron.aux_On]) hv
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  refine ⟨i, (toReal_lt_of_ltStrict hlt).trans_le ?_⟩
  -- the row over the factors
  let w : Fin R.set.h → ℝ := fun g => ∑ j, toReal (R.set.G g j) * toReal (A i j)
  have hrow : rows.get i = FrozenNet.step_row R.set (A i) (b i) := by simp [rows, Vector.get]
  have hw : ∀ g, ((rows.get i).1.get g).Holds (w g) := fun g => by
    rw [hrow]
    simp only [FrozenNet.step_row, Vector.get, Fin.val_cast, Vector.toArray_ofFn,
      Array.getElem_ofFn]
    exact ⟨dotDown_le _ _, le_dotUp _ _⟩
  refine (FrozenNet.aux_bound hw _ hβ (fun j P h => ⟨(hv' j P h).1, (hv' j P h).2, hpath j⟩) _
    _).trans ?_
  rw [hrow]
  -- the output's center, generators and error under the row
  obtain ⟨-, e, he, hy⟩ := hy
  have hsplit : ∑ j, toReal (A i j) * y j = ∑ j, toReal (R.set.c j) * toReal (A i j) +
      ∑ g, w g * β g + ∑ j, toReal (A i j) * e j := by
    simp only [w, hy, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun j g => toReal (A i j) * (toReal (R.set.G g j) * β g))]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => by ring
  -- the roundings, all down
  have h1 := dotDown_le R.set.c (A i)
  have h2 := (abs_le.mp (SetBasedNet.errorBound_le R.set.I_error (A i) he)).1
  have h3 := subDown_le_sub (dotDown R.set.c (A i)) (b i)
  have h4 := subDown_le_sub (subDown (dotDown R.set.c (A i)) (b i))
    (SetBasedNet.errorBound R.set.I_error (A i))
  simp only [FrozenNet.step_row]
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
