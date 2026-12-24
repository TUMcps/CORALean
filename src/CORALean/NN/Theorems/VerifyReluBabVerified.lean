module

public import CORALean.NN.Operations.VerifyReluBab
public import CORALean.NN.Theorems.CrownNetFreezeHolds
public import CORALean.NN.Theorems.CrownNetMeetsNil
public import CORALean.NN.Theorems.CrownNetTightenTraces
public import CORALean.NN.Theorems.CrownNetWithNodeBackwardBoundLe
public import CORALean.NN.Theorems.FrozenNetReluBabVerified
public import CORALean.NN.Theorems.ReluLayerRecordTraces
public import CORALean.NN.Theorems.SetBasedNetCenterBoxHolds
public import CORALean.NN.Theorems.SetBasedNetExcludedEqFalse
public import CORALean.NN.Theorems.SetBasedNetOuterCenterHolds
public import CORALean.NN.Theorems.SetBasedNetRowLowerBoundsLe
public import CORALean.NN.Theorems.ZonotopeContainsAtOfRadii

@[expose] public section

/-!
# A run that splits ReLUs on a frozen zonotope and ends verified proves the property

At every input of a case's box, every polytope of the case has a row above the margin at the real
network's output: the recorded chain traces the network, so its frozen zonotope holds the output
and the crossing neurons their values at one choice of weights (`CrownNet.freeze_holds`), and what
the zonotope, CROWN's bound or the search excludes is excluded (`FrozenNet.reluBab_verified`). The
slots, the order of the splits, the chords' slopes and the multipliers play no part.

## Inputs
* `n` – the inputs
* `L` – the layers
* `gens` – the input dimensions with a generator
* `round32` – the roundings to binary32
* `lo` – the lower ends of the boxes
* `hi` – their upper ends
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `o` – the options
* `guides` – the order of the splits and the multipliers
* `c` – a case
* `l` – its box's lower end
* `u` – its box's upper end
* `z` – an input in the box
* `p` – a polytope of case `c`

## Hypotheses
* `hv` – the run is verified
* `hl` – `l` is case `c`'s lower end
* `hu` – `u` is its upper end
* `hz` – `z` lies in the box `[l, u]`
* `hpc` – `p` is of case `c`

## Conclusion
* a row of `p` is above the margin at the real network's output of `z`
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P : ℕ}
  {K : Fin P → ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- Runs that end verified are all verified. -/
private theorem ReluBab.aux_all {α : Type} (f : α → Bool × ReluBab.Counts 𝕋)
    (l : List α) (h : (ReluBab.step_all f l).1 = true) (a : α) (ha : a ∈ l) : -- --- CONCL ---
    (f a).1 = true := by -- --- PROOF ---
  induction l with
  | nil => simp at ha
  | cons a' l ih =>
    rw [ReluBab.step_all] at h
    split at h
    rename_i v s hf
    split at h
    · rename_i hv
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hf]
        exact hv
      · exact ih h ha
    · rename_i hv
      exact absurd h hv

/-- At the root of a box that holds the input, a polytope of its case has a row above the margin, or
its search is on the list; the frozen zonotope holds the output, its neurons their values. -/
private theorem ReluBab.aux_root (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (slots : List (GraphSlots 𝕋))
    (A : (p : Fin P) → Mat 𝕋 (K p) (ReluLayer.outDim n L)) (b : (p : Fin P) → Vec 𝕋 (K p))
    (pc : Fin P → ℕ)
    (o : ReluBab.Options 𝕋) {x r : Vector 𝕋 n} {c : ℕ} {z : Vec ℝ n}
    (hz : ∀ j, |z j - toReal (x.get j)| ≤ toReal (r.get j)) {p : Fin P}
    (hpc : pc p = c) : -- --- CONCL ---
    let S := ReluBab.step_root n L gens slots A b pc o x r c
    ((∃ i, toReal o.margin <
      ∑ j, toReal (A p i j) * ReluLayer.chainReal n L z j - toReal (b p i)) ∨ p ∈ S.2.1) ∧
      ∃ β : ℕ → ℝ, (∀ j, |β j| ≤ 1) ∧
        S.1.set.ContainsAt (fun j => β j.1) (ReluLayer.chainReal n L z) ∧
        ∀ N ∈ S.1.neurons, ∀ (i : ℕ) (ν : FactorNeuron 𝕋), N[i]? = some (some ν) →
          ∃ v, ν.Holds S.1.set.h β v := by -- --- PROOF ---
  unfold ReluBab.step_root
  extract_lets x₀ r₀ Z F₁ F R lower excluded N back best S
  obtain ⟨β, hβ, hZ⟩ := Zonotope.containsAt_ofRadii gens x r hz
  have h₁ : F₁.Traces z (ReluLayer.chainReal n L z) := ReluLayer.record_traces n L slots _ hβ hZ
  have hF : F.Traces z (ReluLayer.chainReal n L z) := by
    simp only [F]
    split_ifs
    · exact F₁.tighten_traces x₀ r₀ _ _ _ _ hz h₁
    · exact h₁
  obtain ⟨hR, -, β', hβ', -, hY, hN⟩ := F.freeze_holds slots Z hβ hZ hF
  refine ⟨?_, β', hβ', hY, hN⟩
  -- no row is above the margin: neither the zonotope nor CROWN's bound excludes the polytope
  by_cases hrow : ∃ i, toReal o.margin <
      ∑ j, toReal (A p i j) * ReluLayer.chainReal n L z j - toReal (b p i)
  · exact Or.inl hrow
  refine Or.inr ?_
  -- the zonotope's bounds of this polytope's own rows
  have hget : lower.get p =
      SetBasedNet.rowLowerBounds (fun _ : Fin 1 => A p) (fun _ => b p) R.set := by
    simp [lower, Vector.get]
  have hzono : excluded p = false :=
    SetBasedNet.excluded_eq_false (K := K p) (P := 1) (p := 0) o.margin (fun _ => pc p)
      (lower.get p) hpc fun i => by
        rw [hget]
        exact (SetBasedNet.rowLowerBounds_le (fun _ : Fin 1 => A p) (fun _ => b p) _ 0 i
          hY).trans (not_lt.mp fun h => hrow ⟨i, h⟩)
  have hback : back p = false := by
    by_contra hb
    rw [Bool.not_eq_false, Bool.and_eq_true] at hb
    obtain ⟨i, -, hi⟩ := List.any_eq_true.mp hb.2
    have hle := R.net.withNode_backwardBound_le [] [] [] (A p i) x₀ r₀ hz hR
      (CrownNet.meets_nil R.net z)
    exact hrow ⟨i, (toReal_lt_of_ltStrict hi).trans_le
      ((subDown_le_sub _ _).trans (sub_le_sub_right hle _))⟩
  simp only [S, List.mem_mergeSort, List.mem_filter]
  exact ⟨List.mem_finRange p, by simp only [hzono, hback, Bool.not_false, Bool.and_self]⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verifyReluBab_verified (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (round32 : SetBasedNet.Round32 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : (p : Fin P) → Mat 𝕋 (K p) (ReluLayer.outDim n L)) (b : (p : Fin P) → Vec 𝕋 (K p))
    (pc : Fin P → ℕ)
    (o : ReluBab.Options 𝕋) (guides : ℕ → ℕ → ReluBab.Guide 𝕋)
    (hv : (SetBasedNet.verifyReluBab n L gens round32 lo hi A b pc o guides).1 = true)
    {c : ℕ} {l u : Vec 𝕋 n} (hl : lo[c]? = some l) (hu : hi[c]? = some u) {z : Vec ℝ n}
    (hz : ∀ j, toReal (l j) ≤ z j ∧ z j ≤ toReal (u j)) {p : Fin P}
    (hpc : pc p = c) : -- --- CONCL ---
    ∃ i, toReal o.margin <
      ∑ j, toReal (A p i j) * ReluLayer.chainReal n L z j - toReal (b p i) := by -- --- PROOF ---
  unfold SetBasedNet.verifyReluBab at hv
  extract_lets boxes slots at hv
  -- the box of the case is one of the run, and holds the input
  have hmem : (SetBasedNet.outerCenter round32 l u, c) ∈ boxes := by
    refine List.mem_map.mpr ⟨((l, u), c), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some]
    exact ⟨hl, hu⟩
  have hbox := ReluBab.aux_all _ _ hv _ hmem
  have hx := SetBasedNet.outerCenter_holds round32 hz
  -- the root excludes the polytope, or its search is closed
  obtain ⟨hp, β, hβ, hY, hN⟩ := ReluBab.aux_root n L gens slots A b pc o hx hpc
  rcases hp with h | hp
  · exact h
  · exact FrozenNet.reluBab_verified _ (A p) (b p) o.margin o.faces (guides c p.val)
      (ReluBab.aux_all _ _ hbox p hp) hβ hY hN

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
