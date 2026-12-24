module

public import CORALean.NN.Operations.VerifyCrownBab
public import CORALean.NN.Theorems.CrownNetAffineBabVerified
public import CORALean.NN.Theorems.CrownNetCrownBabVerified
public import CORALean.NN.Theorems.CrownNetEncloseContainsAt
public import CORALean.NN.Theorems.CrownNetTightenTraces
public import CORALean.NN.Theorems.ReluLayerRecordTraces
public import CORALean.NN.Theorems.SetBasedNetCenterBoxHolds
public import CORALean.NN.Theorems.SetBasedNetExcludedEqFalse
public import CORALean.NN.Theorems.SetBasedNetOuterCenterHolds
public import CORALean.NN.Theorems.SetBasedNetRowLowerBoundsLe
public import CORALean.NN.Theorems.ZonotopeContainsAtOfRadii

@[expose] public section

/-!
# A run that splits ReLUs and ends verified proves the property

At every input of a case's box, every polytope of the case has a row above the margin at the real
network's output: the recorded chain traces the network (`ReluLayer.record_traces`,
`CrownNet.tighten_traces`), so what the zonotope, the rows' roots or the search exclude is excluded
(`CrownNet.enclose_containsAt`, `CrownNet.nodeBound_holds`, `CrownNet.crownBab_verified`). The
slots, the slopes, the multipliers and the splits play no part.

## Inputs
* `n` – the inputs
* `L` – the layers
* `gens` – the input dimensions with a generator
* `Φ` – the network over floats
* `round32` – the roundings to binary32
* `lo` – the lower ends of the boxes
* `hi` – their upper ends
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `o` – the options
* `guides` – where the numbers and the neurons split next come from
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
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P : ℕ} {K : Fin P → ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a vector built entry by entry. -/
private theorem CrownBab.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

omit [SoundFloatArithmetic 𝕋] in
/-- Runs that end verified are all verified. -/
private theorem CrownBab.aux_all {α C : Type} (f : α → CrownBab.Verdict C × CrownBab.Counts 𝕋)
    (l : List α) (h : (CrownBab.step_all f l).1 = .verified) (a : α) (ha : a ∈ l) : -- --- CONCL ---
    (f a).1 = .verified := by -- --- PROOF ---
  induction l with
  | nil => simp at ha
  | cons a' l ih =>
    rw [CrownBab.step_all] at h
    split at h
    · rename_i s hs
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hs]
      · exact ih h ha
    · rename_i hne
      exact absurd (Prod.ext h rfl : f a' = (.verified, (f a').2)) (hne _)

/-- A polytope that the rows' roots exclude has a row above the margin; the others stay. -/
private theorem CrownNet.aux_roots {n k : ℕ} (F : CrownNet 𝕋 n k) (A : (p : Fin P) → Mat 𝕋 (K p) k)
    (b : (p : Fin P) → Vec 𝕋 (K p)) (o : CrownBab.Options 𝕋) (x₀ r : Vec 𝕋 n) (opens : List (Fin P))
    (guide : Option (CrownBab.Guide 𝕋)) {x : Vec ℝ n} {y : Vec ℝ k}
    (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j))
    (h : F.Traces x y) {p : Fin P} (hp : p ∈ opens) : -- --- CONCL ---
    (∃ i, toReal o.margin < ∑ j, toReal (A p i j) * y j - toReal (b p i)) ∨
      p ∈ (F.step_roots A b o x₀ r opens guide).1 := by -- --- PROOF ---
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hrow, hnot⟩ := hcon
  apply hnot
  unfold CrownNet.step_roots
  extract_lets rows nodes
  refine List.mem_filter.mpr ⟨hp, ?_⟩
  rw [Bool.not_eq_true', List.any_eq_false]
  intro N hN hany
  -- a row of the polytope above the margin at a node of the root: its bound holds
  obtain ⟨j, -, hj⟩ := List.any_eq_true.mp hany
  rw [Bool.and_eq_true, decide_eq_true_eq] at hj
  have key := F.guidedBound_holds (fun j : Fin rows.length => A rows[j].1 rows[j].2)
    (fun j => b rows[j].1 rows[j].2) x₀ r o hx h o.rootSteps guide 0
      [F.rootNode x₀]
  change List.Forall₂ _ _ nodes at key
  obtain ⟨M, _, ⟨⟨hs, -⟩, hb⟩, hnil, hcons⟩ := List.forall₂_cons_left_iff.mp key
  rw [hcons, List.forall₂_nil_left_iff.mp hnil, List.mem_singleton] at hN
  have hin : F.Meets M.signs x := by
    rw [hs]
    exact F.rootNode_meets x₀ x
  have := (toReal_lt_of_ltStrict hj.2).trans_le (hN ▸ hb hin j)
  exact hrow (hj.1 ▸ (⟨rows[j].2, this⟩ : ∃ i, toReal o.margin <
    ∑ l, toReal (A rows[j].1 i l) * y l - toReal (b rows[j].1 i)))

/-- At the root of a box that holds the input, a polytope of its case has a row above the margin, or
it is left for the search of the recorded chain, which traces the real network. -/
private theorem CrownBab.aux_root (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (slots : List (GraphSlots 𝕋))
    (A : (p : Fin P) → Mat 𝕋 (K p) (ReluLayer.outDim n L))
    (b : (p : Fin P) → Vec 𝕋 (K p)) (pc : Fin P → ℕ)
    (o : CrownBab.VerifyOptions 𝕋) (guides : CrownBab.Guides 𝕋)
    {x r : Vector 𝕋 n} {c : ℕ} {z : Vec ℝ n}
    (hz : ∀ j, |z j - toReal (x.get j)| ≤ toReal (r.get j)) {p : Fin P}
    (hpc : pc p = c) : -- --- CONCL ---
    (∃ i, toReal o.margin <
      ∑ j, toReal (A p i j) * ReluLayer.chainReal n L z j - toReal (b p i)) ∨
    (p ∈ (CrownBab.step_root n L gens slots A b pc o guides x r c).2.2.1 ∧
      (CrownBab.step_root n L gens slots A b pc o guides x r c).1.Traces z
        (ReluLayer.chainReal n L z)) := by -- --- PROOF ---
  unfold CrownBab.step_root
  extract_lets x₀ r₀ Z F₀ F Y lower excluded best opens together
  obtain ⟨β, hβ, hZ⟩ := Zonotope.containsAt_ofRadii gens x r hz
  have h₀ : F₀.Traces z (ReluLayer.chainReal n L z) := ReluLayer.record_traces n L slots _ hβ hZ
  have hF : F.Traces z (ReluLayer.chainReal n L z) := by
    simp only [F]
    split_ifs
    · exact F₀.tighten_traces x₀ r₀ _ _ _ _ hz h₀
    · exact h₀
  by_cases hrow : ∃ i, toReal o.margin <
      ∑ j, toReal (A p i j) * ReluLayer.chainReal n L z j - toReal (b p i)
  · exact Or.inl hrow
  -- no row is above the margin: the zonotope leaves the polytope open
  have hopen : p ∈ opens := by
    obtain ⟨β', hY⟩ := F.enclose_containsAt slots Z hβ hZ hF
    have hget : lower.get p =
        SetBasedNet.rowLowerBounds (fun _ : Fin 1 => A p) (fun _ => b p) Y :=
      CrownBab.aux_get_ofFn _ p
    have : excluded p = false :=
      SetBasedNet.excluded_eq_false (K := K p) (P := 1) (p := 0) o.margin (fun _ => pc p)
        (lower.get p) hpc fun i => by
          rw [hget]
          exact (SetBasedNet.rowLowerBounds_le (fun _ : Fin 1 => A p) (fun _ => b p) _ 0 i
            hY).trans (not_lt.mp fun h => hrow ⟨i, h⟩)
    rw [List.mem_mergeSort, List.mem_filter]
    exact ⟨List.mem_finRange p, by rw [this, Bool.not_false]⟩
  refine Or.inr ⟨?_, hF⟩
  simp only [together]
  split_ifs
  · exact (F.aux_roots A b o.toOptions x₀ r₀ opens (guides.roots c) hz hF hopen).resolve_left hrow
  · exact hopen

/-- Where the search of a polytope ends verified, a row is above the margin. -/
private theorem CrownNet.aux_polytope {n k K : ℕ} {C : Type} (F : CrownNet 𝕋 n k) (A : Mat 𝕋 K k)
    (b : Vec 𝕋 K) (x₀ r : Vec 𝕋 n) (o : CrownBab.VerifyOptions 𝕋)
    (check : List (Vector 𝕋 n) → Option C) (guide : Option (CrownBab.Guide 𝕋))
    (affine : Option (AffineGuide 𝕋)) (next : Option CrownBab.Branching) (q : ℕ)
    (hv : (F.step_polytope q A b x₀ r o check guide affine next).1 = .verified)
    {x : Vec ℝ n} {y : Vec ℝ k}
    (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (h : F.Traces x y) : -- --- CONCL ---
    ∃ i, toReal o.margin < ∑ j, toReal (A i j) * y j - toReal (b i) := by -- --- PROOF ---
  unfold CrownNet.step_polytope at hv
  split at hv
  rename_i done nodes affineBounds hdone
  split at hv
  · -- the search on the affine forms verified the one row
    rename_i ht
    subst ht
    split at hdone
    · rename_i i _ _
      exact ⟨i, F.affineBab_verified _ (A i) (b i) x₀ r o.margin _ affine
        (congrArg Prod.fst hdone) hx h⟩
    · simp at hdone
  · exact F.crownBab_verified A b x₀ r o.toOptions check guide next hv hx h


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verifyCrownBab_verified (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (Φ : Vec 𝕋 n → Vec 𝕋 (ReluLayer.outDim n L)) (round32 : SetBasedNet.Round32 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : (p : Fin P) → Mat 𝕋 (K p) (ReluLayer.outDim n L))
    (b : (p : Fin P) → Vec 𝕋 (K p)) (pc : Fin P → ℕ)
    (o : CrownBab.VerifyOptions 𝕋) (guides : CrownBab.Guides 𝕋)
    (hv : (SetBasedNet.verifyCrownBab n L gens Φ round32 lo hi A b pc o guides).1 = .verified)
    {c : ℕ} {l u : Vec 𝕋 n} (hl : lo[c]? = some l) (hu : hi[c]? = some u) {z : Vec ℝ n}
    (hz : ∀ j, toReal (l j) ≤ z j ∧ z j ≤ toReal (u j)) {p : Fin P}
    (hpc : pc p = c) : -- --- CONCL ---
    ∃ i, toReal o.margin <
      ∑ j, toReal (A p i j) * ReluLayer.chainReal n L z j - toReal (b p i) := by -- --- PROOF ---
  unfold SetBasedNet.verifyCrownBab at hv
  extract_lets boxes slots at hv
  -- the box of the case is one of the run, and holds the input
  have hmem : (SetBasedNet.outerCenter round32 l u, c) ∈ boxes := by
    refine List.mem_map.mpr ⟨((l, u), c), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some]
    exact ⟨hl, hu⟩
  have hbox := CrownBab.aux_all _ _ hv _ hmem
  have hx := SetBasedNet.outerCenter_holds round32 hz
  -- the root excludes the polytope, or its search is verified
  rcases CrownBab.aux_root n L gens slots A b pc o guides hx hpc with h | ⟨hp, ht⟩
  · exact h
  · exact CrownNet.aux_polytope _ (A p) (b p) _ _ o _ _ _ _ _
      (CrownBab.aux_all _ _ hbox p hp) hx ht

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
