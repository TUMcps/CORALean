module

public import CORALean.NN.Operations.VerifyCrownBab
public import CORALean.NN.Theorems.CrownNetCrownBabFalsified
public import CORALean.NN.Theorems.SetBasedNetCheckPointsConfirmed

@[expose] public section

/-!
# What a point that the run over ReLU splits reports satisfies

It lies in a case's box and its float output in a polytope of that case, at every
sound dtype: the search reports only what the check confirms (`CrownNet.crownBab_falsified`,
`SetBasedNet.checkPoints_confirmed`).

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
* `f` – the point reported and its output

## Hypotheses
* `hv` – the run reports `f`

## Conclusion
* `f` is a counterexample of a case, for `Φ`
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

omit [SoundFloatArithmetic 𝕋] in
/-- Runs that report a point have one that does. -/
private theorem CrownBab.aux_first {α C : Type} (g : α → CrownBab.Verdict C × CrownBab.Counts 𝕋)
    (l : List α) {f : C} (h : (CrownBab.step_all g l).1 = .falsified f) : -- --- CONCL ---
    ∃ a, (g a).1 = .falsified f := by -- --- PROOF ---
  induction l with
  | nil => simp [CrownBab.step_all] at h
  | cons a l ih =>
    rw [CrownBab.step_all] at h
    split at h
    · exact ih h
    · exact ⟨a, h⟩

omit [SoundFloatArithmetic 𝕋] in
/-- What the search of a polytope reports comes from the search with CROWN's bound: the one on the
affine forms reports none. -/
private theorem CrownNet.aux_falsified {n k K : ℕ} {C : Type} (F : CrownNet 𝕋 n k) (A : Mat 𝕋 K k)
    (b : Vec 𝕋 K) (x r : Vec 𝕋 n) (o : CrownBab.VerifyOptions 𝕋)
    (check : List (Vector 𝕋 n) → Option C) (guide : Option (CrownBab.Guide 𝕋))
    (affine : Option (AffineGuide 𝕋)) (next : Option CrownBab.Branching) {f : C}
    (q : ℕ)
    (h : (F.step_polytope q A b x r o check guide affine next).1 = .falsified f) : -- --- CONCL ---
    (F.crownBab A b x r o.toOptions check guide next).verdict = .falsified f := by -- --- PROOF ---
  unfold CrownNet.step_polytope at h
  split at h
  split at h
  · simp at h
  · exact h


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verifyCrownBab_falsified (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (Φ : Vec 𝕋 n → Vec 𝕋 (ReluLayer.outDim n L)) (round32 : SetBasedNet.Round32 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : (p : Fin P) → Mat 𝕋 (K p) (ReluLayer.outDim n L))
    (b : (p : Fin P) → Vec 𝕋 (K p)) (pc : Fin P → ℕ)
    (o : CrownBab.VerifyOptions 𝕋) (guides : CrownBab.Guides 𝕋)
    (f : Vec 𝕋 n × Vec 𝕋 (ReluLayer.outDim n L))
    (hv : (SetBasedNet.verifyCrownBab n L gens Φ round32 lo hi A b pc o guides).1 =
      .falsified f) : -- --- CONCL ---
    f.2 = Φ f.1 ∧ ∃ l u c, ((l, u), c) ∈ (lo.zip hi).zipIdx ∧
      (∀ i, toReal (l i) ≤ toReal (f.1 i) ∧ toReal (f.1 i) ≤ toReal (u i)) ∧
      ∃ p, pc p = c ∧ ∀ r, ∑ j, toReal (A p r j) * toReal (f.2 j) ≤
        toReal (b p r) := by -- --- PROOF ---
  unfold SetBasedNet.verifyCrownBab at hv
  extract_lets boxes slots at hv
  obtain ⟨⟨⟨x, r⟩, c⟩, h⟩ := CrownBab.aux_first _ _ hv
  obtain ⟨p, hp⟩ := CrownBab.aux_first _ _ h
  obtain ⟨pts, hpts⟩ := CrownNet.crownBab_falsified _ _ _ _ _ _ _ _ _
    (CrownNet.aux_falsified _ _ _ _ _ _ _ _ _ _ _ hp)
  exact SetBasedNet.checkPoints_confirmed Φ round32 lo hi A b pc _ _ f hpts

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
