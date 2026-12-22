module

public import CORALean.NN.Operations.CrownNetFreeze
public import CORALean.NN.Definitions.CrownNetTraces
public import CORALean.NN.Theorems.CrownNetEncloseActHolds
public import CORALean.NN.Theorems.ReluLayerEncloseLayerContainsAt
public import CORALean.NN.Theorems.ReluLayerEncloseLayerGenerators

@[expose] public section

/-!
# The frozen zonotope of a chain holds its values at one choice of weights

For an input of the set and the output that the chain traces to it, there are weights in `[-1, 1]`
at which the zonotope holds the output and every crossing neuron's affine forms hold its input and
its output; the chain at the bounds of the pass traces the output too.

## Inputs
* `F` – the chain
* `s` – the neurons whose errors get a generator
* `Z` – the set of the inputs
* `β` – weights
* `x` – a point of the set
* `y` – its output

## Hypotheses
* `hβ` – the weights lie in `[-1, 1]`
* `hx` – `Z` holds the input at `β`
* `h` – the chain traces `x` to `y`

## Conclusion
* the frozen chain traces `x` to `y`, and its zonotope and its neurons hold their values at
  weights that extend `β`
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A row of a zonotope at more factors whose weights extend its own. -/
private theorem CrownNet.aux_sum {m N : ℕ} (f : Fin m → 𝕋) (hm : m ≤ N) {β β' : ℕ → ℝ}
    (hag : ∀ j < m, β' j = β j) : -- --- CONCL ---
    ∑ g ∈ Finset.range N, toReal ((Array.ofFn f).getD g zero) * β' g =
      ∑ g : Fin m, toReal (f g) * β g := by -- --- PROOF ---
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range d) fun g _ => ?_, add_zero,
    Finset.sum_range]
  · refine Finset.sum_congr rfl fun g _ => ?_
    simp [Array.getD_eq_getD_getElem?, hag g g.2]
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp), Option.getD_none,
      toReal_zero, zero_mul]

/-- The error of a zonotope's point is within the radius. -/
private theorem CrownNet.aux_radius {m : ℕ} {I : Interval (Vec 𝕋 m)} {e : Vec ℝ m}
    (he : e ∈ I.toSet) (i : Fin m) : -- --- CONCL ---
    |e i| ≤ toReal (CrownNet.step_radius I i) := by -- --- PROOF ---
  rw [CrownNet.step_radius, toReal_maximum, toReal_neg, abs_le]
  have h1 : toReal (I.inf i) ≤ e i := (he i).1
  have h2 : e i ≤ toReal (I.sup i) := (he i).2
  constructor
  · linarith [le_max_right (toReal (I.sup i)) (-toReal (I.inf i))]
  · exact h2.trans (le_max_left _ _)

/-- A crossing neuron of a layer holds its value. -/
private theorem CrownNet.aux_neuron {m N : ℕ} {I : Interval (Vec 𝕋 m)} {V Y : Zonotope (Vec 𝕋 m)}
    {β₀ β₁ β : ℕ → ℝ} {v y : Vec ℝ m} (hV : V.ContainsAt (fun j => β₀ j.1) v)
    (hY : Y.ContainsAt (fun j => β₁ j.1) y) (hVY : V.h ≤ Y.h) (hYN : Y.h ≤ N)
    (h₀ : ∀ j < V.h, β₁ j = β₀ j) (h₁ : ∀ j < Y.h, β j = β₁ j) {i : Fin m}
    (hI : toReal (I.inf i) ≤ v i ∧ v i ≤ toReal (I.sup i)) (hl : toReal (I.inf i) ≤ 0)
    (hy : y i = Real.relu (v i)) : -- --- CONCL ---
    (CrownNet.step_neuron I V Y i).Holds N β (v i) := by -- --- PROOF ---
  obtain ⟨-, eV, heV, hv⟩ := hV
  obtain ⟨-, eY, heY, hy'⟩ := hY
  refine ⟨⟨hI.1, hI.2, hl⟩, ?_, ?_⟩
  · rw [show (CrownNet.step_neuron I V Y i).rowIn = Array.ofFn fun g => V.G g i from rfl,
      CrownNet.aux_sum _ (hVY.trans hYN) fun j hj => (h₁ j (hj.trans_le hVY)).trans (h₀ j hj)]
    have he : v i - (toReal (V.c i) + ∑ g, toReal (V.G g i) * β₀ g) = eV i := by
      rw [hv i]
      ring
    exact (congrArg abs he).trans_le (CrownNet.aux_radius heV i)
  · rw [show (CrownNet.step_neuron I V Y i).rowOut = Array.ofFn fun g => Y.G g i from rfl,
      CrownNet.aux_sum _ hYN h₁, ← hy]
    have he : y i - (toReal (Y.c i) + ∑ g, toReal (Y.G g i) * β₁ g) = eY i := by
      rw [hy' i]
      ring
    exact (congrArg abs he).trans_le (CrownNet.aux_radius heY i)


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.freeze_holds (F : CrownNet 𝕋 n k) (s : List (GraphSlots 𝕋))
    (Z : Zonotope (Vec 𝕋 n)) {β : ℕ → ℝ} {x : Vec ℝ n} {y : Vec ℝ k} (hβ : ∀ j, |β j| ≤ 1)
    (hx : Z.ContainsAt (fun j => β j.1) x) (h : F.Traces x y) : -- --- CONCL ---
    (F.freeze s Z).net.Traces x y ∧ Z.h ≤ (F.freeze s Z).set.h ∧
      ∃ β' : ℕ → ℝ, (∀ j, |β' j| ≤ 1) ∧ (∀ j < Z.h, β' j = β j) ∧
        (F.freeze s Z).set.ContainsAt (fun j => β' j.1) y ∧
        ∀ L ∈ (F.freeze s Z).neurons, ∀ (i : ℕ) (ν : FactorNeuron 𝕋), L[i]? = some (some ν) →
          ∃ v, ν.Holds (F.freeze s Z).set.h β' v := by -- --- PROOF ---
  induction F generalizing s β with
  | nil => exact ⟨h, le_rfl, β, hβ, fun _ _ => rfl, h ▸ hx, fun _ h => by simp [freeze] at h⟩
  | linear W b rest ih =>
    obtain ⟨hh, β₁, hβ₁, hag, hmem⟩ :=
      (⟨_, _, W, b, false, fun _ => false⟩ : ReluLayer 𝕋).encloseLayer_containsAt .all #[] Z hβ hx
    obtain ⟨ht, hh', β', hβ', hag', hY, hN⟩ := ih s _ hβ₁ hmem h
    exact ⟨ht, hh.trans hh', β', hβ',
      fun j hj => (hag' j (hj.trans_le hh)).trans (hag j hj), hY, hN⟩
  | split m rest ih => exact ih s Z hβ hx h
  | act p l u sl bl su bu rest ih =>
    obtain ⟨hI, hh, β₁, hβ₁, hag, hmem⟩ :=
      CrownNet.encloseAct_holds p l u (s.headD .all) Z hβ hx h.1
    obtain ⟨ht, hh', β', hβ', hag', hY, hN⟩ := ih s.tail _ hβ₁ hmem h.2
    refine ⟨⟨hI, ht⟩, hh.trans hh', β', hβ',
      fun j hj => (hag' j (hj.trans_le hh)).trans (hag j hj), hY, ?_⟩
    intro L hL i ν hν
    rcases List.mem_cons.mp hL with rfl | hL
    · -- a neuron of this layer
      rw [Array.getElem?_ofFn] at hν
      split_ifs at hν with hi hc
      · simp only [Option.some.injEq] at hν
        subst hν
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hl := (toReal_lt_of_ltStrict hc.1.2).le
        rw [toReal_zero] at hl
        exact ⟨x ⟨i, hi⟩, CrownNet.aux_neuron hx hmem hh hh' hag hag' (hI ⟨i, hi⟩) hl
          (by simp [Real.reluUnless, hc.1.1])⟩
      · simp at hν
    · exact hN L hL i ν hν

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
