module

public import CORALean.NN.Definitions.ReluLayerHoldsSide
public import CORALean.NN.Operations.ReluLayerHold
public import CORALean.NN.Theorems.ReluLayerHoldOutDim

@[expose] public section

/-!
# Held neurons keep the network on their sides

At a point on every side of `σ`, the chain with the neurons of `σ` held (`ReluLayer.hold`) has the
outputs of the chain, and the point is on every side of a neuron of the held chain that it is on in
the chain: a held neuron's input is what it was, or zero.

## Inputs
* `n` – the inputs of the network
* `L` – the layers
* `σ` – the sides that hold
* `z` – a point of the input space

## Hypotheses
* `hz` – `z` is on every side of `σ`

## Conclusion
* the held chain has the chain's output at `z`, and `z` keeps its sides
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The inputs of the neurons of a layer. -/
private noncomputable def ReluLayer.aux_pre (L : ReluLayer 𝕋) (z : Vec ℝ L.c) : Vec ℝ L.m :=
  fun i => ∑ j, toReal (L.W i j) * z j + toReal (L.b i)

/-- The outputs of a ReLU layer. -/
private noncomputable def ReluLayer.aux_post (L : ReluLayer 𝕋) (z : Vec ℝ L.c) : Vec ℝ L.m :=
  fun i => Real.reluUnless (L.pass i) (L.aux_pre z i)

/-- The input of a neuron of a held layer: what it was, or zero where it is held at most zero. -/
private theorem ReluLayer.aux_heldPre (L : ReluLayer 𝕋) (S : List (ℕ × Bool)) (z : Vec ℝ L.c)
    (i : Fin L.m) : -- --- CONCL ---
    (L.step_holdLayer S).aux_pre z i =
      if L.pass i = false ∧ (i.val, false) ∈ S then 0 else L.aux_pre z i := by -- --- PROOF ---
  have h : (Vector.ofFn fun i : Fin L.m => !L.pass i && S.contains (i.val, false)).get i =
      (!L.pass i && S.contains (i.val, false)) := by simp [Vector.get]
  simp only [ReluLayer.aux_pre, ReluLayer.step_holdLayer, h]
  by_cases hc : L.pass i = false ∧ (i.val, false) ∈ S
  · simp [hc.1, hc.2, toReal_zero]
  · rw [if_neg hc, if_neg (by simpa using hc)]
    simp only [if_neg (show ¬((!L.pass i && S.contains (i.val, false)) = true) by simpa using hc)]
    rfl

/-- The outputs of a held layer at a point on the sides `S`. -/
private theorem ReluLayer.aux_heldPost (L : ReluLayer 𝕋) (S : List (ℕ × Bool)) (z : Vec ℝ L.c)
    (h : ∀ i : Fin L.m, L.pass i = false → ∀ s, (i.val, s) ∈ S →
      if s then 0 ≤ L.aux_pre z i else L.aux_pre z i ≤ 0) : -- --- CONCL ---
    (L.step_holdLayer S).aux_post z = L.aux_post z := by -- --- PROOF ---
  funext i
  have hp : (L.step_holdLayer S).pass i = (L.pass i || S.contains (i.val, true)) := by
    simp [ReluLayer.step_holdLayer, Vector.get]
  simp only [ReluLayer.aux_post]
  rw [ReluLayer.aux_heldPre L S z i, hp]
  cases hpi : L.pass i
  · by_cases hf : (i.val, false) ∈ S
    · -- held at most zero: its output is zero
      have := h i hpi false hf
      simp only [Bool.false_eq_true, if_false] at this
      simp [hf, Real.reluUnless, Real.relu, this]
    · by_cases ht : (i.val, true) ∈ S
      · -- held at least zero: its output is its input
        have := h i hpi true ht
        simp only [if_true] at this
        simp [hf, ht, Real.reluUnless, Real.relu, this]
      · simp [hf, ht]
  · simp

/-- A layer that fits, then the rest of the chain. -/
private theorem ReluLayer.aux_chain (L : ReluLayer 𝕋) (rest : List (ReluLayer 𝕋))
    (z : Vec ℝ L.c) : -- --- CONCL ---
    HEq (ReluLayer.chainReal L.c (L :: rest) z)
      (ReluLayer.chainReal L.m rest (if L.relu then L.aux_post z else
        L.aux_pre z)) := by -- --- PROOF ---
  rw [ReluLayer.chainReal, dif_pos rfl]
  exact cast_heq _ _

/-- A side at a layer that fits: of its own neurons at a ReLU, else of the rest of the chain. -/
private theorem ReluLayer.aux_side (L : ReluLayer 𝕋) (rest : List (ReluLayer 𝕋))
    (a : SetBasedNet.Side) (z : Vec ℝ L.c) : -- --- CONCL ---
    ReluLayer.HoldsSide L.c (L :: rest) a z = (if L.relu then
      if a.1 = 0 then ∀ hi : a.2.1 < L.m, L.pass ⟨a.2.1, hi⟩ = false →
        if a.2.2 then 0 ≤ L.aux_pre z ⟨a.2.1, hi⟩ else L.aux_pre z ⟨a.2.1, hi⟩ ≤ 0
      else ReluLayer.HoldsSide L.m rest (a.1 - 1, a.2) (L.aux_post z)
      else ReluLayer.HoldsSide L.m rest a (L.aux_pre z)) := by -- --- PROOF ---
  rw [ReluLayer.HoldsSide, dif_pos rfl]
  rfl

/-- A layer that does not fit ends the chain, and says nothing of the sides. -/
private theorem ReluLayer.aux_ends {n : ℕ} {L : ReluLayer 𝕋} (h : L.c ≠ n)
    (rest : List (ReluLayer 𝕋)) (z : Vec ℝ n) : -- --- CONCL ---
    HEq (ReluLayer.chainReal n (L :: rest) z) z ∧
      ∀ a, ReluLayer.HoldsSide n (L :: rest) a z := by -- --- PROOF ---
  constructor
  · rw [ReluLayer.chainReal, dif_neg h]
    exact cast_heq _ _
  · intro a
    rw [ReluLayer.HoldsSide, dif_neg h]
    trivial

/-- Both statements, the first up to the outputs' type. -/
private theorem ReluLayer.aux_hold (n : ℕ) (L : List (ReluLayer 𝕋)) (σ : List SetBasedNet.Side)
    (z : Vec ℝ n) (hz : ∀ a ∈ σ, ReluLayer.HoldsSide n L a z) : -- --- CONCL ---
    HEq (ReluLayer.chainReal n (ReluLayer.hold L σ) z) (ReluLayer.chainReal n L z) ∧
      ∀ a, ReluLayer.HoldsSide n L a z →
        ReluLayer.HoldsSide n (ReluLayer.hold L σ) a z := by -- --- PROOF ---
  induction L generalizing n σ with
  | nil => exact ⟨HEq.rfl, fun _ _ => trivial⟩
  | cons L rest ih =>
    by_cases he : σ.isEmpty = true
    · rw [show ReluLayer.hold (L :: rest) σ = L :: rest by rw [ReluLayer.hold, if_pos he]]
      exact ⟨HEq.rfl, fun _ h => h⟩
    cases hr : L.relu
    · -- a linear layer
      have e : ReluLayer.hold (L :: rest) σ = L :: ReluLayer.hold rest σ := by
        rw [ReluLayer.hold, if_neg he, if_neg (by simp [hr])]
      rw [e]
      by_cases h : L.c = n
      swap
      · have h₁ := ReluLayer.aux_ends h (ReluLayer.hold rest σ) z
        exact ⟨h₁.1.trans (ReluLayer.aux_ends h rest z).1.symm, fun a _ => h₁.2 a⟩
      subst h
      have hrest := ih L.m σ (L.aux_pre z) fun a ha => by
        simpa [L.aux_side, hr] using hz a ha
      constructor
      · refine (L.aux_chain _ z).trans (HEq.trans ?_ (L.aux_chain rest z).symm)
        simpa [hr] using hrest.1
      · intro a ha
        rw [L.aux_side] at ha ⊢
        simp only [hr, Bool.false_eq_true, if_false] at ha ⊢
        exact hrest.2 a ha
    · -- a ReLU layer: the sides of its neurons, and those of the layers after it
      set S := σ.filterMap fun a => if a.1 = 0 then some a.2 else none with hS
      set τ := σ.filterMap fun a => if a.1 = 0 then none else some (a.1 - 1, a.2) with hτ
      have e : ReluLayer.hold (L :: rest) σ = L.step_holdLayer S :: ReluLayer.hold rest τ := by
        rw [ReluLayer.hold, if_neg he, if_pos hr]
      rw [e]
      by_cases h : L.c = n
      swap
      · have h₁ := ReluLayer.aux_ends (L := L.step_holdLayer S) h (ReluLayer.hold rest τ) z
        exact ⟨h₁.1.trans (ReluLayer.aux_ends h rest z).1.symm, fun a _ => h₁.2 a⟩
      subst h
      -- the held layer has the layer's outputs, and the sides after it hold
      have hr' : (L.step_holdLayer S).relu = true := hr
      have hpost : (L.step_holdLayer S).aux_post z = L.aux_post z :=
        L.aux_heldPost S z fun i hp s hs => by
          obtain ⟨⟨l, a⟩, ha, hs⟩ := List.mem_filterMap.mp hs
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          have := hz _ ha
          rw [L.aux_side, if_pos hr, if_pos rfl] at this
          exact this i.2 hp
      have hrest := ih L.m τ (L.aux_post z) fun a ha => by
        obtain ⟨⟨l, a⟩, ha', hs⟩ := List.mem_filterMap.mp ha
        simp only [Option.ite_none_left_eq_some, Option.some.injEq] at hs
        obtain ⟨hl, rfl⟩ := hs
        have := hz _ ha'
        rwa [L.aux_side, if_pos hr, if_neg hl] at this
      constructor
      · refine ((L.step_holdLayer S).aux_chain _ z).trans
          (HEq.trans ?_ (L.aux_chain rest z).symm)
        rw [if_pos hr', if_pos hr, hpost]
        exact hrest.1
      · -- a side of the layer's own neurons, or of the rest
        rintro ⟨l, i, s⟩ ha
        rw [L.aux_side, if_pos hr] at ha
        refine ((L.step_holdLayer S).aux_side _ _ z).mpr ?_
        rw [if_pos hr']
        by_cases hl : l = 0
        · rw [if_pos hl] at ha ⊢
          intro hi hp
          -- a neuron not carried on in the held layer is not in the layer
          have hpi : L.pass ⟨i, hi⟩ = false := by
            have : (L.step_holdLayer S).pass ⟨i, hi⟩ =
                (L.pass ⟨i, hi⟩ || S.contains (i, true)) := by
              simp [ReluLayer.step_holdLayer, Vector.get]
            rw [this] at hp
            exact (Bool.or_eq_false_iff.mp hp).1
          have h₁ := ha hi hpi
          have h₂ := L.aux_heldPre S z ⟨i, hi⟩
          refine (congrArg (fun v : ℝ => if s then 0 ≤ v else v ≤ 0) h₂).mpr ?_
          dsimp only at h₁ ⊢
          split_ifs at h₁ ⊢
          · exact le_rfl
          · exact h₁
          · exact le_rfl
          · exact h₁
        · rw [if_neg hl] at ha ⊢
          rw [hpost]
          exact hrest.2 _ ha


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.hold_chainReal (n : ℕ) (L : List (ReluLayer 𝕋)) (σ : List SetBasedNet.Side)
    {z : Vec ℝ n} (hz : ∀ a ∈ σ, ReluLayer.HoldsSide n L a z) : -- --- CONCL ---
    cast (by rw [ReluLayer.hold_outDim]) (ReluLayer.chainReal n (ReluLayer.hold L σ) z) =
        ReluLayer.chainReal n L z ∧
      ∀ a, ReluLayer.HoldsSide n L a z →
        ReluLayer.HoldsSide n (ReluLayer.hold L σ) a z := by -- --- PROOF ---
  obtain ⟨h₁, h₂⟩ := ReluLayer.aux_hold n L σ z hz
  exact ⟨eq_of_heq ((cast_heq _ _).trans h₁), h₂⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
