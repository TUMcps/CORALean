module

public import CORALean.NN.Operations.CrownNetGuidedBound
public import CORALean.NN.Theorems.CrownNetNodeBoundHolds

@[expose] public section

/-!
# The bounds of a batch of nodes hold, wherever their slopes and multipliers come from

`CrownNet.nodeBound_holds`: a guide changes neither a node's splits nor its best bounds.

## Inputs
* `F` – the chain, its activations ReLUs
* `A` – the rows
* `b` – their offsets
* `x₀` – the box's center
* `r` – the box's radius
* `o` – the options
* `x` – a point of the box
* `y` – the chain's output there
* `steps` – the run's own steps
* `guide` – where the slopes and multipliers come from
* `first` – the number of the first node
* `nodes` – the nodes

## Hypotheses
* `hx` – `x` lies in the box
* `h` – the chain maps `x` to `y` within its bounds

## Conclusion
* each node comes back with its splits and its best bounds, and its rows' bounds hold at `x` if its
  splits do
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k K : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.guidedBound_holds (F : CrownNet 𝕋 n k) (A : Mat 𝕋 K k) (b : Vec 𝕋 K)
    (x₀ r : Vec 𝕋 n) (o : CrownBab.Options 𝕋) {x : Vec ℝ n} {y : Vec ℝ k}
    (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (h : F.Traces x y) (steps : ℕ)
    (guide : Option (CrownBab.Guide 𝕋)) (first : ℕ)
    (nodes : List (CrownBab.Node 𝕋 n K)) : -- --- CONCL ---
    List.Forall₂ (fun N M : CrownBab.Node 𝕋 n K => (M.signs = N.signs ∧ M.best = N.best) ∧
      (F.Meets M.signs x → ∀ i, toReal (M.rows.get i).best ≤
        ∑ j, toReal (A i j) * y j - toReal (b i)))
      nodes (F.guidedBound A b x₀ r o steps guide first nodes) := by -- --- PROOF ---
  cases guide with
  | none => exact F.nodeBound_holds A b x₀ r o hx h steps nodes
  | some g =>
    have key := F.nodeBound_holds A b x₀ r o hx h 0 (nodes.zipIdx.map fun (N, j) =>
      { N with rows := Vector.ofFn fun i =>
          let (α, β) := g (first + j) i.val
          { N.rows.get i with
            α := α.map (·.map clampUnit)
            β := β.map (·.map (maximum · zero)) } })
    rw [CrownNet.guidedBound]
    rw [List.forall₂_iff_get] at key ⊢
    refine ⟨by simpa using key.1, fun i h₁ h₂ => ?_⟩
    simpa using key.2 i (by simpa using h₁) h₂

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
