module

public import CORALean.NN.Definitions.SetBasedNetSplit
public import CORALean.NN.Operations.ReluLayerEncloseLayer
public import CORALean.NN.Operations.ReluLayerHold
public import CORALean.NN.Operations.ReluLayerOutDim
public import CORALean.NN.Operations.ZonotopeOfRadii
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `ReluLayer.listedSplits`: the splits that a caller lists

The splits of [1, Alg. 1, l. 15] that CORA.cpp chose, by whatever score (`exact_backprop`, a neuron
heuristic, a look-ahead): per batch and open box the split input factors `[g]`, cut at equal
distances in `[-1, 1]`, and the split neurons `[l, i]`, neuron `i` before ReLU `l`, in two pieces at
zero: its sides, which the children remember, or, not remembered, the row of its generators with the
cut `0 - c`. The run is sound at any list (`SetBasedNet.verify_verified`).

## Inputs
* `L` – the layers
* `openSlots` – the neurons whose errors get a generator, from the box's center
* `pieces` – the pieces of an input split
* `pointOnly` – which neuron splits are remembered: none if absent, those without an error
  (CORA.cpp's `remember_point_splits_only`), or all
* `lists` – per batch and open box its splits

## Output
* the choice of splits

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The natural number `m` as a float, by `m` exact additions of one. -/
@[step_of ReluLayer.listedSplits]
def ReluLayer.step_nat : ℕ → 𝕋
  | 0 => zero
  | m + 1 => addUp (ReluLayer.step_nat m) one

/-- The row and the center of every neuron before ReLU `l` of the chain from the input set `Z`, and
whether its error is zero. -/
@[step_of ReluLayer.listedSplits]
def ReluLayer.step_neurons (n : ℕ) (L : List (ReluLayer 𝕋)) (s : List (GraphSlots 𝕋)) (l : ℕ)
    (Z : Zonotope (Vec 𝕋 n)) : Array (Array 𝕋 × 𝕋 × Bool) :=
  match L with
  | [] => #[]
  | L :: rest =>
    if h : L.c = n then
      let X : Zonotope (Vec 𝕋 L.c) := h ▸ Z
      if L.relu && l = 0 then
        let V := ({ L with relu := false } : ReluLayer 𝕋).encloseLayer .all #[] X
        Array.ofFn fun i => (Array.ofFn fun g => V.G g i, V.c i,
          le zero (V.I_error.inf i) && le (V.I_error.sup i) zero)
      else ReluLayer.step_neurons L.m rest (if L.relu then s.tail else s)
        (if L.relu then l - 1 else l) (L.encloseLayer (s.headD .all) #[] X)
    else #[]


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.listedSplits (L : List (ReluLayer 𝕋)) (openSlots : Vector 𝕋 n → List (GraphSlots 𝕋))
    (pieces : ℕ) (pointOnly : Option Bool) (lists : Array (Array (List (List ℕ)))) :
    SetBasedNet.SplitChoice 𝕋 n (ReluLayer.outDim n L) := fun batch j gens x r σ Y =>
  -- the cuts `-1 + i (2 / pieces)` of an input factor
  let cuts : List 𝕋 := (List.range (pieces - 1)).map fun i =>
    addUp (neg one) (mulUp (ReluLayer.step_nat (i + 1))
      (divUp (ReluLayer.step_nat 2) (ReluLayer.step_nat pieces)))
  ((lists.getD batch #[]).getD j []).filterMap fun
    | [g] => some (.form (Array.ofFn fun c : Fin Y.h => if c.val = g then one else zero) cuts)
    | [l, i] => (ReluLayer.step_neurons n (ReluLayer.hold L σ) (openSlots x) l
        (Zonotope.ofRadii gens x r))[i]?.map
        fun (row, c, point) => if pointOnly.any fun only => !only || point then .neuron l i
          else .form row [subUp zero c]
    | _ => none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
