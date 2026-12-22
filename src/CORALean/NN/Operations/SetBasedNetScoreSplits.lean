module

public import CORALean.NN.Definitions.VerifyOptionsFloat
public import CORALean.NN.Definitions.SetBasedNetSplit
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `SetBasedNet.scoreSplits`: the input splits by a score of the box

The splits of [1, Alg. 1, l. 15] as CORA.cpp takes them at `input_split_heuristic` `"input-radius"`,
or `"zono-norm-gradient"` with the slopes held (`exact_backprop` false): the best input factors,
each cut at equal distances in `[-1, 1]`. The run is sound at any splits
(`SetBasedNet.verify_verified`).

## Inputs
* `o` – the options: the score, the pieces and the dimensions split

## Output
* the choice of the splits of an open set, best first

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

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The natural number `m` as a float, by `m` exact additions of one. -/
@[step_of SetBasedNet.scoreSplits]
def SetBasedNet.step_nat : ℕ → 𝕋
  | 0 => zero
  | m + 1 => addUp (SetBasedNet.step_nat m) one

/-- Whether `a` and `b` are equal. -/
@[step_of SetBasedNet.scoreSplits]
def SetBasedNet.step_same (a b : 𝕋) : Bool := le a b && le b a

/-- The held F-radius gradient of the input generators of `Y` (`exact_backprop` false): the
squared length of generator `g` over `r_g ‖G_y‖_F`, zero where `r_g` is zero. -/
@[step_of SetBasedNet.scoreSplits]
def SetBasedNet.step_gradient (o : SetBasedNet.VerifyOptions 𝕋) (Y : Zonotope (Vec 𝕋 k))
    (r : Vector 𝕋 n) : Vector 𝕋 n :=
  let rows : Vector 𝕋 Y.h := Vector.ofFn fun g => sumUp fun j => mulUp (Y.G g j) (Y.G g j)
  let frad := sqrtUp 64 (addUp (sumUp fun g => rows.get g) o.smoothing)
  Vector.ofFn fun g =>
    if SetBasedNet.step_same (r.get g) zero then zero else
      if h : g.val < Y.h then divUp (rows.get ⟨g.val, h⟩) (mulUp (r.get g) frad) else zero

/-- The input factors split, best first: the first `min dims n` by the input radius
`((x + r) - (x - r)) / 2` or by `(|∇| + offset) r`, ties in index order. -/
@[step_of SetBasedNet.scoreSplits]
def SetBasedNet.step_top (o : SetBasedNet.VerifyOptions 𝕋) (Y : Zonotope (Vec 𝕋 k))
    (x r : Vector 𝕋 n) : List (Fin n) :=
  let grad := SetBasedNet.step_gradient o Y r
  let score : Vector 𝕋 n := Vector.ofFn fun j =>
    if o.gradient then mulUp (addUp (absolute (grad.get j)) o.offset) (r.get j)
    else half (subUp (addUp (x.get j) (r.get j)) (subUp (x.get j) (r.get j)))
  ((List.finRange n).mergeSort fun i j => le (score.get j) (score.get i)).take (min o.dims n)


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.scoreSplits (o : SetBasedNet.VerifyOptions 𝕋) : SetBasedNet.SplitChoice 𝕋 n k :=
  fun _ _ gens x r _ Y =>
  if !(1 < o.pieces && 0 < o.dims) then [] else
  -- 1. the cuts `-1 + i (2 / pieces)` of `[-1, 1]`
  let cuts : List 𝕋 := (List.range (o.pieces - 1)).map fun i =>
    addUp (neg one) (mulUp (SetBasedNet.step_nat (i + 1))
      (divUp (SetBasedNet.step_nat 2) (SetBasedNet.step_nat o.pieces)))
  -- 2. the best factors, a unit row each
  let top := SetBasedNet.step_top o Y (Vector.ofFn fun g : Fin gens.length => x.get (gens.get g))
    (Vector.ofFn fun g => r.get (gens.get g))
  top.map fun g => .form (Array.ofFn fun c : Fin Y.h => if c.val = g.val then one else zero) cuts

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
