module

public import CORALean.NN.Operations.ReluLayerEncloseLayer
public import CORALean.NN.Operations.ReluLayerOutDim
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Operations.Materialise

@[expose] public section

/-!
# The gradient of the slopes of the zonotope's ReLU lines

CORA.cpp's `priv_alpha_gradients`: the derivatives of a function of the output zonotope with respect
to the slopes of its crossing neurons, by the reverse pass through `ReluLayer.encloseChain`. A line
of slope `a` has the offset and the error `h / 2`, `h = max(-a l, u - a u)`, so the slope moves the
center, the generators and `h`; the bounds `l`, `u` move with the set before them. Only tuning: any
slopes are sound. `ReluChain.slopeGradientFloat` is its enclosure.

## Inputs
* `n` – the inputs
* `L` – the layers
* `α` – the slopes, one entry per ReLU layer
* `Z` – the input set
* `gc` – the derivatives in the output's center
* `gG` – the derivatives in its generators

## Output
* the gradient, one entry per ReLU layer
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Entry `(i, j)` of the rows `M`, zero beyond them. -/
@[step_of ReluLayer.slopeGradient]
def ReluLayer.step_entry (M : Array (Array 𝕋)) (i j : ℕ) : 𝕋 := (M.getD i #[]).getD j zero

/-- Per layer its weights as rows, its inputs and, where a ReLU follows, the set before it: center,
generators, bounds, the slopes and the neurons carried on. -/
@[step_of ReluLayer.slopeGradient]
def ReluLayer.step_forward (n : ℕ) (L : List (ReluLayer 𝕋)) (α : List (Array 𝕋))
    (Z : Zonotope (Vec 𝕋 n)) : List (Array (Array 𝕋) × ℕ ×
      Option (Array 𝕋 × Array (Array 𝕋) × Array 𝕋 × Array 𝕋 × Array 𝕋 × Array Bool)) :=
  match L with
  | [] => []
  | L :: rest =>
    if h : L.c = n then
      let X : Zonotope (Vec 𝕋 L.c) := h ▸ Z
      let W := Array.ofFn fun i => Array.ofFn (L.W i)
      if L.relu then
        let Y := ({ L with relu := false } : ReluLayer 𝕋).encloseLayer .all #[] X
        let I := Y.interval
        (W, L.c, some (Array.ofFn Y.c, Array.ofFn fun g => Array.ofFn (Y.G g), Array.ofFn I.inf,
            Array.ofFn I.sup, α.headD #[], Array.ofFn L.pass)) ::
          ReluLayer.step_forward L.m rest α.tail (L.encloseLayer .all (α.headD #[]) X)
      else (W, L.c, none) :: ReluLayer.step_forward L.m rest α (L.encloseLayer .all #[] X)
    else []

/-- The derivatives back through a ReLU layer's lines: in the center and the generators before it,
from those after it, whose last generators are the lines' errors; and the slopes' gradient. -/
@[step_of ReluLayer.slopeGradient]
def ReluLayer.step_reverse (c : Array 𝕋) (G : Array (Array 𝕋)) (l u a : Array 𝕋) (pass : Array Bool)
    (gc : Array 𝕋) (gG : Array (Array 𝕋)) : Array 𝕋 × Array (Array 𝕋) × Array 𝕋 :=
  let at' (v : Array 𝕋) (i : ℕ) : 𝕋 := v.getD i zero
  -- 1. where the neuron crosses zero, its slope, and whether `-a l` is the larger end
  let carried (i : ℕ) : Bool := pass.getD i false
  let cross (i : ℕ) : Bool := !carried i && ltStrict zero (at' u i) && ltStrict (at' l i) zero
  let slope (i : ℕ) : 𝕋 :=
    if cross i then at' a i else if !carried i && ltStrict (at' l i) zero then zero else one
  let left (i : ℕ) : Bool :=
    le (subUp (at' u i) (mulUp (at' a i) (at' u i))) (neg (mulUp (at' a i) (at' l i)))
  -- 2. the derivatives in the slope and in the error `h / 2`
  let gm := Array.ofFn fun i : Fin c.size => addUp (mulUp (at' gc i) c[i])
    (sumUp fun g : Fin G.size => mulUp (ReluLayer.step_entry gG g i) (ReluLayer.step_entry G g i))
  -- the errors' generators are the layer's own neurons', in order
  let place := (Array.range c.size).map fun i => ((List.range i).countP fun j => !carried j)
  let reach (i : ℕ) : 𝕋 :=
    if carried i then zero else ReluLayer.step_entry gG (G.size + place.getD i 0) i
  -- 3. the slopes' gradient: through the center and the generators, and through `h`
  let ga := Array.ofFn fun i : Fin c.size => if cross i then
    addUp (at' gm i) (half (mulUp (addUp (at' gc i) (reach i))
      (if left i then neg (at' l i) else neg (at' u i)))) else zero
  -- 4. the derivatives in the bounds, which move `h` at its larger end
  let bound (d : 𝕋) (i : ℕ) : 𝕋 := addUp (mulUp (at' gc i) d) (mulUp (reach i) d)
  let gl (i : ℕ) : 𝕋 := bound (if cross i && left i then half (neg (at' a i)) else zero) i
  let gu (i : ℕ) : 𝕋 := bound (if cross i && !left i then half (subUp one (at' a i)) else zero) i
  -- 5. the derivatives before the layer: `l = c - Σ|G|`, `u = c + Σ|G|`
  (Array.ofFn fun i : Fin c.size =>
      addUp (addUp (mulUp (at' gc i) (slope i)) (gl i)) (gu i),
    Array.ofFn fun g : Fin G.size => Array.ofFn fun i : Fin c.size =>
      let e := ReluLayer.step_entry G g i
      addUp (mulUp (slope i) (ReluLayer.step_entry gG g i))
        (mulUp (if ltStrict zero e then one else if ltStrict e zero then neg one else zero)
          (subUp (gu i) (gl i))), ga)


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.slopeGradient (n : ℕ) (L : List (ReluLayer 𝕋)) (α : List (Array 𝕋))
    (Z : Zonotope (Vec 𝕋 n)) (gc : Array 𝕋) (gG : Array (Array 𝕋)) : List (Array 𝕋) :=
  -- from the last layer back: the activation, then the layer's map transposed
  ((ReluLayer.step_forward n L α Z).foldr (fun (W, m, line) (gc, gG, grads) =>
    let (gc, gG, grads) := match line with
      | none => (gc, gG, grads)
      | some (c, G, l, u, a, pass) =>
        let (gc, gG, g) := ReluLayer.step_reverse c G l u a pass gc gG
        (gc, gG, g :: grads)
    let back := fun (g : Array 𝕋) => Array.ofFn fun j : Fin m =>
      sumUp fun i : Fin W.size => mulUp (g.getD i zero) (ReluLayer.step_entry W i j)
    (back gc, gG.map back, grads)) (gc, gG, [])).2.2

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
