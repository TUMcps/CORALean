module

public import CORALean.NN.Definitions.ReluLayerFloat
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The input dimensions that get a generator

CORA.cpp's `aux_input_dims` with `input_generator_heuristic` `"zono-norm-gradient"`: the dimensions
of the largest radius times the gradient of the F-radius of the output's interval, which runs
through the layers by its center and radius. Only a choice: no enclosure rests on it.

## Inputs
* `n` – the inputs
* `L` – the layers
* `q` – the number of generators
* `smoothing` – what the squared F-radius is raised by
* `offset` – what the gradient's absolute value is raised by
* `x` – the box's center
* `r` – the box's radius

## Output
* the dimensions, the best first
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The gradient of the F-radius of the output's interval in the ends of the interval `[lo, hi]`. -/
@[step_of ReluLayer.inputGenerators]
def ReluLayer.step_ends (smoothing : 𝕋) (n : ℕ) :
    List (ReluLayer 𝕋) → Vector 𝕋 n → Vector 𝕋 n → Vector 𝕋 n × Vector 𝕋 n
  | [], lo, hi =>
    let width := Vector.ofFn fun j => subUp (hi.get j) (lo.get j)
    let frad := sqrtUp 64 (addUp (sumUp fun j => mulUp (width.get j) (width.get j)) smoothing)
    let g := width.map (divUp · frad)
    (g.map neg, g)
  | L :: rest, lo, hi =>
    if h : L.c = n then
      -- 1. the interval through the map, by its center and radius, and the ReLU
      let mid : Vector 𝕋 n := Vector.ofFn fun j => half (addUp (lo.get j) (hi.get j))
      let rad : Vector 𝕋 n := Vector.ofFn fun j => half (subUp (hi.get j) (lo.get j))
      let c : Vector 𝕋 L.m := Vector.ofFn fun i =>
        addUp (dotUp (L.W i) fun j => mid.get (Fin.cast h j)) (L.b i)
      let s : Vector 𝕋 L.m := Vector.ofFn fun i =>
        dotUp (fun j => absolute (L.W i j)) fun j => rad.get (Fin.cast h j)
      let l : Vector 𝕋 L.m := Vector.ofFn fun i => subUp (c.get i) (s.get i)
      let u : Vector 𝕋 L.m := Vector.ofFn fun i => addUp (c.get i) (s.get i)
      let act (v : Vector 𝕋 L.m) := if L.relu then
        Vector.ofFn fun i => if L.pass i then v.get i else maximum (v.get i) zero else v
      let (gl, gu) := ReluLayer.step_ends smoothing L.m rest (act l) (act u)
      -- 2. back through the ReLU's derivative at the ends, and the map
      let on (v g : Vector 𝕋 L.m) : Vector 𝕋 L.m := Vector.ofFn fun i =>
        if L.relu && !L.pass i && !ltStrict zero (v.get i) then zero else g.get i
      let gl := on l gl
      let gu := on u gu
      let gm : Vector 𝕋 n := Vector.ofFn fun j => half (dotUp
        (fun i => addUp (gl.get i) (gu.get i)) fun i => L.W i (Fin.cast h.symm j))
      let gr : Vector 𝕋 n := Vector.ofFn fun j => half (dotUp
        (fun i => subUp (gu.get i) (gl.get i)) fun i => absolute (L.W i (Fin.cast h.symm j)))
      (Vector.ofFn fun j => subUp (gm.get j) (gr.get j),
        Vector.ofFn fun j => addUp (gm.get j) (gr.get j))
    else (lo, hi)


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.inputGenerators (n : ℕ) (L : List (ReluLayer 𝕋)) (q : ℕ) (smoothing offset : 𝕋)
    (x r : Vector 𝕋 n) : List (Fin n) :=
  -- 1. the gradient in the interval's center and radius, back to the ends
  let (lo, hi) := ReluLayer.step_ends smoothing n L (Vector.ofFn fun j => subUp (x.get j) (r.get j))
    (Vector.ofFn fun j => addUp (x.get j) (r.get j))
  let grad := Vector.ofFn fun j => subUp (hi.get j) (lo.get j)
  -- 2. the dimensions by their scores
  let score := Vector.ofFn fun j => mulUp (addUp (absolute (grad.get j)) offset) (r.get j)
  ((List.finRange n).mergeSort fun i j => le (score.get j) (score.get i)).take q

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
