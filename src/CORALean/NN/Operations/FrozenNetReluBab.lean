module

public import CORALean.NN.Definitions.FrozenNet
public import CORALean.NN.Definitions.ReluBab
public import CORALean.NN.Operations.Basic
public import CORALean.NN.Operations.WeakDualBound
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The branch and bound of ReLU splits on a frozen zonotope

CORA.cpp's `aux_relu_bab_polytope`: over the factors of one zonotope a split neuron meets its side
of zero and `ReLU(v) = 0` or `ReLU(v) = v`, an unsplit crossing one the three faces of its
triangle. Per row of the polytope, weak duality on these rows bounds it at any multipliers
(`weakDualBound`, the order of `priv_dual_lower_phases`), and a node is closed when a row's bound
exceeds the margin. The polytope is excluded when every node is closed or its two children are.

## Inputs
* `R` – the frozen chain
* `A` – the rows of the polytope
* `b` – their offsets
* `margin` – what a row's bound must exceed
* `faces` – the unsplit neurons of a node with faces, at most
* `guide` – the order of the splits and the multipliers

## Output
* whether the polytope is excluded, the counts and the bounds
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k K : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The three rows of a neuron on a side of zero, or unsplit (`none`): the block of CORA.cpp's
certificate, the coefficients and the offset, the errors at their worst. -/
@[step_of FrozenNet.reluBab]
def FactorNeuron.step_rows (q : ℕ) (ν : FactorNeuron 𝕋) (slope : 𝕋) (side : Option Bool) :
    List (ℕ × (Fin q → Bracket 𝕋) × 𝕋) :=
  let v (g : Fin q) := Bracket.point (ν.rowIn.getD g.val zero)
  let y (g : Fin q) := Bracket.point (ν.rowOut.getD g.val zero)
  -- `v - y ≤ 0` and `-y ≤ 0`
  let above := addUp (addUp (addUp (neg ν.cIn) ν.rIn) ν.cOut) ν.rOut
  let out := addUp ν.cOut ν.rOut
  match side with
  | some false => -- `v ≤ 0`, `y ≤ 0`, `-y ≤ 0`
    [(0, v, addUp (neg ν.cIn) ν.rIn), (2, y, addUp (neg ν.cOut) ν.rOut), (3, fun g => -y g, out)]
  | some true => -- `-v ≤ 0`, `y - v ≤ 0`, `v - y ≤ 0`
    [(1, fun g => -v g, addUp ν.cIn ν.rIn), (4, fun g => y g - v g,
      addUp (addUp (addUp ν.cIn ν.rIn) (neg ν.cOut)) ν.rOut), (5, fun g => v g - y g, above)]
  | none => -- `-y ≤ 0`, `v - y ≤ 0`, and the chord `y - s v ≤ max(-s l, u - s u)`
    let chord := maximum (neg (mulDown slope ν.l)) (subUp ν.u (mulDown slope ν.u))
    [(3, fun g => -y g, out), (5, fun g => v g - y g, above),
      (6, fun g => y g - Bracket.point slope * v g, addUp (addUp (addUp (addUp (mulUp slope ν.cIn)
        (mulUp slope ν.rIn)) (neg ν.cOut)) ν.rOut) chord)]

/-- The bound of a row `w β + base` at the node `path`: the first `count` neurons of `N`, the split
ones on their sides, at the multipliers above zero, in the order of the certificate's blocks. -/
@[step_of FrozenNet.reluBab]
def FrozenNet.step_bound {q : ℕ} (w : Vector (Bracket 𝕋) q) (base : 𝕋)
    (N : Array (FactorNeuron 𝕋 × 𝕋)) (count : ℕ) (path : List Bool) (mult : ℕ → 𝕋 × 𝕋 × 𝕋) : 𝕋 :=
  let rows := (List.range count).flatMap fun j => match N[j]? with
    | none => []
    | some (ν, slope) => List.zipWith (fun m (block, C, d) => (block, m, C, d))
      [(mult j).1, (mult j).2.1, (mult j).2.2] (ν.step_rows q slope path[j]?)
  let used := rows.filter fun R => ltStrict zero R.2.1
  addDown base (weakDualBound w.get
    ((List.range 7).flatMap fun block => (used.filter (·.1 = block)).map (·.2)))

/-- The node `path` and those below it, at most `fuel` splits more: closed by the bound of a row, or
by its children, the next neuron at most zero first. -/
@[step_of FrozenNet.reluBab]
def FrozenNet.step_search (bounds : List Bool → (ℕ → ℕ → 𝕋 × 𝕋 × 𝕋) → List 𝕋) (margin : 𝕋)
    (node : List Bool → Option (ℕ → ℕ → 𝕋 × 𝕋 × 𝕋)) (fuel : ℕ) (path : List Bool) :
    ReluBab.Run 𝕋 :=
  match node path with
  | none => ⟨false, 0, 0, []⟩
  | some mult =>
    let low := bounds path mult
    let best := (SetBasedNet.largest low).toList
    if low.any (ltStrict margin) then ⟨true, 1, 1, best⟩ else
    match fuel with
    | 0 => ⟨false, 1, 0, best⟩
    | fuel + 1 =>
      let S := FrozenNet.step_search bounds margin node fuel (path ++ [false])
      let T := FrozenNet.step_search bounds margin node fuel (path ++ [true])
      ⟨S.closed && T.closed, 1 + S.nodes + T.nodes, S.verified + T.verified,
        best ++ S.bounds ++ T.bounds⟩

/-- A row `a y - b` over the zonotope of the outputs: its coefficients on the factors, and its value
at their zero, the error box at its worst. -/
@[step_of FrozenNet.reluBab]
def FrozenNet.step_row (Y : Zonotope (Vec 𝕋 k)) (a : Vec 𝕋 k) (b : 𝕋) :
    Vector (Bracket 𝕋) Y.h × 𝕋 :=
  (Vector.ofFn fun g => ⟨dotDown (Y.G g) a, dotUp (Y.G g) a⟩,
    subDown (subDown (dotDown Y.c a) b) (SetBasedNet.errorBound Y.I_error a))


-- =====================================  MAIN DEFINITION  ====================================== --

def FrozenNet.reluBab (R : FrozenNet 𝕋 n k) (A : Mat 𝕋 K k) (b : Vec 𝕋 K) (margin : 𝕋)
    (faces : ℕ) (guide : ReluBab.Guide 𝕋) : ReluBab.Run 𝕋 :=
  -- 1. the neurons in the order of the splits, those that cross zero, and the rows
  let N := (guide.order.filterMap fun (l, i, slope) =>
    ((R.neurons[l]?.bind (·[i]?)).join).map fun ν => (ν, maximum slope zero)).toArray
  let rows := Vector.ofFn fun i => FrozenNet.step_row R.set (A i) (b i)
  -- 2. the search from the root, whose rows are the faces alone
  FrozenNet.step_search (fun path mult => (List.finRange K).map fun i =>
    FrozenNet.step_bound (rows.get i).1 (rows.get i).2 N (min N.size (path.length + faces)) path
      (mult i.val)) margin guide.node N.size []

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
