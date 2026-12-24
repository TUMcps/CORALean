module

public import CORALean.NN.Definitions.SetBasedNetBounding
public import CORALean.NN.Definitions.SetBasedNetSlopeOptions
public import CORALean.NN.Operations.SetBasedNetCloseEmpty
public import CORALean.NN.Operations.SetBasedNetExcluded
public import CORALean.NN.Operations.ZonotopeOfRadii
public import CORALean.NN.Operations.SetBasedNetRowLowerBounds
public import CORALean.NN.Operations.SetBasedNetAdamSlopes
public import CORALean.NN.Operations.ReluLayerHeldChain
public import CORALean.NN.Operations.ReluLayerHeldRecord
public import CORALean.NN.Operations.ReluLayerSlopeGradient
public import CORALean.NN.Operations.CrownNetAlphaBound
public import CORALean.NN.Operations.CrownBackwardBoundFloat
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise

@[expose] public section

/-!
# The bounding `zonotope-alpha` on a ReLU chain

CORA.cpp's `bounding_method` `"zonotope-alpha"`, in its order (`aux_backward_lower`, then
`aux_optimize`): CROWN's backward bound of the rows of the polytopes that the zonotope leaves open
in some box, the better of the two bounds kept; then a box without an input on the sides it
remembers is closed (`SetBasedNet.closeEmpty`); then, for the polytopes a box still leaves open, the
slopes of an ascent. With `alpha_method` `"crown"` a row's lower slopes follow the gradient of its
own bound (`CrownNet.alphaSlopes`); with `"zonotope"` the slopes of the zonotope's lines follow the
gradient of the open polytopes' best rows (`ReluLayer.slopeGradient`). A polytope once excluded
stays excluded. Sound at every slope: `SetBasedNet.crownBounding_keepsReached`.

## Inputs
* `n` – the inputs
* `L` – the layers
* `gens` – the input dimensions with a generator
* `slots` – the neurons whose errors get a generator, one entry per ReLU layer; all where it ends
* `A` – rows of the polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – what a row's lower bound must exceed
* `o` – the options

## Output
* the bounding: per box the better lower bounds, the polytopes excluded, and the rows' bounds of
  the steps on the slopes
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P K : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The lower bounds `lower` of a box, for the rows of the polytopes `rows` the better of them and
`bound`'s, which reads the record of the box's forward pass: CORA.cpp's `aux_crown_lower`. -/
@[step_of SetBasedNet.crownBounding]
def SetBasedNet.step_better (n : ℕ) (L : List (ReluLayer 𝕋)) (σ : List SetBasedNet.Side)
    (gens : List (Fin n)) (slots : List (GraphSlots 𝕋))
    (A : Fin P → Mat 𝕋 K (ReluLayer.outDim n L)) (b : Fin P → Vec 𝕋 K) (x r : Vector 𝕋 n)
    (rows : Fin P → Bool)
    (bound : CrownNet 𝕋 n (ReluLayer.outDim n L) → Vec 𝕋 (ReluLayer.outDim n L) → 𝕋)
    (lower : Array 𝕋) : Array 𝕋 :=
  let F := ReluLayer.heldRecord n L σ slots (Zonotope.ofRadii gens x r)
  ((List.finRange P).flatMap fun p => (List.finRange K).map fun i =>
    let v := lower.getD (p.val * K + i.val) zero
    if rows p then maximum v (subDown (bound F (A p i)) (b p i)) else v).toArray

/-- The polytopes a box excludes after `alpha_method` `"crown"`: `e`, and those whose rows' best
bound over the slopes of the ascent, CROWN's own first, or zonotope's bound `lower` does; with
these bounds, none where the box is closed. -/
@[step_of SetBasedNet.crownBounding]
def SetBasedNet.step_crownSlopes (n : ℕ) (L : List (ReluLayer 𝕋)) (σ : List SetBasedNet.Side)
    (gens : List (Fin n)) (slots : List (GraphSlots 𝕋))
    (A : Fin P → Mat 𝕋 K (ReluLayer.outDim n L)) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (margin : 𝕋) (o : SetBasedNet.SlopeOptions 𝕋) (x r : Vector 𝕋 n) (c : ℕ) (lower : Array 𝕋)
    (e : List Bool) : List Bool × List (Array 𝕋) :=
  if e.all id then (e, []) else
  let x₀ : Vec 𝕋 n := fun j => x.get j
  let r₀ : Vec 𝕋 n := fun j => r.get j
  let lower := SetBasedNet.step_better n L σ gens slots A b x r (fun p => !e.getD p.val true)
    (fun F Λ => F.alphaBound Λ x₀ r₀ o.toAdamOptions o.steps o.step) lower
  (List.zipWith (· || ·) e (SetBasedNet.excluded K margin pc lower c), [lower])

/-- The start of the slopes `"zonotope"` per ReLU layer: the chords' `u / (u - l)`. -/
@[step_of SetBasedNet.crownBounding]
def SetBasedNet.step_chords {n k : ℕ} : CrownNet 𝕋 n k → List (Array 𝕋)
  | .nil => []
  | .linear _ _ rest => SetBasedNet.step_chords rest
  | .act _ l u _ _ _ _ rest =>
    (Array.ofFn fun i => reluSlope (l i) (u i)) :: SetBasedNet.step_chords rest
  | .split _ rest => SetBasedNet.step_chords rest

/-- The derivatives, in the center and the generators of the output `Y`, of the sum over the
polytopes that `e` leaves open of their best row's lower bound. -/
@[step_of SetBasedNet.crownBounding]
def SetBasedNet.step_ascent {k : ℕ} (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (e : List Bool)
    (Y : Zonotope (Vec 𝕋 k)) : Array 𝕋 × Array (Array 𝕋) :=
  let lower := SetBasedNet.rowLowerBounds A b Y
  -- the weight of a row: one for the first largest of an open polytope
  let best (p : Fin P) : ℕ := (List.range K).foldl (fun m i =>
    if ltStrict (lower.getD (p.val * K + m) zero) (lower.getD (p.val * K + i) zero) then i else m) 0
  let weight : Vector (Vector 𝕋 K) P := Vector.ofFn fun p => Vector.ofFn fun i =>
    if i.val = best p && !e.getD p.val true then one else zero
  -- the rows weighted, for a generator also by the sign of its share
  let combine (s : Fin P → Fin K → 𝕋) : Array 𝕋 := Array.ofFn fun j : Fin k =>
    sumUp fun p : Fin P => sumUp fun i : Fin K => mulUp (s p i) (A p i j)
  let sign (a : 𝕋) : 𝕋 := if ltStrict zero a then one else if ltStrict a zero then neg one else zero
  (combine fun p i => (weight.get p).get i, Array.ofFn fun g : Fin Y.h =>
    (combine fun p i => mulUp (sign (dotUp (Y.G g) (A p i))) ((weight.get p).get i)).map neg)

/-- The polytopes that boxes exclude after `alpha_method` `"zonotope"` (CORA.cpp's
`aux_alpha_excluded`): what the zonotopes at the slopes of the ascent do, until no box is open or
`alpha_patience` steps after the last new one; per box with the rows' bounds of its open steps. -/
@[step_of SetBasedNet.crownBounding]
def SetBasedNet.step_zonotopeSlopes (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (slots : List (GraphSlots 𝕋))
    (A : Fin P → Mat 𝕋 K (ReluLayer.outDim n L)) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (margin : 𝕋) (o : SetBasedNet.SlopeOptions 𝕋)
    (sets : List (Vector 𝕋 n × Vector 𝕋 n × ℕ × List SetBasedNet.Side × List Bool)) :
    List (List Bool × List (Array 𝕋)) :=
  let enclose (x r : Vector 𝕋 n) (σ : List SetBasedNet.Side) (α : List (Array 𝕋)) :=
    (ReluLayer.heldChain n L σ slots α (Zonotope.ofRadii gens x r)).materialise
  -- 1. the chords' slopes, without means, and the zonotope there
  let start := sets.map fun (x, r, _, σ, e) =>
    (e, (SetBasedNet.step_chords (ReluLayer.heldRecord n L σ slots
      (Zonotope.ofRadii gens x r))).map fun α => (α, (#[] : Array 𝕋), (#[] : Array 𝕋)),
      enclose x r σ [], ([] : List (Array 𝕋)))
  -- 2. the steps, with the step of the last new exclusion
  ((List.range o.steps).foldl (fun (states, gained) t =>
    if o.patience < t + 1 - gained || states.all fun S => S.1.all id then (states, gained) else
    let next := List.zipWith (fun (x, r, c, σ, _) (e, s, Y, seen) =>
      if e.all id then (e, s, Y, seen) else
      -- 2a. the gradient at the slopes so far, and Adam's step
      let (gc, gG) := SetBasedNet.step_ascent A b e Y
      let s := SetBasedNet.adamSlopes o.toAdamOptions o.step clampUnit t s
        (ReluLayer.slopeGradient n (ReluLayer.hold L σ) (s.map (·.1))
          (Zonotope.ofRadii gens x r) gc gG)
      -- 2b. the zonotope at the new slopes, and what it excludes
      let Y := enclose x r σ (s.map (·.1))
      let lower := SetBasedNet.rowLowerBounds A b Y
      (List.zipWith (· || ·) e (SetBasedNet.excluded K margin pc lower c), s, Y,
        seen ++ [lower])) sets states
    (next, if next.map (·.1) == states.map (·.1) then gained else t + 1)) (start, 0)).1.map
      fun S => (S.1, S.2.2.2)


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.crownBounding (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (slots : List (GraphSlots 𝕋))
    (A : Fin P → Mat 𝕋 K (ReluLayer.outDim n L)) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (margin : 𝕋) (o : SetBasedNet.SlopeOptions 𝕋) : SetBasedNet.Bounding 𝕋 n := fun sets =>
  -- 1. the polytopes that the zonotope leaves open in some box
  let open' : Vector Bool P := Vector.ofFn fun p => sets.any fun (_, _, c, lower, _) =>
    !(SetBasedNet.excluded K margin pc lower c).getD p.val true
  -- 2. CROWN's backward bound of their rows, where it is better
  let checked := sets.map fun (x, r, c, lower, σ) =>
    let lower := if o.backward then SetBasedNet.step_better n L σ gens slots A b x r open'.get
      (fun F Λ => (F.withNode [] [] []).backwardBound Λ (fun j => x.get j) fun j => r.get j) lower
      else lower
    -- a box without an input on its sides is closed before the steps on the slopes
    (x, r, c, lower, σ, SetBasedNet.closeEmpty n L gens slots x r σ
      (SetBasedNet.excluded K margin pc lower c))
  -- 3. optimized slopes for the polytopes still open
  let closed := if o.steps = 0 then checked.map fun S => (S.2.2.2.2.2, ([] : List (Array 𝕋))) else
    if o.crown then (sets.zip checked).map fun ((_, _, _, lower, _), x, r, c, _, σ, e) =>
      SetBasedNet.step_crownSlopes n L σ gens slots A b pc margin o x r c lower e
    else SetBasedNet.step_zonotopeSlopes n L gens slots A b pc margin o
      (checked.map fun (x, r, c, _, σ, e) => (x, r, c, σ, e))
  (checked.zip closed).map fun (S, e, steps) => (S.2.2.2.1, e, steps)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
