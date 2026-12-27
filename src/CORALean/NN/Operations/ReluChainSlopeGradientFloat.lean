module

public import CORALean.NN.Definitions.ReluLine
public import CORALean.NN.Operations.Basic
public import CORALean.NN.Operations.ReluChainGens
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The gradient of the slopes of a ReLU chain's lines, on floats

`ReluChain.slopeGradient` on brackets, every operation rounded outward: the zonotope goes forward
through the lines, then the derivatives back. A comparison that the brackets leave open takes the
hull of both cases, so the result always holds the real gradient. At round-to-nearest every bracket
is a point, CORA.cpp's `priv_alpha_gradients`. `Float.ReluLayer.slopeGradient` rounds every step up,
for the search only.

## Inputs
* `n` – the inputs
* `k` – the outputs
* `q` – the generators of the input set
* `r` – the network
* `α` – the slopes, one array per ReLU layer
* `c` – the center of the input set
* `G` – its generators
* `gc` – the derivatives in the output's center
* `gG` – the derivatives in its generators

## Output
* the brackets of the derivatives in the slopes, one array per ReLU layer
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `ReluLine.atSlope` on brackets. -/
@[step_of ReluChain.slopeGradientFloat]
def ReluChain.step_line (p : Bool) (a c : Bracket 𝕋) {q : ℕ} (g : Fin q → Bracket 𝕋) :
    ReluLine (Bracket 𝕋) (Option Bool) :=
  let ρ := Bracket.sum fun j => (g j).abs
  let l := c - ρ
  let u := c + ρ
  let below := if p then some false else Bracket.isNeg l
  let cross := Bracket.both below (Bracket.isNeg (-u))
  let left := -(a * l)
  let right := u - a * u
  { l, u, cross
    slope := Bracket.pick cross a (Bracket.pick below (.point zero) (.point one))
    gap := Bracket.pick cross ⟨maximum left.lo right.lo, maximum left.hi right.hi⟩
      (.point zero) }

/-- `ReluLine.backprop` on brackets, from the neuron's line `L`. -/
@[step_of ReluChain.slopeGradientFloat]
def ReluChain.step_neuronFloat (L : ReluLine (Bracket 𝕋) (Option Bool)) (a c : Bracket 𝕋) {q : ℕ}
    (g : Fin q → Bracket 𝕋) (d : Bracket 𝕋) (D : Fin q → Bracket 𝕋) (r : Bracket 𝕋) :
    Bracket 𝕋 × Vector (Bracket 𝕋) q × Bracket 𝕋 :=
  let zero' : Bracket 𝕋 := .point zero
  -- 1. whether `-a l` is the larger end of `h`
  let left := Bracket.isLe (L.u - a * L.u) (-(a * L.l))
  -- 2. the slope's: through the center and the generators, and through `h`
  let ga := Bracket.pick L.cross (d * c + Bracket.sum (fun j => D j * g j) +
    Bracket.half ((d + r) * Bracket.pick left (-L.l) (-L.u))) zero'
  -- 3. the bounds', which move `h` at its larger end
  let wl := Bracket.pick (Bracket.both L.cross left) (Bracket.half (-a)) zero'
  let wu := Bracket.pick (Bracket.both L.cross (left.map not))
    (Bracket.half (.point one - a)) zero'
  let gl := d * wl + r * wl
  let gu := d * wu + r * wu
  let δ := gu - gl
  -- 4. before the line: `l = c - ∑ |g|`, `u = c + ∑ |g|`
  (d * L.slope + gl + gu,
    Vector.ofFn fun j => L.slope * D j + Bracket.sign (g j) * δ, ga)

/-- `W x`, each entry in the order of `sumUp`, stored. -/
@[step_of ReluChain.slopeGradientFloat]
def ReluChain.step_map {m n : ℕ} (W : Fin m → Fin n → 𝕋) (x : Vector (Bracket 𝕋) n) :
    Vector (Bracket 𝕋) m :=
  Vector.ofFn fun i => Bracket.sum fun j => .point (W i j) * x.get j

/-- The lines of a ReLU layer on the set `c`, `G`, at the slopes `a`. -/
@[step_of ReluChain.slopeGradientFloat]
def ReluChain.step_lines {n q : ℕ} (pass : Fin n → Bool) (a : Fin n → Bracket 𝕋)
    (c : Vector (Bracket 𝕋) n) (G : Vector (Vector (Bracket 𝕋) n) q) :
    Vector (ReluLine (Bracket 𝕋) (Option Bool)) n :=
  Vector.ofFn fun i => ReluChain.step_line (pass i) (a i) (c.get i) fun j => (G.get j).get i

/-- `ReluChain.throughRelu` on brackets: the generators through the lines `L`, then one per neuron
of `own`. -/
@[step_of ReluChain.slopeGradientFloat]
def ReluChain.step_through {n q e : ℕ} (own : Vector (Fin n) e)
    (L : Vector (ReluLine (Bracket 𝕋) (Option Bool)) n) (G : Vector (Vector (Bracket 𝕋) n) q) :
    Vector (Vector (Bracket 𝕋) n) (q + e) :=
  Vector.ofFn (Fin.append
    (fun j => Vector.ofFn fun i => (L.get i).slope * (G.get j).get i)
    fun t => Vector.ofFn fun i =>
      if own.get t = i then Bracket.half (L.get i).gap else .point zero)

/-- The derivatives in the center, the generators and the slopes of the layers from here on. -/
@[step_of ReluChain.slopeGradientFloat]
def ReluChain.step_backFloat : ∀ {n k : ℕ}, ReluChain 𝕋 n k → List (Array 𝕋) → ∀ {q : ℕ},
    Vector (Bracket 𝕋) n → Vector (Vector (Bracket 𝕋) n) q → Vec 𝕋 k → (ℕ → Vec 𝕋 k) →
      Vector (Bracket 𝕋) n × Vector (Vector (Bracket 𝕋) n) q × List (Array (Bracket 𝕋))
  | _, _, .nil, _, _, _, _, gc, gG =>
    (Vector.ofFn fun i => .point (gc i),
      Vector.ofFn fun j => Vector.ofFn fun i => .point (gG j i), [])
  | _, _, .linear W b rest, α, _, c, G, gc, gG =>
    -- the set through the layer, then the derivatives by the transpose
    let y := ReluChain.step_map W c
    let s := rest.step_backFloat α (Vector.ofFn fun i => y.get i + .point (b i))
      (G.map (ReluChain.step_map W)) gc gG
    (ReluChain.step_map (fun i j => W j i) s.1, s.2.1.map (ReluChain.step_map fun i j => W j i),
      s.2.2)
  | n, _, .relu pass rest, α, q, c, G, gc, gG =>
    let a (i : Fin n) : Bracket 𝕋 := .point ((α.headD #[]).getD i zero)
    let L := ReluChain.step_lines pass a c G
    let own := Vector.ofFn (ReluChain.errors pass).get
    -- the set after the lines, a generator per neuron not carried on
    let s := rest.step_backFloat α.tail
      (Vector.ofFn fun i => (L.get i).slope * c.get i + Bracket.half (L.get i).gap)
      (ReluChain.step_through own L G) gc gG
    -- the derivative in a neuron's error, that in the generator it added
    let reach (i : Fin n) := Bracket.sum fun t : Fin (ReluChain.errors pass).length =>
      if own.get t = i then (s.2.1.get (Fin.natAdd q t)).get i else .point zero
    let N := Vector.ofFn fun i => ReluChain.step_neuronFloat (L.get i) (a i) (c.get i)
      (fun j => (G.get j).get i) (s.1.get i) (fun j => (s.2.1.get (Fin.castAdd _ j)).get i)
      (reach i)
    (N.map (·.1), Vector.ofFn fun j => Vector.ofFn fun i => (N.get i).2.1.get j,
      (N.map (·.2.2)).toArray :: s.2.2)


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluChain.slopeGradientFloat {n k q : ℕ} (r : ReluChain 𝕋 n k) (α : List (Array 𝕋))
    (c : Vec 𝕋 n) (G : Fin q → Vec 𝕋 n) (gc : Vec 𝕋 k) (gG : ℕ → Vec 𝕋 k) :
    List (Array (Bracket 𝕋)) :=
  (r.step_backFloat α (Vector.ofFn fun i => .point (c i))
    (Vector.ofFn fun j => Vector.ofFn fun i => .point (G j i)) gc gG).2.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
