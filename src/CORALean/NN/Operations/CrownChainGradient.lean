module

public import CORALean.NN.Layers.Operations.ClampUnit
public import CORALean.NN.Operations.Basic
public import CORALean.NN.Operations.CrownNetSweepBack
public import CORALean.NN.Operations.CrownRowThroughProduct
public import CORALean.NN.Operations.CrownRowThroughSoftmax

@[expose] public section

/-!
# The gradients of the backward bound of a chain

The reverse of CORA.cpp's `priv_backward_lower`: the corner of the box where the bound is attained
goes forward through the lines, planes and upper lines that the row reads. A crossing ReLU's slope
has its input there times the positive part of its row entry; a product's shares have the row entry
times the differences of the planes. Only tuning: no bound rests on it.

## Inputs
* `F` – the chain
* `α` – the slopes (`CrownChain.backwardRow`)
* `Λ` – the row on the outputs
* `x` – the box's center
* `r` – the box's radius

## Output
* the gradient per entry of the slopes, empty for a layer without
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A product: the row through its planes or its line, the shares' gradients at the operands, and
the products on the planes that the row reads. -/
@[step_of CrownChain.gradient]
def CrownChain.step_product {c q : ℕ} (l u : Vec 𝕋 (c + (q + q))) (m bl bu : Vec 𝕋 (q + q)) (w : 𝕋)
    (mix side : Array 𝕋) (s : CrownPass 𝕋 (c + (q + q))) : CrownPass 𝕋 (c + (q + q)) :=
  let ρ : CrownRow 𝕋 _ := ⟨fun i => s.1.get i, fun _ => zero, zero, zero⟩
  let μ := Vector.ofFn (ρ.throughProduct l u m bl bu w mix side).row
  let at₁ (i : Fin q) := Fin.natAdd c (Fin.castAdd q i)
  let at₂ (i : Fin q) := Fin.natAdd c (Fin.natAdd q i)
  let sign (i : Fin q) : 𝕋 := s.1.get (at₁ i)
  -- the plane that the row reads, at a mix
  let plane (g t : 𝕋) (i : Fin q) := productPlane w (ltStrict (sign i) zero) g t (l (at₁ i))
    (u (at₁ i)) (l (at₂ i)) (u (at₂ i)) (m (Fin.castAdd q i)) (m (Fin.natAdd q i))
    (if ltStrict (sign i) zero then bu (Fin.castAdd q i) else bl (Fin.castAdd q i))
  let value (x : Vector 𝕋 (c + (q + q))) (i : Fin q) (P : 𝕋 × 𝕋 × 𝕋) : 𝕋 :=
    addUp (addUp (mulUp P.1 (x.get (at₁ i))) (mulUp P.2.1 (x.get (at₂ i)))) P.2.2
  (μ, fun x =>
    -- McCormick's planes and the line at the corner
    let corner (i : Fin q) : 𝕋 × 𝕋 × 𝕋 :=
      let up := ltStrict (sign i) zero
      let (la, ua) := (l (at₁ i), u (at₁ i))
      let (lb, ub) := (l (at₂ i), u (at₂ i))
      let b₁ := if up then ub else lb
      let b₂ := if up then lb else ub
      (value x i (m (Fin.castAdd q i), m (Fin.natAdd q i),
          if up then bu (Fin.castAdd q i) else bl (Fin.castAdd q i)),
        value x i (b₁, la, neg (mulDown la b₁)), value x i (b₂, ua, neg (mulDown ua b₂)))
    -- the gradients of `mix` and `side`
    let t (i : Fin q) := clampUnit (side.getD i.val zero)
    let g (i : Fin q) := clampUnit (mix.getD i.val zero)
    let gm := if mix.isEmpty then #[] else Array.ofFn fun i : Fin q =>
      let (z, p₁, p₂) := corner i
      mulUp (sign i) (subUp (addUp p₂ (mulUp (t i) (subUp p₁ p₂))) z)
    let gs := if mix.isEmpty then #[] else Array.ofFn fun i : Fin q =>
      let (_, p₁, p₂) := corner i
      mulUp (mulUp (sign i) (g i)) (subUp p₁ p₂)
    -- the products there
    let y : Vector 𝕋 (c + (q + q)) := Vector.ofFn (Fin.addCases (fun i => x.get (Fin.castAdd _ i))
      (Fin.addCases (fun i => if ltStrict zero (sign i) || ltStrict (sign i) zero then
        value x i (if mix.isEmpty then (m (Fin.castAdd q i), m (Fin.natAdd q i),
          if ltStrict (sign i) zero then bu (Fin.castAdd q i) else bl (Fin.castAdd q i))
          else plane (mix.getD i.val zero) (side.getD i.val zero) i) else zero) fun _ => zero))
    (gm, #[], #[]) :: (gs, #[], #[]) :: s.2 y)

/-- An activation; only a ReLU has slopes. -/
@[step_of CrownChain.gradient]
def CrownChain.step_act {n : ℕ} (p : Fin n → Bool) (R : Option (Relaxation 𝕋)) (l u : Vec 𝕋 n)
    (α : Array 𝕋) (s : CrownPass 𝕋 n) : CrownPass 𝕋 n :=
  let S := (CrownNet.actLayer p R l u α).sweepBack s
  if R.isNone then S else (S.1, fun x => match S.2 x with
    | g :: rest => (#[], g.2) :: rest
    | [] => [])

/-- A softmax: the rest of the row through its three layers, an output with an upper line on it
where the row is negative. -/
@[step_of CrownChain.gradient]
def CrownChain.step_softmax {n m : ℕ} (S : SoftmaxLayer 𝕋 n m) (s : CrownPass 𝕋 m) : CrownPass 𝕋
    n :=
  let ρ : CrownRow 𝕋 _ := ⟨fun i => s.1.get i, fun _ => zero, zero, zero⟩
  let lines : Vector (Option (𝕋 × 𝕋 × Vec 𝕋 n)) m := Vector.ofFn S.line
  -- the rows that no upper line takes
  let rest : Vector 𝕋 m := Vector.ofFn fun i =>
    if (lines.get i).isSome then maximum (s.1.get i) zero else s.1.get i
  (Vector.ofFn (ρ.throughSoftmax S).row, fun x =>
    let after : CrownPass 𝕋 m := (rest, fun y => s.2 (Vector.ofFn fun i => match lines.get i with
      | some L => if ltStrict (s.1.get i) zero then subUp L.1
          (mulUp (dotUp (fun t => mulUp (x.get t) (L.2.2 t)) (S.W i)) L.2.1) else y.get i
      | none => y.get i))
    (CrownChain.step_act S.p (some S.R) S.l S.u #[] ((CrownNet.linear S.W S.b .nil).sweepBack
      (CrownChain.step_act S.p' (some S.R') S.l' S.u' #[] after))).2 x)

/-- The chain, the slopes as `CrownChain.backwardRow` takes them. -/
@[step_of CrownChain.gradient]
def CrownChain.step_back : {n k : ℕ} → CrownChain 𝕋 n k → List (Array 𝕋) → CrownPass 𝕋 k → CrownPass
    𝕋 n
  | _, _, .nil, _, s => s
  | _, _, .linear W b rest, α, s => (CrownNet.linear W b .nil).sweepBack (rest.step_back α s)
  | _, _, .act p R l u rest, α, s =>
    CrownChain.step_act p R l u (α.headD #[]) (rest.step_back α.tail s)
  | _, _, .product l u m bl bu w rest, α, s =>
    CrownChain.step_product l u m bl bu w (α.headD #[]) (α.tail.headD #[])
      (rest.step_back (α.drop 2) s)
  | _, _, .softmax S rest, α, s => CrownChain.step_softmax S (rest.step_back (α.drop 2) s)


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownChain.gradient (F : CrownChain 𝕋 n k) (α : List (Array 𝕋)) (Λ : Vec 𝕋 k)
    (x r : Vec 𝕋 n) : List (Array 𝕋) :=
  let S := F.step_back α (Vector.ofFn Λ, fun _ => [])
  (S.2 (boxCorner S.1 x r)).map (·.1)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
