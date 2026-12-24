module

public import CORALean.Global.StepOf
public import CORALean.NN.Operations.CrownChainAppend
public import CORALean.NN.Operations.CrownChainBestBound
public import CORALean.NN.Operations.CrownNetAppend
public import CORALean.NN.Operations.CrownNetSameForm

@[expose] public section

/-!
# CROWN's bounds of the layers of a chain

CORA.cpp's `priv_crown_bounds` for one box: from the second activation on, the bounds of a layer's
inputs are cut by the best backward bounds through the layers before, whose bounds are cut already.
A ReLU's crossing neurons are bounded, every neuron of another activation, and with `products` a
product's operands; of operands with equal stored rows (`CrownNet.sameForm`) one is bounded and the
others take its bounds. Every relaxation gives its lines at the new bounds.

## Inputs
* `F` – the chain
* `products` – the share of McCormick's planes to start with, none for the operands' lines alone
* `x` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the steps of each ascent
* `step` – Adam's step

## Output
* the chain at the new bounds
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

/-- The bounds `l`, `u` cut by the rows' lower bounds `bound` at the entries `free`; entry `i` takes
those of its copy `copy i`. An empty result keeps the bounds before. -/
@[step_of CrownChain.tighten]
def CrownChain.step_cut {m : ℕ} (bound : Vec 𝕋 m → 𝕋) (free : Fin m → Bool) (copy : Fin m → Fin m)
    (l u : Vec 𝕋 m) : Vector (𝕋 × 𝕋) m :=
  let unit (a : 𝕋) (i : Fin m) : Vec 𝕋 m := fun j => if j = i then a else zero
  -- the entries that are bounded themselves
  let own : Vector (𝕋 × 𝕋) m := Vector.ofFn fun i => if free i && copy i = i then
      (maximum (l i) (bound (unit one i)), minimum (u i) (neg (bound (unit (neg one) i))))
    else (l i, u i)
  -- each entry with its copy's
  Vector.ofFn fun i =>
    let lo := maximum (l i) (own.get (copy i)).1
    let up := minimum (u i) (own.get (copy i)).2
    if le lo up then (lo, up) else (l i, u i)

/-- The layers after `pre`, their bounds cut; `earlier`: whether an activation came before, and
`lin` the maps since the last one, where the copies of a product's operands are found. -/
@[step_of CrownChain.tighten]
def CrownChain.step_layers [ToRat 𝕋] {n : ℕ} (products : Option 𝕋) (x r : Vec 𝕋 n)
    (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) : {m k : ℕ} → CrownChain 𝕋 m k →
    Bool → CrownChain 𝕋 n m → (Σ a, CrownNet 𝕋 a m) → CrownChain 𝕋 m k
  | _, _, .nil, _, _, _ => .nil
  | _, _, .linear W b rest, earlier, pre, lin =>
    .linear W b (CrownChain.step_layers products x r o steps step rest earlier
      (pre.append (.linear W b .nil)) ⟨_, lin.2.append (.linear W b .nil)⟩)
  | _, _, .act p R l u rest, earlier, pre, _ =>
    -- a ReLU's crossing neurons, every neuron of another activation
    let I := if earlier then CrownChain.step_cut
        (fun Λ => pre.bestBound products Λ x r o steps step)
          (fun i => !p i && (R.isSome || (ltStrict (l i) zero && ltStrict zero (u i)))) id l u
      else Vector.ofFn fun i => (l i, u i)
    let act {k : ℕ} (G : CrownChain 𝕋 _ k) : CrownChain 𝕋 _ k :=
      .act p R (fun i => (I.get i).1) (fun i => (I.get i).2) G
    act (CrownChain.step_layers products x r o steps step rest true
      (pre.append (act .nil)) ⟨_, .nil⟩)
  | _, _, .product (c := c) (q := q) l u m bl bu w rest, earlier, pre, lin =>
    -- the operands, of equal ones only the first bounded
    let I := if earlier && products.isSome then
        CrownChain.step_cut (fun Λ => pre.bestBound products Λ x r o steps step)
          (fun i => c ≤ i.val)
          (fun i => ((List.finRange (c + (q + q))).find? fun j =>
            c ≤ j.val && lin.2.sameForm j i).getD i) l u
      else Vector.ofFn fun i => (l i, u i)
    let prod {k : ℕ} (G : CrownChain 𝕋 _ k) : CrownChain 𝕋 _ k :=
      .product (fun i => (I.get i).1) (fun i => (I.get i).2) m bl bu w G
    prod (CrownChain.step_layers products x r o steps step rest true
      (pre.append (prod .nil)) ⟨_, .nil⟩)
  | _, _, .softmax S rest, earlier, pre, _ =>
    -- 1. the arguments of the exponentials
    let I := if earlier then CrownChain.step_cut
        (fun Λ => pre.bestBound products Λ x r o steps step) (fun i => !S.p i) id S.l S.u else
          Vector.ofFn fun i => (S.l i, S.u i)
    let S := { S with l := fun i => (I.get i).1, u := fun i => (I.get i).2 }
    -- 2. their sums, through the lines of the exponentials
    let mid := pre.append (.act S.p (some S.R) S.l S.u (.linear S.W S.b .nil))
    let J := CrownChain.step_cut (fun Λ => mid.bestBound products Λ x r o steps step)
      (fun i => !S.p' i) id S.l' S.u'
    let S := { S with l' := fun i => (J.get i).1, u' := fun i => (J.get i).2 }
    .softmax S (CrownChain.step_layers products x r o steps step rest true
      (pre.append (.softmax S .nil)) ⟨_, .nil⟩)


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownChain.tighten [ToRat 𝕋] (F : CrownChain 𝕋 n k) (products : Option 𝕋)
    (x r : Vec 𝕋 n)
    (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) : CrownChain 𝕋 n k :=
  CrownChain.step_layers products x r o steps step F false .nil ⟨_, .nil⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
