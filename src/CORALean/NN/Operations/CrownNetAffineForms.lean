module

public import CORALean.NN.Definitions.AffineBab
public import CORALean.NN.Operations.Basic
public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Layers.Operations.ClampUnit
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The affine forms of a recorded chain

CORA.cpp's `priv_affine_table` and `priv_affine_rows`: with the same slope below and above at every
crossing ReLU, the input of each crossing neuron and a row on the outputs as affine forms in the
factors of the input box and of the crossing neurons, by backward passes.

## Inputs
* `F` – the chain at its bounds
* `α` – the slopes per ReLU layer, the chord's where one is negative or missing
* `x` – the box's center
* `r` – its radius
* `Λ` – the row on the outputs

## Output
* the number of factors, the crossing neurons layer by layer, and the row's form
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A neuron's slope below and above on its bounds: `1` or `0` on one side of zero, else the slope
asked for in `[0, 1]`, the chord's where there is none or it is negative, with the offset of the
line above. -/
@[step_of CrownNet.affineForms]
def CrownNet.step_line (p : Bool) (a : Option 𝕋) (l u : 𝕋) : 𝕋 × Option 𝕋 :=
  if p || le zero l then (one, none) else if le u zero then (zero, none) else
    let chord := divDown u (subUp u l)
    let s := clampUnit (match a with
      | some a => if ltStrict a zero then chord else a
      | none => chord)
    let o := maximum (neg (mulDown s l)) (subUp u (mulDown s u))
    -- the offset is above zero; if the format cannot tell, a larger one
    (s, some (if ltStrict zero o then o else addUp (absolute o) one))

/-- A row on the outputs of a map as one on its inputs. -/
@[step_of CrownNet.affineForms]
def AffineRow.step_linear {n m : ℕ} (W : Mat 𝕋 m n) (b : Vec 𝕋 m) (ρ : AffineRow 𝕋 m) :
    AffineRow 𝕋 n where
  row := Vector.ofFn fun j => Bracket.sum fun i => ρ.row.get i * Bracket.point (W i j)
  const := ρ.const + Bracket.sum fun i => ρ.row.get i * Bracket.point (b i)
  errs := ρ.errs

/-- A row on the outputs of ReLUs as one on their inputs. -/
@[step_of CrownNet.affineForms]
def AffineRow.step_act {n : ℕ} (p : Fin n → Bool) (a : Array 𝕋) (l u : Vec 𝕋 n)
    (ρ : AffineRow 𝕋 n) : AffineRow 𝕋 n :=
  let lines := Vector.ofFn fun i : Fin n => CrownNet.step_line (p i) a[i.val]? (l i) (u i)
  { row := Vector.ofFn fun i => ρ.row.get i * Bracket.point (lines.get i).1
    const := ρ.const + Bracket.sum fun i =>
      (ρ.row.get i).negPart * Bracket.point ((lines.get i).2.getD zero)
    errs := ((List.finRange n).filterMap fun i =>
      (lines.get i).2.map fun o => (ρ.row.get i, half o)) ++ ρ.errs }

/-- A row on the inputs as a form in the factors: the box's, then the crossing neurons'. The center
is the row's least value on the box plus the coefficients' 1-norm, CORA.cpp's order. -/
@[step_of CrownNet.affineForms]
def AffineRow.step_close {n : ℕ} (N : ℕ) (x r : Vec 𝕋 n) (ρ : AffineRow 𝕋 n) : AffineForm 𝕋 N :=
  let errs := ρ.errs.toArray
  let coef : Vector (Bracket 𝕋) N := Vector.ofFn fun g =>
    if h : g.val < n then ρ.row.get ⟨g, h⟩ * Bracket.point (r ⟨g, h⟩)
    else match errs[g.val - n]? with
      | some (c, h) => c * Bracket.point h
      | none => Bracket.point zero
  let value := (Bracket.sum fun j => ρ.row.get j * Bracket.point (x j)) -
    (Bracket.sum fun j => (ρ.row.get j).abs * Bracket.point (r j)) + ρ.const
  ⟨coef, value + Bracket.sum fun g => (coef.get g).abs⟩

/-- The number of the crossing neurons. -/
@[step_of CrownNet.affineForms]
def CrownNet.step_count : {n k : ℕ} → CrownNet 𝕋 n k → ℕ
  | _, _, .nil => 0
  | _, _, .linear _ _ rest => rest.step_count
  | _, _, .split _ rest => rest.step_count
  | n, _, .act p l u _ _ _ _ rest =>
    (List.finRange n).countP (fun i => !p i && !le zero (l i) && !le (u i) zero) + rest.step_count

/-- The crossing neurons with the forms of their inputs, layer by layer, and the form of the row `Λ`
on the outputs; `back` closes a row on the chain's inputs. -/
@[step_of CrownNet.affineForms]
def CrownNet.step_forms {N : ℕ} : {n k : ℕ} → CrownNet 𝕋 n k → List (Array 𝕋) →
    (AffineRow 𝕋 n → AffineForm 𝕋 N) → Vec 𝕋 k → List (AffineNeuron 𝕋 N) × AffineForm 𝕋 N
  | _, _, .nil, _, back, Λ =>
    ([], back ⟨Vector.ofFn fun i => Bracket.point (Λ i), Bracket.point zero, []⟩)
  | _, _, .linear W b rest, α, back, Λ => rest.step_forms α (fun ρ => back (ρ.step_linear W b)) Λ
  | _, _, .split _ rest, α, back, Λ => rest.step_forms α back Λ
  | n, _, .act p l u _ _ _ _ rest, α, back, Λ =>
    let a := α.headD #[]
    let here := (List.finRange n).filterMap fun i =>
      let line := CrownNet.step_line (p i) a[i.val]? (l i) (u i)
      line.2.map fun o => (⟨back ⟨Vector.ofFn fun j =>
        Bracket.point (if j = i then one else zero), Bracket.point zero, []⟩,
        l i, u i, line.1, half o⟩ : AffineNeuron 𝕋 N)
    let (after, out) := rest.step_forms α.tail (fun ρ => back (ρ.step_act p a l u)) Λ
    (here ++ after, out)


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.affineForms (F : CrownNet 𝕋 n k) (α : List (Array 𝕋)) (x r : Vec 𝕋 n)
    (Λ : Vec 𝕋 k) : (N : ℕ) × List (AffineNeuron 𝕋 N) × AffineForm 𝕋 N :=
  ⟨n + F.step_count, F.step_forms α (AffineRow.step_close (n + F.step_count) x r) Λ⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
