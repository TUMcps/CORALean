module

public import CORALean.Global.StepOf
public import CORALean.ContSet.SpectraShadow.Float.Operations.SupportCertified
public import CORALean.Global.LinProg.HostConZonotope
public import CORALean.Global.Float.RatUp

@[expose] public section

/-!
# A zonotope around a shadow, certified

CORA.cpp's `SpectraShadow::zonotope` while its programs are checked: the certified range of every
variable that moves the point, its middle and half width mapped by the generators. Both are taken
over the rationals and rounded to the scalar; what the rounding loses is one more generator per
coordinate. `ratUp` rounds; that its result is above is checked.

## Inputs
* `S` – spectrahedral shadow
* `H` – the rows of its inequality
* `Y` – the dual matrices, for the variable `l` upward at `2l`, downward at `2l + 1`

## Output
* the zonotope, without constraints: a generator per variable, zero for one that moves nothing, then
  one per coordinate; none if a variable is not proved bounded
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The set of the variables, a shadow of the same inequality. -/
@[step_of SpectraShadow.zonotopeCertified]
def SpectraShadow.step_variables (S : SpectraShadow 𝕋 (Vec 𝕋 n)) : SpectraShadow 𝕋 (Vec 𝕋 S.m) :=
  { k := S.k, m := S.m, A₀ := S.A₀, A := S.A, c := fun _ => zero,
    G := fun l i => if i = l then one else zero, I_error := ⟨fun _ => zero, fun _ => zero⟩ }

/-- The middle and the half width of the range of the variable `l`; zero for one without a
generator, none without a proved bound. -/
@[step_of SpectraShadow.zonotopeCertified]
def SpectraShadow.step_range (S : SpectraShadow 𝕋 (Vec 𝕋 n)) (H : HalfspaceRows 𝕋)
    (Y : ℕ → Option (Array (Array ℚ))) (l : Fin S.m) : Option (ℚ × ℚ) :=
  if ∀ i, ToRat.toRat (S.G l i) = 0 then some (0, 0) else
  match S.step_variables.supportCertified H (Y (2 * l)) (Pi.single l one),
      S.step_variables.supportCertified H (Y (2 * l + 1)) (Pi.single l (neg one)) with
  | .ok p, .ok q => match p.lower, q.lower with
    -- at most `-a`, at least `b`
    | some a, some b =>
      some ((ToRat.toRat b - ToRat.toRat a) / 2, (-ToRat.toRat a - ToRat.toRat b) / 2)
    | _, _ => none
  | _, _ => none

/-- A rational rounded to the scalar, away from zero where the scalar rounds outward. -/
@[step_of SpectraShadow.zonotopeCertified]
def SpectraShadow.step_round (q : ℚ) : 𝕋 := if q < 0 then neg (ratUp (-q)) else ratUp q


-- =====================================  MAIN DEFINITION  ====================================== --

def SpectraShadow.zonotopeCertified (S : SpectraShadow 𝕋 (Vec 𝕋 n)) (H : HalfspaceRows 𝕋)
    (Y : ℕ → Option (Array (Array ℚ))) : Option (HostConZonotope 𝕋) :=
  if !S.impliedRows H || S.m = 0 then none else
  let ranges := Array.ofFn fun l => S.step_range H Y l
  if !ranges.all Option.isSome then none else
  let mid := fun l : Fin S.m => ((ranges.getD l none).getD (0, 0)).1
  let rad := fun l : Fin S.m => ((ranges.getD l none).getD (0, 0)).2
  -- the image of the box, exact and rounded
  let c := fun i => ToRat.toRat (S.c i) + ∑ l, ToRat.toRat (S.G l i) * mid l
  let g := fun i l => ToRat.toRat (S.G l i) * rad l
  let c' : Array 𝕋 := Array.ofFn fun i => step_round (c i)
  let G' : Array (Array 𝕋) := Array.ofFn fun i => Array.ofFn fun l => step_round (g i l)
  -- what the rounding may be off per coordinate
  let off := fun i : Fin n => |c i - ToRat.toRat (c'.getD i zero)| +
    ∑ l : Fin S.m, |g i l - ToRat.toRat ((G'.getD i #[]).getD l zero)|
  let e : Array 𝕋 := Array.ofFn fun i => ((LinProg.ratBelow (-off i)).map neg).getD zero
  if ∀ i : Fin n, off i ≤ ToRat.toRat (e.getD i zero) then
    some { n, m := S.m + n, c := c', A := #[], b := #[]
           G := Array.ofFn fun i : Fin n => G'.getD i #[] ++
            Array.ofFn fun k : Fin n => if k = i then e.getD i zero else zero }
  else none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
