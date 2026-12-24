module

public import Mathlib.Data.Int.Log
public import Mathlib.Data.Rat.Floor
public import CORALean.Global.Float.Interfaces
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's `priv_suggest_expm`: an approximate matrix exponential for suggestions

The Taylor series of order `16` at `M / 2^s`, `‖M / 2^s‖∞ ≤ 1/2`, by Horner's rule, squared `s`
times; at the round-to-nearest scalar it is CORA.cpp's bit for bit. It has no error bound and needs
none: it proposes the witnesses of a falsification, which the proven pass checks, and the distances
that choose the error bounds of the zonotope verification, which is sound for any
(`LinearSys.verifyZonotopeRunFloat_sound`).

## Inputs
* `M` – a square matrix, a row each

## Output
* the approximation of `e^M`; NaN entries where `M` is not finite
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace MatExp


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The product of two `n × n` matrices, row by row; a zero of `A` adds nothing. -/
@[step_of suggestExpmFloat]
def step_suggestProduct (n : ℕ) (A B : Array (Array 𝕋)) : Array (Array 𝕋) :=
  (List.range n).toArray.map fun i => (List.range n).foldl (fun row k =>
    let x := (A.getD i #[]).getD k zero
    if le x zero && le zero x then row
    else (List.range n).toArray.map fun j =>
      addUp (row.getD j zero) (mulUp x ((B.getD k #[]).getD j zero)))
    (Array.replicate n zero)

/-- The largest sum of the absolute values of a row; NaN if a sum is. -/
@[step_of suggestExpmFloat]
def step_suggestNorm (M : Array (Array 𝕋)) : 𝕋 :=
  M.foldl (fun norm r =>
    let row := r.foldl (fun s x => addUp s (maximum x (neg x))) zero
    if ToRat.isNaN row || (!le row norm && !ToRat.isNaN norm) then row else norm) zero

/-- The series of `e^B` up to order `16`: `E = I + B E / k` from the last order down. -/
@[step_of suggestExpmFloat]
def step_suggestSeries (n : ℕ) (B : Array (Array 𝕋)) : Array (Array 𝕋) :=
  let eye : Array (Array 𝕋) := (List.range n).toArray.map fun i =>
    (List.range n).toArray.map fun j => if i = j then one else zero
  -- the natural number `k` as a scalar, exact for `k ≤ 16`
  let natural := fun k : ℕ => (List.range k).foldl (fun (s : 𝕋) _ => addUp s one) zero
  ((List.range 16).map (16 - ·)).foldl (fun E k =>
    let BE := step_suggestProduct n B E
    (List.range n).toArray.map fun i => (List.range n).toArray.map fun j =>
      let q := divUp ((BE.getD i #[]).getD j zero) (natural k)
      if i = j then addUp q one else q) eye


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's `priv_suggest_expm`. -/
def suggestExpmFloat (M : Array (Array 𝕋)) : Array (Array 𝕋) :=
  let n := M.size
  let norm := step_suggestNorm M
  let zeroish := addUp norm (neg norm)
  -- a matrix that is not finite has no exponential
  if !(le zeroish zero && le zero zeroish) then
    Array.replicate n (Array.replicate n (divUp zero zero))
  else
    -- `norm < 2^exponent`, and one halving more brings it to `1/2`
    let q := ToRat.toRat norm
    let exponent : ℤ := if q = 0 then 0 else Int.log 2 q + 1
    let s := (max 0 (exponent + 1)).toNat
    -- one rounding per entry, as `ldexp`
    let B := M.map fun r => r.map fun x => mulUp x (half^[s] one)
    (step_suggestSeries n B |> (Nat.iterate (fun E => step_suggestProduct n E E) s))

end MatExp

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
