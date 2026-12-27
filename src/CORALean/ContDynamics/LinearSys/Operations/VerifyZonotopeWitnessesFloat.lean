module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifySpecSet
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.SuggestExpmFloat
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.LinProg.Certify.Operations.SolveIndexed
public import CORALean.Global.StepOf
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# `LinearSys.verifyZonotopeWitnessesFloat`, the candidates of a violation in a step

At five times of the step, its end first, the output is `y₀ + M_b b + M_β β` by a suggested
exponential of `[A B; 0 0] t`. Against a safe set the candidates are the signs of each row, the
point that leaves it furthest; against an unsafe set the point deepest inside, by a linear
program. Every candidate has its time in the horizon and coefficients in `[-1, 1]`
(`LinearSys.verifyZonotopeWitnessesFloat_mem`); whether it violates the specification is decided by
`LinearSys.verifyZonotopeWitnessFloat` alone.

## Inputs
* `A` – float system matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `Bm` – float input matrix
* `uc` – float center of the input set
* `GU` – float generators of the input set
* `C` – float output matrix
* `S` – float safe or unsafe set
* `t₀` – start of the step
* `t₁` – end of the step
* `tFinal` – horizon

## Output
* the candidates in the order they are tried: a time, `b` and `β`; an error the program raises
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m k p q : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The times `t₀ + s (t₁ - t₀)` for the shares `1, 0, 1/2, 1/4, 3/4`, within the horizon and
positive. -/
@[step_of LinearSys.verifyZonotopeWitnessesFloat]
def LinearSys.step_witnessTimes (t₀ t₁ tFinal : 𝕋) : List 𝕋 :=
  let h : 𝕋 := half one
  ([one, zero, h, half h, addUp h (half h)].map fun s =>
    minimum tFinal (addUp t₀ (mulUp s (subUp t₁ t₀)))).filter (ltStrict zero)

/-- The rows of `S` on the coefficients at `t`: per row the offset `h'y₀` and the coefficients
`(h'M_b, h'M_β)`, from the suggested exponential. -/
@[step_of LinearSys.verifyZonotopeWitnessesFloat]
def LinearSys.step_witnessRows (A : Mat 𝕋 n n) (c : Vec 𝕋 n) (G : Mat 𝕋 n m) (Bm : Mat 𝕋 n k)
    (uc : Vec 𝕋 k) (GU : Mat 𝕋 k p) (C : Mat 𝕋 q n) (S : LinearSys.VerifySpecSet 𝕋 q) (t : 𝕋) :
    List (𝕋 × Array 𝕋 × Array 𝕋) :=
  -- `[e^{At} Γ]`, the upper rows of the exponential of `[A B; 0 0] t`
  let E := MatExp.suggestExpmFloat ((Array.ofFn fun i : Fin n =>
      (Array.ofFn fun j => mulUp (A i j) t) ++ Array.ofFn fun j => mulUp (Bm i j) t) ++
    Array.replicate k (Array.replicate (n + k) zero))
  let at' := fun i j => (E.getD i #[]).getD j zero
  let sumOver := fun (N o : ℕ) (i : ℕ) (v : Fin N → 𝕋) (s : 𝕋) =>
    (List.finRange N).foldl (fun s j => addUp s (mulUp (at' i (o + j.1)) (v j))) s
  -- the states: from the center, per coefficient of the initial set and of the input
  let x := Array.ofFn fun i : Fin n => sumOver k n i uc (sumOver n 0 i c zero)
  let Xb := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin m => sumOver n 0 i (G · j) zero
  let Xu := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin p => sumOver k n i (GU · j) zero
  S.rows.map fun ab =>
    -- `h'C v` for a state `v`
    let along := fun v : ℕ → 𝕋 => (List.finRange q).foldl (fun s l => (List.finRange n).foldl
      (fun s i => addUp s (mulUp (mulUp (ab.1 l) (C l i)) (v i))) s) zero
    (along (x.getD · zero), Array.ofFn fun j : Fin m => along fun i => (Xb.getD i #[]).getD j zero,
      Array.ofFn fun j : Fin p => along fun i => (Xu.getD i #[]).getD j zero)

/-- The program of the point deepest inside an unsafe set: `max s` with `h'y + s ≤ b` in every row,
over the box of the coefficients. -/
@[step_of LinearSys.verifyZonotopeWitnessesFloat]
def LinearSys.step_witnessProgram (m p : ℕ) (rows : List ((𝕋 × Array 𝕋 × Array 𝕋) × 𝕋)) :
    IndexedProgram 𝕋 ((Fin m ⊕ Fin p) ⊕ Fin 1) :=
  { n := _,
    order := finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)),
    cost := Sum.elim (fun _ => zero) fun _ => neg one,
    ineq := rows.map fun r => (Sum.elim (Sum.elim (fun j => r.1.2.1.getD j zero)
      fun j => r.1.2.2.getD j zero) fun _ => one, subUp r.2 r.1.1),
    eq := [], lower := Sum.elim (fun _ => some (neg one)) fun _ => none,
    upper := Sum.elim (fun _ => some one) fun _ => none }

/-- The candidates at `t`: `b` and `β`. -/
@[step_of LinearSys.verifyZonotopeWitnessesFloat]
def LinearSys.step_witnessCandidates (A : Mat 𝕋 n n) (c : Vec 𝕋 n) (G : Mat 𝕋 n m)
    (Bm : Mat 𝕋 n k) (uc : Vec 𝕋 k) (GU : Mat 𝕋 k p) (C : Mat 𝕋 q n)
    (S : LinearSys.VerifySpecSet 𝕋 q) (t : 𝕋) : Except String (List (Vec 𝕋 m × Vec 𝕋 p)) :=
  let rows := LinearSys.step_witnessRows A c G Bm uc GU C S t
  let sign := fun v : 𝕋 => if ltStrict v zero then neg one else one
  if S.safe then
    .ok (rows.map fun r => (fun j => sign (r.2.1.getD j zero), fun j => sign (r.2.2.getD j zero)))
  else
    let clamp := fun v : 𝕋 => minimum one (maximum (neg one) v)
    match (LinearSys.step_witnessProgram m p (rows.zip (S.rows.map (·.2)))).solve with
    | .error e => .error e
    | .ok r => .ok (if r.status = .optimal ∧ ltStrict r.fval zero then
        [(fun j => clamp (r.x.getD j zero), fun j => clamp (r.x.getD (m + j) zero))] else [])


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The candidates at every time of the step, time by time. -/
def LinearSys.verifyZonotopeWitnessesFloat (A : Mat 𝕋 n n) (c : Vec 𝕋 n) (G : Mat 𝕋 n m)
    (Bm : Mat 𝕋 n k) (uc : Vec 𝕋 k) (GU : Mat 𝕋 k p) (C : Mat 𝕋 q n)
    (S : LinearSys.VerifySpecSet 𝕋 q) (t₀ t₁ tFinal : 𝕋) :
    Except String (List (𝕋 × Vec 𝕋 m × Vec 𝕋 p)) :=
  (LinearSys.step_witnessTimes t₀ t₁ tFinal).foldr (fun t rest => do
    let here ← LinearSys.step_witnessCandidates A c G Bm uc GU C S t
    let later ← rest
    pure (here.map (t, ·) ++ later)) (.ok [])

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
