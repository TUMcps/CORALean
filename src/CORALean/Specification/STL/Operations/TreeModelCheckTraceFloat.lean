module

public import CORALean.Global.Float.DecidableToReal
public import CORALean.Global.StepOf
public import CORALean.Specification.STL.Definitions.Tree

@[expose] public section

/-!
# Model checking a sampled trace, at float

`modelCheckTrace.m` of CORA's `stl` class [1], in CORA.cpp's order: the predicates are evaluated at
every sample, the operators of the formula combine the values, and the verdict is the value at the
first sample. The windows are read on the times since the first sample (CORA reads the absolute
times, so that a trace which does not start at time `0` gets the windows of another one), and
`release` is false only where its window ends beyond the trace (CORA also where it ends at the last
sample, which `~release` then turns into a wrong `true`). `until` is half-open: the left side holds
at the samples before the witness (CORA asks it at the witness too).

## Inputs
* `tol` – the tolerance of `next`
* `X` – the states of the samples
* `t` – the times of the samples, increasing
* `φ` – formula

## Output
* whether the trace satisfies the formula

## References

* [1] [H. Roehm, J. Oehlerking, T. Heinz and M. Althoff. "STL Model Checking of Continuous and
      Hybrid Systems". Proceedings of the International Symposium on Automated Technology for
      Verification and Analysis,
      2016.](../../../../../references/2016/roehm-atva-stl-model-checking.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   30-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The value of an expression at a state; an integer power is the repeated product (and its
reciprocal for a negative exponent). -/
@[step_of STL.Tree.modelCheckTraceFloat]
def STL.Expr.step_traceEvalFloat (x : Fin n → 𝕋) : STL.Expr 𝕋 n → 𝕋
  | .var i => x i
  | .num c => c
  | .add a b => addUp (a.step_traceEvalFloat x) (b.step_traceEvalFloat x)
  | .sub a b => addUp (a.step_traceEvalFloat x) (neg (b.step_traceEvalFloat x))
  | .mul a b => mulUp (a.step_traceEvalFloat x) (b.step_traceEvalFloat x)
  | .pow a k =>
    let prod := (List.replicate k.natAbs (a.step_traceEvalFloat x)).foldl mulUp one
    if k < 0 then divUp one prod else prod

/-- A comparison as C++ compares doubles. -/
@[step_of STL.Tree.modelCheckTraceFloat]
def STL.Cmp.step_traceRelatesFloat (c : STL.Cmp) (a b : 𝕋) : Bool :=
  match c with
  | .lt => FloatOps.le a b && !(FloatOps.le b a)
  | .le => FloatOps.le a b
  | .gt => FloatOps.le b a && !(FloatOps.le a b)
  | .ge => FloatOps.le b a

/-- CORA.cpp's `within_tol(a, b, tol)` in floats. -/
@[step_of STL.Tree.modelCheckTraceFloat]
def STL.step_traceWithinTol (tol a b : 𝕋) : Bool :=
  let abs (v : 𝕋) : 𝕋 := if le zero v then v else neg v
  let d := abs (addUp a (neg b))
  let small := if le (abs b) (abs a) && !(le (abs a) (abs b)) then abs b else abs a
  (le a b && le b a) || le d tol || le d (mulUp tol small)


/-- `until` at the sample `i` of `m`: the first offset `k` whose time `s k` lies in `[a, b]` with
the right side true at `i + k`, and the left side true at all samples from `i` up to, not at,
`i + k`. -/
@[step_of STL.Tree.modelCheckTraceFloat]
def STL.step_traceUntil (m : ℕ) (s : ℕ → 𝕋) (a b : 𝕋) (lhs rhs : ℕ → Bool) (i : ℕ) : Bool :=
  match (List.range m).find? fun k =>
      le a (s k) && le (s k) b && decide (i + k < m) && rhs (i + k) with
  | some k => (List.range k).all fun j => lhs (i + j)
  | none => false

/-- The offset of `next`: the first sample at the time `a`, within tolerance, or `m`. -/
@[step_of STL.Tree.modelCheckTraceFloat]
def STL.step_traceShift (tol : 𝕋) (m : ℕ) (s : ℕ → 𝕋) (a : 𝕋) : ℕ :=
  ((List.range m).find? fun k => le a (s k) || STL.step_traceWithinTol tol (s k) a).getD m

/-- The values of a formula at the `m` samples with the states `x` and the times `s` since the
first one. -/
@[step_of STL.Tree.modelCheckTraceFloat]
def STL.Tree.step_traceValuesFloat (tol : 𝕋) (m : ℕ) (x : ℕ → Fin n → 𝕋) (s : ℕ → 𝕋) :
    STL.Tree 𝕋 𝕋 n → Array Bool
  | .tt => Array.ofFn fun _ : Fin m => true
  | .ff => Array.ofFn fun _ : Fin m => false
  | .cmp c e₁ e₂ => Array.ofFn fun i : Fin m =>
    c.step_traceRelatesFloat (e₁.step_traceEvalFloat (x i)) (e₂.step_traceEvalFloat (x i))
  -- the connectives combine the values sample by sample
  | .not φ =>
    let v := φ.step_traceValuesFloat tol m x s
    Array.ofFn fun i : Fin m => !(v.getD i false)
  | .and φ ψ =>
    let v := φ.step_traceValuesFloat tol m x s
    let w := ψ.step_traceValuesFloat tol m x s
    Array.ofFn fun i : Fin m => v.getD i false && w.getD i false
  | .or φ ψ =>
    let v := φ.step_traceValuesFloat tol m x s
    let w := ψ.step_traceValuesFloat tol m x s
    Array.ofFn fun i : Fin m => v.getD i false || w.getD i false
  | .next a φ =>
    let v := φ.step_traceValuesFloat tol m x s
    let k := STL.step_traceShift tol m s a
    Array.ofFn fun i : Fin m => decide (i.val + k < m) && v.getD (i + k) false
  -- finally and globally are until with true on the left
  | .finally a b φ =>
    let v := φ.step_traceValuesFloat tol m x s
    Array.ofFn fun i : Fin m =>
      STL.step_traceUntil m s a b (fun _ => true) (fun j => v.getD j false) i
  | .globally a b φ =>
    let v := φ.step_traceValuesFloat tol m x s
    Array.ofFn fun i : Fin m =>
      !(STL.step_traceUntil m s a b (fun _ => true) (fun j => !(v.getD j false)) i)
  | .until a b φ ψ =>
    let v := φ.step_traceValuesFloat tol m x s
    let w := ψ.step_traceValuesFloat tol m x s
    Array.ofFn fun i : Fin m =>
      STL.step_traceUntil m s a b (fun j => v.getD j false) (fun j => w.getD j false) i
  -- release: the dual of until, false where the window ends beyond the trace
  | .release a b φ ψ =>
    let v := φ.step_traceValuesFloat tol m x s
    let w := ψ.step_traceValuesFloat tol m x s
    let last := ((List.range m).find? fun k => le b (s k)).getD m
    Array.ofFn fun i : Fin m =>
      !(STL.step_traceUntil m s a b (fun j => !(v.getD j false)) (fun j => !(w.getD j false)) i)
        && decide (i.val < m - last)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `modelCheckTrace.m`: the value of the formula at the first sample of the trace. -/
def STL.Tree.modelCheckTraceFloat (tol : 𝕋) (X : Array (Fin n → 𝕋)) (t : Array 𝕋)
    (φ : STL.Tree 𝕋 𝕋 n) : Bool :=
  (φ.step_traceValuesFloat tol X.size (fun i => X.getD i fun _ => zero)
    (fun i => addUp (t.getD i zero) (neg (t.getD 0 zero)))).getD 0 false

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
