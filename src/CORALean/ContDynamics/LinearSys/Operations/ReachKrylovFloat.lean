module

public import CORALean.ContDynamics.LinearSys.Definitions.KrylovStepsInFloat
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceGirard
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearSys.reachKrylovFloat`: the steps of CORA.cpp's Krylov reach, over floats

The steps of `alg::Krylov` (`krylov.cpp`) at nearest in CORA.cpp's order, from what the other
Krylov files computed (`KrylovStepsIn`): the subspaces mapped to the outputs (`|v| C V`), the
errors scaled by the lengths of the rows of `C`. Each vector of `R0` runs through its windows:
the curvature `[F] y` lifted by `|v| C V` (by `[-1, 1]` for a generator), then `y ← e^{H Δt} y`
and the point `|v| C V y`. The inputs add the boxes of `|v| C V e^{H t} e₁` (`C RV` first) and
the point of the constant input, each with its error box `E`: `R(t) = reduce(H(t) + R_trans +
U₀ + E)`, `R(τ) = reduce(enclose(H(t-Δt), H(t) + R_trans) + U₀ + (curvature + E) + input
curvature)`. The matrix exponentials are inputs (`expm`): the lean backend has none.

## Inputs
* `S` – what the steps take from the other Krylov files
* `Δt` – step size
* `order` – zonotope order of the reduction
* `expm` – the exponential `e^M` of the matrices `H Δt` and `H t`, none if it is not given

## Output
* the set at the end and over each step, or none if an exponential is missing
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The entries of `v`, evaluated once: the steps carry their vectors, which would otherwise be
evaluated again through every step before (only where a structure is returned, or the compiler
evaluates the table at every read). -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_table {r : ℕ} (v : Vec 𝕋 r) : Array 𝕋 :=
  Array.ofFn v

/-- The vector of a table (not inlined, or the table would be evaluated again at every read). -/
@[step_of LinearSys.reachKrylovFloat, noinline]
def LinearSys.step_read {r : ℕ} (T : Array 𝕋) : Vec 𝕋 r :=
  fun i => T.getD i.val zero

/-- The matrix of a table of rows (not inlined, as `step_read`). -/
@[step_of LinearSys.reachKrylovFloat, noinline]
def LinearSys.step_readMat {r c : ℕ} (T : Array (Array 𝕋)) : Mat 𝕋 r c :=
  fun i j => (T.getD i.val #[]).getD j.val zero

/-- `M v`, every sum nested to the right. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_matVec {r k : ℕ} (M : Mat 𝕋 r k) (v : Vec 𝕋 k) : Vec 𝕋 r :=
  fun i => sumUp fun q => mulUp (M i q) (v q)

/-- `M t`, every entry. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_scale {k : ℕ} (M : Mat 𝕋 k k) (t : 𝕋) : Mat 𝕋 k k :=
  fun i j => mulUp (M i j) t

/-- `(C V) |v|`, a subspace mapped to the outputs, as a table of rows. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_lifted {k : ℕ} (C : Mat 𝕋 p n) (V : Mat 𝕋 n k) (norm : 𝕋) :
    Array (Array 𝕋) :=
  Array.ofFn fun i => Array.ofFn fun j => mulUp (sumUp fun q => mulUp (C i q) (V q j)) norm

/-- Whether a vector is zero: the sum of its squares from the first entry on is zero. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_isZero (v : Vec 𝕋 n) : Bool :=
  let s := (List.finRange n).foldl (fun s r => addUp s (mulUp (v r) (v r))) zero
  le s zero && le zero s

/-- The lengths of the rows of `C`: the root of the sum of their squares. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_rows (C : Mat 𝕋 p n) : Array 𝕋 :=
  Array.ofFn fun i => sqrtUp 0 (sumUp fun j => mulUp (C i j) (C i j))

/-- The box of the point `y` mapped by `[F]`: `mid(F) y` and the radius `|F - mid(F)| |y|`, as
CORA.cpp's map of a zonotope by an interval matrix, then its box. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_pointBox {k : ℕ} (F : Interval (Mat 𝕋 k k)) (y : Vec 𝕋 k) :
    Interval (Vec 𝕋 k) :=
  let T : Mat 𝕋 k k := fun i j => half (addUp (F.inf i j) (F.sup i j))
  let R : Mat 𝕋 k k := fun i j =>
    maximum (absolute (subUp (F.inf i j) (T i j))) (absolute (subUp (F.sup i j) (T i j)))
  let reach : Vec 𝕋 k := fun j => addUp (absolute (y j)) zero
  let box := LinearSys.step_table fun i => sumUp fun j => mulUp (R i j) (reach j)
  let c : Vec 𝕋 k := fun i => sumUp fun j => mulUp (y j) (T i j)
  let r : Vec 𝕋 k := fun i => sumUp fun l : Fin k =>
    absolute (if l = i then box.getD i.val zero else zero)
  let lo := LinearSys.step_table fun i => subUp (c i) (r i)
  let hi := LinearSys.step_table fun i => addUp (c i) (r i)
  ⟨LinearSys.step_read lo, LinearSys.step_read hi⟩

/-- `M [lo, hi]`: the smaller and the larger product of each entry, summed. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_lift {k : ℕ} (M : Mat 𝕋 p k) (I : Interval (Vec 𝕋 k)) : Interval (Vec 𝕋 p) :=
  let lo := LinearSys.step_table fun i =>
    sumUp fun q => minimum (mulUp (M i q) (I.inf q)) (mulUp (M i q) (I.sup q))
  let hi := LinearSys.step_table fun i =>
    sumUp fun q => maximum (mulUp (M i q) (I.inf q)) (mulUp (M i q) (I.sup q))
  ⟨LinearSys.step_read lo, LinearSys.step_read hi⟩

/-- `[G] w`: the smaller and the larger product of each entry, summed. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_intervalMatVec {k : ℕ} (G : Interval (Mat 𝕋 k k)) (w : Vec 𝕋 k) :
    Interval (Vec 𝕋 k) :=
  let lo := LinearSys.step_table fun i =>
    sumUp fun q => minimum (mulUp (G.inf i q) (w q)) (mulUp (G.sup i q) (w q))
  let hi := LinearSys.step_table fun i =>
    sumUp fun q => maximum (mulUp (G.inf i q) (w q)) (mulUp (G.sup i q) (w q))
  ⟨LinearSys.step_read lo, LinearSys.step_read hi⟩

/-- The sum of two boxes. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_boxPlus (I J : Interval (Vec 𝕋 p)) : Interval (Vec 𝕋 p) :=
  let lo := LinearSys.step_table fun i => addUp (I.inf i) (J.inf i)
  let hi := LinearSys.step_table fun i => addUp (I.sup i) (J.sup i)
  ⟨LinearSys.step_read lo, LinearSys.step_read hi⟩

/-- The zonotope of the center `c` and the generators `G` (rows), as tables. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_zono (c : Vec 𝕋 p) (G : List (Vec 𝕋 p)) : Zonotope (Vec 𝕋 p) :=
  let rows : Array (Array 𝕋) := (G.map LinearSys.step_table).toArray
  let cT := LinearSys.step_table c
  ⟨G.length, LinearSys.step_read cT, fun j => LinearSys.step_read (rows.getD j.val #[]),
    ⟨fun _ => zero, fun _ => zero⟩⟩

/-- The generators of a zonotope as a list of rows. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_gens (Z : Zonotope (Vec 𝕋 p)) : List (Vec 𝕋 p) :=
  List.ofFn Z.G

/-- `C Z`: the center and every generator as a row times `Cᵀ`. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_linearMap (C : Mat 𝕋 p n) (Z : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 p) :=
  let map : Vec 𝕋 n → Vec 𝕋 p := fun v r => sumUp fun j => mulUp (v j) (C r j)
  LinearSys.step_zono (map Z.c) ((LinearSys.step_gens Z).map map)

/-- The Minkowski sum: the centers added, the generators of `Z` then of `W`. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_plus (Z W : Zonotope (Vec 𝕋 p)) : Zonotope (Vec 𝕋 p) :=
  LinearSys.step_zono (fun i => addUp (Z.c i) (W.c i))
    (LinearSys.step_gens Z ++ LinearSys.step_gens W)

/-- The box of a zonotope: the center less and plus the sum of the absolute generators. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_box (Z : Zonotope (Vec 𝕋 p)) : Interval (Vec 𝕋 p) :=
  let r := LinearSys.step_table fun i => sumUp fun l => absolute (Z.G l i)
  let lo := LinearSys.step_table fun i => subUp (Z.c i) (r.getD i.val zero)
  let hi := LinearSys.step_table fun i => addUp (Z.c i) (r.getD i.val zero)
  ⟨LinearSys.step_read lo, LinearSys.step_read hi⟩

/-- The zonotope of a box: its midpoint, a generator along each axis with a nonzero radius. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_boxZono (I : Interval (Vec 𝕋 p)) : Zonotope (Vec 𝕋 p) :=
  let c : Vec 𝕋 p := fun i => half (addUp (I.inf i) (I.sup i))
  let r : Vec 𝕋 p := fun i => maximum (subUp (I.sup i) (c i)) (subUp (c i) (I.inf i))
  let axes := (List.finRange p).filter fun i => !(le (r i) zero && le zero (r i))
  LinearSys.step_zono c (axes.map fun a => fun i => if i = a then r a else zero)

/-- The columns `[c G]` as the zonotope `c`, `G`, with the box of the radius `e` added unless it
is zero everywhere. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_withError (cols : List (Vec 𝕋 p)) (e : Vec 𝕋 p) : Zonotope (Vec 𝕋 p) :=
  let c := cols.headD fun _ => zero
  let box := (List.finRange p).map fun a => fun i => if i = a then e a else zero
  let positive := (List.finRange p).any fun i => !(le (e i) zero)
  LinearSys.step_zono c (cols.tail ++ if positive then box else [])

/-- CORA.cpp's enclose: the generators of the set with more cut where the other's end, their
half sums, the half distance of the centers, their half differences, then the rest. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_enclose (Z W : Zonotope (Vec 𝕋 p)) : Zonotope (Vec 𝕋 p) :=
  let G₁ := LinearSys.step_gens Z
  let G₂ := LinearSys.step_gens W
  let second := decide (G₂.length ≤ G₁.length)
  let longer := if second then G₁ else G₂
  let shorter := if second then G₂ else G₁
  let dist : Vec 𝕋 p := fun i =>
    half (if second then subUp (Z.c i) (W.c i) else subUp (W.c i) (Z.c i))
  let cut := longer.take shorter.length
  let sums := (cut.zip shorter).map fun (a, b) => fun i => half (addUp (a i) (b i))
  let diffs := (cut.zip shorter).map fun (a, b) => fun i => half (subUp (a i) (b i))
  LinearSys.step_zono (fun i => half (addUp (Z.c i) (W.c i)))
    (sums ++ [dist] ++ diffs ++ longer.drop shorter.length)

/-- What the steps compute once: the subspaces of `RV` lifted, the constant input's, and the error
radii `|C_r| Σ bounds` and `|C_r| bound` of both inputs; `C RV`. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_setup (S : LinearSys.KrylovStepsIn 𝕋 n p) : LinearSys.KrylovSetup 𝕋 p :=
  let rows := LinearSys.step_rows S.C
  let boundRv := S.inputSpaces.foldl (fun b s => match s with
    | some s => addUp b s.bound
    | none => b) zero
  let errorRv := LinearSys.step_table (r := p) fun i => mulUp (rows.getD i.val zero) boundRv
  let errorTrans := LinearSys.step_table (r := p) fun i =>
    mulUp (rows.getD i.val zero) S.constant.bound
  { spaces := S.inputSpaces.map fun
      | some s => some ⟨s.k, LinearSys.step_readMat (LinearSys.step_lifted S.C s.V s.norm), s.H⟩
      | none => none
    uSpace := ⟨S.constant.k, S.constant.proj, S.constant.H⟩
    errorRv := LinearSys.step_read errorRv
    errorTrans := LinearSys.step_read errorTrans
    RVC := LinearSys.step_linearMap S.C S.RV }

/-- The first window of a vector as its state, lifted to the outputs, or none if `e^{H Δt}` is
missing. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_window (C : Mat 𝕋 p n) (Δt : 𝕋)
    (expm : (k : ℕ) → Mat 𝕋 k k → Option (Mat 𝕋 k k)) (w : LinearSys.KrylovWindowIn 𝕋 n)
    (rest : List (LinearSys.KrylovWindowIn 𝕋 n)) : Option (LinearSys.KrylovVectorState 𝕋 n p) :=
  (expm w.k (LinearSys.step_scale w.H Δt)).map fun E =>
    { k := w.k, proj := LinearSys.step_readMat (LinearSys.step_lifted C w.V w.norm), eHdt := E,
      F := w.F, y := fun i => if i.val = 0 then one else zero, error := w.error, left := w.steps,
      rest := rest }

/-- One step of a vector: restarted if its window is used up, the curvature at the start of the
step (by `[-1, 1]` for a generator), then the state and the point at its end. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_vector (C : Mat 𝕋 p n) (Δt : 𝕋)
    (expm : (k : ℕ) → Mat 𝕋 k k → Option (Mat 𝕋 k k)) (generator : Bool)
    (s₀ : LinearSys.KrylovVectorState 𝕋 n p) :
    Option (LinearSys.KrylovVectorState 𝕋 n p × Interval (Vec 𝕋 p) × Vec 𝕋 p) := do
  let s ← if s₀.left = 0 then
      match s₀.rest with
      | w :: ws => LinearSys.step_window C Δt expm w ws
      | [] => none
    else pure s₀
  let lifted := LinearSys.step_lift s.proj (LinearSys.step_pointBox s.F s.y)
  let r : Vec 𝕋 p := fun i => maximum (absolute (lifted.inf i)) (absolute (lifted.sup i))
  let curv := if generator then ⟨-r, r⟩ else lifted
  let yT := LinearSys.step_table (LinearSys.step_matVec s.eHdt s.y)
  let y : Vec 𝕋 s.k := LinearSys.step_read yT
  let colT := LinearSys.step_table (LinearSys.step_matVec s.proj y)
  pure ({ s with y := y, left := s.left - 1 }, curv, LinearSys.step_read colT)

/-- `|v| C V e^{H t} e₁` of each subspace, zero for none, or none if an exponential is missing. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_atTime (expm : (k : ℕ) → Mat 𝕋 k k → Option (Mat 𝕋 k k)) (t : 𝕋)
    (spaces : List (Option (LinearSys.KrylovProjected 𝕋 p))) : Option (List (Vec 𝕋 p)) :=
  spaces.mapM fun
    | none => some fun _ => zero
    | some s => (expm s.k (LinearSys.step_scale s.H t)).map fun E =>
        LinearSys.step_matVec s.proj fun i =>
          if h : 0 < s.k then E i ⟨0, h⟩ else zero

/-- The curvature of the constant input over the step from `t₀` (CORA.cpp#605):
`C V ([G] (H e^{H t₀} e₁))`, the box of `V [G] w` as a zonotope; zero for no input. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_inputCurvature (C : Mat 𝕋 p n)
    (expm : (k : ℕ) → Mat 𝕋 k k → Option (Mat 𝕋 k k)) (t₀ : 𝕋)
    (u : LinearSys.KrylovConstantIn 𝕋 n p) : Option (Zonotope (Vec 𝕋 p)) :=
  if !u.active then some (LinearSys.step_zono (fun _ => zero) []) else
  (expm u.k (LinearSys.step_scale u.H t₀)).map fun E =>
    let w := LinearSys.step_matVec u.H fun i => if h : 0 < u.k then E i ⟨0, h⟩ else zero
    LinearSys.step_linearMap C
      (LinearSys.step_boxZono (LinearSys.step_lift u.V (LinearSys.step_intervalMatVec u.G w)))

/-- The homogeneous part of a step: every vector a step on (`j > 0` a generator), the curvature
and the error of the vectors summed in order (a zero vector adds neither), the points at the end. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_homogeneous (C : Mat 𝕋 p n) (Δt : 𝕋)
    (expm : (k : ℕ) → Mat 𝕋 k k → Option (Mat 𝕋 k k))
    (states : List (Option (LinearSys.KrylovVectorState 𝕋 n p))) :
    Option (List (Option (LinearSys.KrylovVectorState 𝕋 n p)) × Interval (Vec 𝕋 p) × 𝕋 ×
      List (Vec 𝕋 p)) :=
  let zeroVec : Vec 𝕋 p := fun _ => zero
  let init : List (Option (LinearSys.KrylovVectorState 𝕋 n p)) × Interval (Vec 𝕋 p) × 𝕋 ×
      List (Vec 𝕋 p) := ([], ⟨zeroVec, zeroVec⟩, zero, [])
  states.zipIdx.foldlM (init := init) fun (acc, curv, err, cols) (s, j) =>
    match s with
    | none => some (acc ++ [none], curv, err, cols ++ [zeroVec])
    | some s => (LinearSys.step_vector C Δt expm (j != 0) s).map fun (s', c, col) =>
        (acc ++ [some s'], LinearSys.step_boxPlus curv c, addUp err s'.error, cols ++ [col])

/-- One step ending at `t`. -/
@[step_of LinearSys.reachKrylovFloat]
def LinearSys.step_step (S : LinearSys.KrylovStepsIn 𝕋 n p) (su : LinearSys.KrylovSetup 𝕋 p)
    (Δt : 𝕋) (order : ℕ) (expm : (k : ℕ) → Mat 𝕋 k k → Option (Mat 𝕋 k k))
    (r : LinearSys.KrylovRun 𝕋 n p) (t : 𝕋) : Option (LinearSys.KrylovRun 𝕋 n p) := do
  -- the homogeneous solution, and the box of the errors of the vectors, `|C_r|` times their sum
  let (states, curvature, error, cols) ← LinearSys.step_homogeneous S.C Δt expm r.states
  let rows := LinearSys.step_rows S.C
  let eR : Vec 𝕋 p := fun i => mulUp (rows.getD i.val zero) error
  let errorBox : Interval (Vec 𝕋 p) := ⟨-eR, eR⟩
  let Htp := LinearSys.step_withError cols fun _ => zero
  -- the input solution (C RV at the first step) and the constant input at t
  let RVproj : Zonotope (Vec 𝕋 p) ← match r.U₀ with
    | none => pure su.RVC
    | some _ => (LinearSys.step_atTime expm t su.spaces).map fun cs =>
        LinearSys.step_withError cs su.errorRv
  let U₁ : Interval (Vec 𝕋 p) := match r.U₀ with
    | none => LinearSys.step_box RVproj
    | some U => LinearSys.step_boxPlus U (LinearSys.step_box RVproj)
  let trans ← LinearSys.step_atTime expm t [some su.uSpace]
  let Rtrans := LinearSys.step_withError trans su.errorTrans
  let U0set := LinearSys.step_boxZono U₁
  -- the sets of the step, with the curvature of the constant input from its start
  let inputCurvature ← LinearSys.step_inputCurvature S.C expm (subUp t Δt) S.constant
  let Rhom := LinearSys.step_plus Htp Rtrans
  let Rti := LinearSys.step_plus (LinearSys.step_plus (LinearSys.step_plus
    (LinearSys.step_enclose r.previous Rhom) U0set)
    (LinearSys.step_boxZono (LinearSys.step_boxPlus curvature errorBox))) inputCurvature
  let Rtp := LinearSys.step_plus (LinearSys.step_plus Rhom U0set)
    (LinearSys.step_boxZono errorBox)
  pure { states := states, previous := Rhom, U₀ := some U₁,
         out := r.out ++ [(Zonotope.reduceGirard Rtp order, Zonotope.reduceGirard Rti order)] }


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The sets at the end and over every step of CORA.cpp's Krylov reach, or none if an exponential
is missing or the vectors that have no subspace are not the zero ones. -/
def LinearSys.reachKrylovFloat (S : LinearSys.KrylovStepsIn 𝕋 n p) (Δt : 𝕋) (order : ℕ)
    (expm : (k : ℕ) → Mat 𝕋 k k → Option (Mat 𝕋 k k)) :
    Option (List (Zonotope (Vec 𝕋 p) × Zonotope (Vec 𝕋 p))) := do
  -- the zero vectors of R0 and RV are the ones without windows or a subspace
  let zeros := fun (Z : Zonotope (Vec 𝕋 n)) => (Z.c :: List.ofFn Z.G).map LinearSys.step_isZero
  if zeros S.R0 != S.vectors.map Option.isNone || zeros S.RV != S.inputSpaces.map Option.isNone
  then none
  let su := LinearSys.step_setup S                                  -- the subspaces lifted
  let states₀ ← S.vectors.mapM fun                                  -- the first windows
    | none => some none
    | some [] => none
    | some (w :: ws) => (LinearSys.step_window S.C Δt expm w ws).map some
  let r₀ : LinearSys.KrylovRun 𝕋 n p := ⟨states₀, LinearSys.step_linearMap S.C S.R0, none, []⟩
  let r ← S.times.foldlM (init := r₀) fun r t =>                    -- the steps
    LinearSys.step_step S su Δt order expm r t
  pure r.out

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
