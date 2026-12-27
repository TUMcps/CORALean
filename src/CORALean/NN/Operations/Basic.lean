module

public import CORALean.ContSet.Interval.Float.Operations.MulHi
public import CORALean.ContSet.Interval.Float.Operations.MulLo
public import CORALean.NN.Definitions.Bracket
public import CORALean.NN.Definitions.CrownBab
public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.NN.Definitions.IntervalChain
public import CORALean.NN.Definitions.IntervalChainFloat
public import CORALean.NN.Definitions.HeldChain
public import CORALean.NN.Definitions.HeldChainFloat
public import CORALean.NN.Definitions.ReluChain
public import CORALean.NN.Layers.Definitions.Relu
public import CORALean.NN.Layers.Operations.ActivationNameRange
public import CORALean.NN.Definitions.Cat
public import CORALean.NN.Definitions.Schedule
public import CORALean.NN.Definitions.WeightAcc
public import CORALean.NN.Definitions.WeightNetwork
public import CORALean.NN.NeuralNetwork
public import CORALean.NN.Operations.WeightLayerEval
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# `NN/Operations`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean

variable {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] {n m : ℕ}


-- =======================================  `CatCond.ge`  ======================================= --
-- Authors:       Claude Opus 5.5
-- Written:       19-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `xᵢ ≥ xⱼ`, the first atom of AI2's guards: the row `xⱼ - xᵢ ≤ 0`. -/
def CatCond.ge (i j : Fin n) : CatCond n := ⟨1, fun x _ => x j - x i, fun _ => .le⟩


-- ======================================  `CatCond.neg`  ======================================= --
-- Authors:       Claude Opus 5.5
-- Written:       19-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `xᵢ < 0`: the row `xᵢ < 0`. -/
def CatCond.neg (i : Fin n) : CatCond n := ⟨1, fun x _ => x i, fun _ => .lt⟩


-- =====================================  `CatCond.nonneg`  ===================================== --
-- Authors:       Claude Opus 5.5
-- Written:       19-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `xᵢ ≥ 0`: the row `-xᵢ ≤ 0`. -/
def CatCond.nonneg (i : Fin n) : CatCond n := ⟨1, fun x _ => -x i, fun _ => .le⟩


-- =================================  `NeuralNetwork.ofLayer`  ================================== --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   24-September-2026
-- Reviewed:      ---

/-- One layer, so that a single layer needs no special case anywhere. -/
def NeuralNetwork.ofLayer {Layer : ℕ → ℕ → Type} [Enclose Layer S] (curr : Layer n m) :
    NeuralNetwork S n m :=
  .layer curr .output

end CORALean


namespace CORALean.Float

section

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =======================================  `boxCorner`  ======================================== --
-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The corner `x - sign(μ) r` of a box where the row `μ` is least, CORA.cpp's `x - sign(μ) rad`. -/
def boxCorner {n : ℕ} (μ : Vector 𝕋 n) (x r : Vec 𝕋 n) : Vector 𝕋 n :=
  Vector.ofFn fun j => subUp (x j) (mulUp (if ltStrict zero (μ.get j) then one else
    if ltStrict (μ.get j) zero then neg one else zero) (r j))


-- ======================================  `Bracket.abs`  ======================================= --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The absolute value. -/
protected def Bracket.abs (I : Bracket 𝕋) : Bracket 𝕋 :=
  ⟨maximum zero (maximum I.lo (neg I.hi)), maximum (neg I.lo) I.hi⟩


-- ======================================  `Bracket.both`  ====================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Both tests hold, open only where neither fails. -/
def Bracket.both : Option Bool → Option Bool → Option Bool
  | some true, b => b
  | some false, _ | none, some false => some false
  | none, _ => none


-- ======================================  `Bracket.div`  ======================================= --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The quotient by a positive float. -/
def Bracket.div (I : Bracket 𝕋) (h : 𝕋) : Bracket 𝕋 := ⟨divDown I.lo h, divUp I.hi h⟩


-- ======================================  `Bracket.half`  ====================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The half, exact. -/
def Bracket.half (I : Bracket 𝕋) : Bracket 𝕋 := ⟨FloatOps.half I.lo, FloatOps.half I.hi⟩


-- ====================================  `Bracket.instAdd`  ===================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The sum. -/
instance Bracket.instAdd : Add (Bracket 𝕋) :=
  ⟨fun I J => ⟨addDown I.lo J.lo, addUp I.hi J.hi⟩⟩


-- ====================================  `Bracket.instMul`  ===================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The product, from the four corners. -/
instance Bracket.instMul : Mul (Bracket 𝕋) := ⟨fun I J =>
  ⟨Interval.mulLo I.lo I.hi J.lo J.hi, Interval.mulHi I.lo I.hi J.lo J.hi⟩⟩


-- ====================================  `Bracket.instNeg`  ===================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The negative, exact. -/
instance Bracket.instNeg : Neg (Bracket 𝕋) := ⟨fun I => ⟨neg I.hi, neg I.lo⟩⟩


-- ====================================  `Bracket.instSub`  ===================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The difference. -/
instance Bracket.instSub : Sub (Bracket 𝕋) :=
  ⟨fun I J => ⟨subDown I.lo J.hi, subUp I.hi J.lo⟩⟩


-- ======================================  `Bracket.isLe`  ====================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Whether `a ≤ b`, open where the brackets do not tell. -/
def Bracket.isLe (I J : Bracket 𝕋) : Option Bool :=
  if le I.hi J.lo then some true else if ltStrict J.hi I.lo then some false else none


-- =====================================  `Bracket.isNeg`  ====================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Whether `a < 0`, open where the bracket does not tell. -/
def Bracket.isNeg (I : Bracket 𝕋) : Option Bool :=
  if ltStrict I.hi zero then some true else if le zero I.lo then some false else none


-- ======================================  `Bracket.max`  ======================================= --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The larger of two. -/
def Bracket.max (I J : Bracket 𝕋) : Bracket 𝕋 := ⟨maximum I.lo J.lo, maximum I.hi J.hi⟩


-- ======================================  `Bracket.min`  ======================================= --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The smaller of two. -/
def Bracket.min (I J : Bracket 𝕋) : Bracket 𝕋 := ⟨minimum I.lo J.lo, minimum I.hi J.hi⟩


-- ====================================  `Bracket.negPart`  ===================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The negative part, `min a 0`. -/
def Bracket.negPart (I : Bracket 𝕋) : Bracket 𝕋 := ⟨minimum I.lo zero, minimum I.hi zero⟩


-- ======================================  `Bracket.pick`  ====================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `a` where the test holds, `b` where it fails, their hull where it is open. -/
def Bracket.pick (t : Option Bool) (I J : Bracket 𝕋) : Bracket 𝕋 :=
  if t = some true then I else if t = some false then J else
    ⟨minimum I.lo J.lo, maximum I.hi J.hi⟩


-- =====================================  `Bracket.point`  ====================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The bracket of a float. -/
def Bracket.point (a : 𝕋) : Bracket 𝕋 := ⟨a, a⟩


-- ======================================  `Bracket.quot`  ====================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The quotient by a bracket above zero: each end over the end that takes it further out. -/
def Bracket.quot (I J : Bracket 𝕋) : Bracket 𝕋 :=
  ⟨minimum (divDown I.lo J.lo) (divDown I.lo J.hi), maximum (divUp I.hi J.lo) (divUp I.hi J.hi)⟩


-- ====================================  `Bracket.sigmoid`  ===================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The sigmoid's range. -/
def Bracket.sigmoid [SoundFloatArithmetic 𝕋] [ToRat 𝕋] (k : ℕ) (I : Bracket 𝕋) :
    Bracket 𝕋 :=
  let V : Interval 𝕋 := (ActivationName.sigmoid.range k I.lo I.hi).getD ⟨zero, one⟩
  ⟨V.inf, V.sup⟩


-- ======================================  `Bracket.sign`  ====================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The sign, `[-1, 1]` where the bracket does not tell. -/
def Bracket.sign (I : Bracket 𝕋) : Bracket 𝕋 :=
  if ltStrict zero I.lo then .point one else if ltStrict I.hi zero then .point (neg one) else
    if le zero I.lo && le I.hi zero then .point zero else ⟨neg one, one⟩


-- ======================================  `Bracket.sum`  ======================================= --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The sum of a family, in the order of `sumUp`. -/
def Bracket.sum {n : ℕ} (I : Fin n → Bracket 𝕋) : Bracket 𝕋 :=
  ⟨sumDown fun i => (I i).lo, sumUp fun i => (I i).hi⟩


-- ==================================  `CrownBab.Node.closed`  ================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Whether some row's bound exceeds the margin. -/
def CrownBab.Node.closed {n K : ℕ} (margin : 𝕋)
    (N : CrownBab.Node 𝕋 n K) : Bool :=
  (List.finRange K).any fun i => ltStrict margin (N.best.get i)


-- ===================================  `CrownBab.Node.own`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The node with the best bounds of its own rows, whatever it had. -/
def CrownBab.Node.own {n K : ℕ} (N : CrownBab.Node 𝕋 n K) : CrownBab.Node 𝕋 n K :=
  { N with best := Vector.ofFn fun i => (N.rows.get i).best }

end


section

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ====================================  `HeldChain.toReal`  ==================================== --
-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The real held chain a float one denotes: every weight and slope read as a real. -/
def HeldChain.toReal : ∀ {n k : ℕ}, HeldChain 𝕋 n k → Real.HeldChain n k
  | _, _, .nil => .nil
  | _, _, .linear W rest => .linear (toRealMat W) rest.toReal
  | _, _, .slope s rest => .slope (toRealVec s) rest.toReal

end


section

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ==================================  `identityDerEnclosure`  ================================== --
-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The identity's derivative is `1` everywhere, so the enclosure is the point `[1, 1]`. -/
def identityDerEnclosure (_ : Interval 𝕋) : Interval 𝕋 := ⟨one, one⟩

end


section

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =================================  `IntervalChain.reluReal`  ================================= --
-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The real network a ReLU chain reads as: `relu`, its derivative `1` above zero, else `0`. -/
noncomputable def IntervalChain.reluReal : ∀ {n k}, IntervalChain 𝕋 n k → Real.IntervalChain n k
  | _, _, .nil => .nil
  | _, _, .linear W b rest => .linear (toRealMat W) (toRealVec b) rest.reluReal
  | _, _, .act _ _ rest => .act Real.relu (fun x => if 0 < x then 1 else 0) rest.reluReal

end


section

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ====================================  `reluBoxEnclosure`  ==================================== --
-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The ReLU's image of a box, `[max l 0, max u 0]`: `reluEnclosure` with CORA.cpp's order of the
arguments of each maximum, which round-to-nearest tells apart at `-0`. -/
def reluBoxEnclosure (I : Interval 𝕋) : Interval 𝕋 := ⟨maximum I.inf zero, maximum I.sup zero⟩


-- ====================================  `reluDerEnclosure`  ==================================== --
-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- CORA's derivative of ReLU is `1` for `x > 0` and `0` otherwise. On a box it is `1` only when the
lower bound is certified positive, `0` only when the upper bound is certified nonpositive, and
`[0, 1]` across the kink. -/
def reluDerEnclosure (I : Interval 𝕋) : Interval 𝕋 :=
  ⟨if ltStrict zero I.inf then one else zero, if le I.sup zero then zero else one⟩


-- =====================================  `reluEnclosure`  ====================================== --
-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `[max 0 l, max 0 u]` of the box `[l, u]`: the activation `max 0` is monotone. -/
def reluEnclosure (I : Interval 𝕋) : Interval 𝕋 := ⟨maximum zero I.inf, maximum zero I.sup⟩


-- =================================  `SetBasedNet.errorBound`  ================================= --
-- Authors:       Claude Opus 5.5
-- Written:       03-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The bound `Σ_j |a_j| ρ_j` of `|a e|` over the error box `I`, `ρ_j = max(sup_j, -inf_j)`. -/
def SetBasedNet.errorBound {k : ℕ} (I : Interval (Vec 𝕋 k)) (a : Vec 𝕋 k) : 𝕋 :=
  sumUp fun j => mulUp (absolute (a j)) (maximum (I.sup j) (neg (I.inf j)))


-- ==================================  `SetBasedNet.largest`  =================================== --
-- Authors:       Claude Opus 5.5
-- Written:       03-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The largest of the values, the first of equal ones, `none` for none. -/
def SetBasedNet.largest (xs : List 𝕋) : Option 𝕋 :=
  xs.foldl (fun m x => match m with
    | none => some x
    | some a => some (maximum x a)) none


-- ===================================  `SetBasedNet.least`  ==================================== --
-- Authors:       Claude Opus 5.5
-- Written:       03-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The least of the values, the first of equal ones, `none` for none. -/
def SetBasedNet.least (xs : List 𝕋) : Option 𝕋 :=
  xs.foldl (fun m x => match m with
    | none => some x
    | some a => some (minimum a x)) none

end

end CORALean.Float


namespace CORALean

section

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ====================================  `ReluChain.asReal`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The real chain a float one denotes: every weight and bias read as a real. -/
def ReluChain.asReal : ∀ {n k : ℕ}, ReluChain 𝕋 n k → ReluChain ℝ n k
  | _, _, .nil => .nil
  | _, _, .linear W b rest => .linear (toRealMat W) (toRealVec b) rest.asReal
  | _, _, .relu pass rest => .relu pass rest.asReal


-- ====================================  `ReluChain.errors`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The neurons of a ReLU layer whose errors get a generator: those not carried on, in order. -/
def ReluChain.errors {n : ℕ} (pass : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter fun i => !pass i

end


section

open Matrix

variable {α : Type} [Semiring α] {n m k d : ℕ}


-- =====================================  `Schedule.head`  ====================================== --
-- Authors:       Claude Opus 5.5
-- Written:       05-September-2026
-- Last update:   23-September-2026
-- Reviewed:      ---

/-- The head layer's own pattern, cut to the width that layer has.

The head layer's own pattern, cut to the width that layer has: a layer reads its width here. -/
def Schedule.head (sch : Schedule) (n : ℕ) : OrderPattern n := fun i => sch 0 i.val


-- =====================================  `Schedule.tail`  ====================================== --
-- Authors:       Claude Opus 5.5
-- Written:       05-September-2026
-- Last update:   23-September-2026
-- Reviewed:      ---

/-- What the rest of a network reads, the head layer's pattern dropped. -/
def Schedule.tail (sch : Schedule) : Schedule := fun l => sch (l + 1)


-- =====================================  `WeightAcc.eval`  ===================================== --
-- Authors:       Claude Opus 5.5
-- Written:       03-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `x ↦ x` for nothing fused, `x ↦ W x + b` otherwise. -/
def WeightAcc.eval : ∀ {n d : ℕ}, WeightAcc α n d → (Fin n → α) → (Fin d → α)
  | _, _, .id, x => x
  | _, _, .aff W b, x => W *ᵥ x + b


-- ==================================  `WeightAcc.pushAffine`  ================================== --
-- Authors:       Claude Opus 5.5
-- Written:       03-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Follow the accumulated map by `x ↦ scale ⊙ x + offset`.

CORA's `W = diag(scale) * W; b = scale .* b + offset`. -/
def WeightAcc.pushAffine : WeightAcc α n d → (Fin d → α) → (Fin d → α) → WeightAcc α n d
  | .id, s, o => .aff (Matrix.diagonal s) o
  | .aff W b, s, o => .aff (Matrix.diagonal s * W) (fun i => s i * b i + o i)


-- ==================================  `WeightAcc.pushLinear`  ================================== --
-- Authors:       Claude Opus 5.5
-- Written:       03-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Follow the accumulated map by `x ↦ W₂ x + b₂`.

CORA's `W = layer.W * W; b = layer.W * b + layer.b`. -/
def WeightAcc.pushLinear : WeightAcc α n d → Mat α m d → (Fin m → α) → WeightAcc α n m
  | .id, W₂, b₂ => .aff W₂ b₂
  | .aff W b, W₂, b₂ => .aff (W₂ * W) (W₂ *ᵥ b + b₂)


-- ===================================  `WeightNetwork.eval`  =================================== --
-- Authors:       Claude Opus 5.5
-- Written:       03-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The composite of the layers' maps, first layer first. -/
def WeightNetwork.eval : ∀ {n m : ℕ}, WeightNetwork α n m → (Fin n → α) → (Fin m → α)
  | _, _, .nil, x => x
  | _, _, .cons L rest, x => rest.eval (L.eval x)

end

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
