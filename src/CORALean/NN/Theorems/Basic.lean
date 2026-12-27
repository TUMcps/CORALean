module

public import CORALean.ContSet.Interval.Float.Theorems.MulBetweenCorners
public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.NN.Definitions.Basic
public import CORALean.NN.Definitions.Encloses
public import CORALean.NN.Layers.Definitions.Relu
public import CORALean.NN.Layers.Theorems.ActivationNameRangeMem
public import CORALean.NN.Layers.Instances
public import CORALean.NN.Operations.Basic
public import CORALean.NN.Operations.ChainEval
public import CORALean.NN.Operations.RefinableLayerAtPattern
public import CORALean.NN.Operations.ScheduleCons
public import CORALean.NN.Operations.WeightAccLayer
public import CORALean.NN.Operations.WeightLayerEval
public import CORALean.NN.Theorems.ImageSubset
public import CORALean.NN.Theorems.EnclosesEval

@[expose] public section

/-!
# `NN/Theorems`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {I J : Bracket 𝕋} {a b : ℝ}


-- ==================================  `Bracket.Decides.both`  ================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Two right tests, together. -/
theorem Bracket.Decides.both {s t : Option Bool} {P Q : Prop} (hs : Bracket.Decides s P)
    (ht : Bracket.Decides t Q) : Bracket.Decides (Bracket.both s t) (P ∧ Q) := by
  rcases s with _ | _ | _ <;> rcases t with _ | _ | _ <;> intro v hv <;> cases v <;>
    simp_all [Bracket.both, Bracket.Decides]


-- ==================================  `Bracket.Decides.not`  =================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- A right test, negated. -/
theorem Bracket.Decides.not {t : Option Bool} {P : Prop} (ht : Bracket.Decides t P) :
    Bracket.Decides (t.map Bool.not) (¬P) := by
  rcases t with _ | _ | _ <;> intro v hv <;> cases v <;> simp_all [Bracket.Decides]


-- ==================================  `Bracket.Decides.pick`  ================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The chosen bracket holds the chosen number. -/
theorem Bracket.Decides.pick {t : Option Bool} {P : Prop} [Decidable P] (ht : Decides t P)
    (hI : P → I.Holds a) (hJ : ¬P → J.Holds b) : (pick t I J).Holds (if P then a else b) := by
  rcases t with _ | _ | _ <;> by_cases P <;> simp_all [Bracket.pick, Decides, Holds,
    toReal_minimum, toReal_maximum]


-- ===================================  `Bracket.Holds.abs`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The absolute value lies in its bracket. -/
theorem Bracket.Holds.abs (h : I.Holds a) : I.abs.Holds |a| := by
  simp only [Bracket.Holds, Bracket.abs, toReal_maximum, toReal_zero, toReal_neg, max_le_iff]
  exact ⟨⟨abs_nonneg a, h.1.trans (le_abs_self a), (neg_le_neg h.2).trans (neg_le_abs a)⟩,
    abs_le'.mpr ⟨le_max_of_le_right h.2, le_max_of_le_left (neg_le_neg h.1)⟩⟩


-- ===================================  `Bracket.Holds.add`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The sum lies in the brackets' sum. -/
theorem Bracket.Holds.add (h : I.Holds a) (h' : J.Holds b) : (I + J).Holds (a + b) :=
  ⟨(addDown_le_add _ _).trans (add_le_add h.1 h'.1),
    (add_le_add h.2 h'.2).trans (add_le_addUp _ _)⟩


-- ===================================  `Bracket.Holds.div`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The quotient by a positive float lies in the bracket's. -/
theorem Bracket.Holds.div (h : I.Holds a) {d : 𝕋} (hd : 0 < toReal d) :
    (I.div d).Holds (a / toReal d) :=
  ⟨(divDown_le_div _ _ hd).trans (div_le_div_of_nonneg_right h.1 hd.le),
    (div_le_div_of_nonneg_right h.2 hd.le).trans (div_le_divUp _ _ hd)⟩


-- ===================================  `Bracket.Holds.half`  =================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The half lies in the bracket's. -/
theorem Bracket.Holds.half (h : I.Holds a) : I.half.Holds (a / 2) := by
  simp only [Bracket.half, Bracket.Holds, toReal_half]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩


-- ===================================  `Bracket.Holds.isLe`  =================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The test of `a ≤ b` is right. -/
theorem Bracket.Holds.isLe (h : I.Holds a) (h' : J.Holds b) : Decides (I.isLe J) (a ≤ b) := by
  unfold Bracket.isLe; intro v hv; split_ifs at hv with h₁ h₂ <;> cases hv
  · simpa using (h.2.trans (toReal_le_of_le h₁)).trans h'.1
  · simpa using (h'.2.trans_lt (toReal_lt_of_ltStrict h₂)).trans_le h.1


-- ==================================  `Bracket.Holds.isNeg`  =================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The test of `a < 0` is right. -/
theorem Bracket.Holds.isNeg (h : I.Holds a) : Decides I.isNeg (a < 0) := by
  unfold Bracket.isNeg; intro v hv; split_ifs at hv with h₁ h₂ <;> cases hv
  · simpa using h.2.trans_lt ((toReal_lt_of_ltStrict h₁).trans_eq toReal_zero)
  · simpa using (toReal_zero.symm.trans_le (toReal_le_of_le h₂)).trans h.1


-- ===================================  `Bracket.Holds.max`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The larger number lies in the larger bracket. -/
theorem Bracket.Holds.max (h : I.Holds a) (h' : J.Holds b) : (I.max J).Holds (Max.max a b) := by
  simp only [Bracket.Holds, Bracket.max, toReal_maximum]
  exact ⟨max_le_max h.1 h'.1, max_le_max h.2 h'.2⟩


-- ===================================  `Bracket.Holds.min`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The smaller number lies in the smaller bracket. -/
theorem Bracket.Holds.min (h : I.Holds a) (h' : J.Holds b) : (I.min J).Holds (Min.min a b) := by
  simp only [Bracket.Holds, Bracket.min, toReal_minimum]
  exact ⟨min_le_min h.1 h'.1, min_le_min h.2 h'.2⟩


-- ===================================  `Bracket.Holds.mul`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The product lies in the brackets' product. -/
theorem Bracket.Holds.mul (h : I.Holds a) (h' : J.Holds b) : (I * J).Holds (a * b) :=
  Interval.mul_between_corners h.1 h.2 h'.1 h'.2


-- ===================================  `Bracket.Holds.neg`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The negative lies in the bracket's. -/
theorem Bracket.Holds.neg (h : I.Holds a) : (-I).Holds (-a) :=
  ⟨(toReal_neg I.hi).trans_le (neg_le_neg h.2),
    (neg_le_neg h.1).trans_eq (toReal_neg I.lo).symm⟩


-- =================================  `Bracket.Holds.negPart`  ================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The negative part lies in the bracket's. -/
theorem Bracket.Holds.negPart (h : I.Holds a) : I.negPart.Holds (Min.min a 0) := by
  simp only [Bracket.Holds, Bracket.negPart, toReal_minimum, toReal_zero]
  exact ⟨min_le_min_right 0 h.1, min_le_min_right 0 h.2⟩


-- =================================  `Bracket.Holds.sigmoid`  ================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The sigmoid lies in its bracket. -/
theorem Bracket.Holds.sigmoid [ToRat 𝕋] (k : ℕ) (h : I.Holds a) :
    (I.sigmoid k).Holds (Real.sigmoid a) :=
  ActivationName.sigmoid.range_mem k h.1 h.2 _ rfl


-- ===================================  `Bracket.Holds.sub`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The difference lies in the brackets' difference. -/
theorem Bracket.Holds.sub (h : I.Holds a) (h' : J.Holds b) : (I - J).Holds (a - b) :=
  ⟨(subDown_le_sub _ _).trans (sub_le_sub h.1 h'.2),
    (sub_le_sub h.2 h'.1).trans (sub_le_subUp _ _)⟩


-- ===================================  `Bracket.holds_one`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The bracket of `1`. -/
theorem Bracket.holds_one : (Bracket.point (one : 𝕋)).Holds 1 := ⟨toReal_one.le, toReal_one.ge⟩


-- ==================================  `Bracket.holds_point`  =================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- A float lies in its bracket. -/
theorem Bracket.holds_point (c : 𝕋) : (Bracket.point c).Holds (toReal c) := ⟨le_rfl, le_rfl⟩


-- ===================================  `Bracket.holds_sum`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The sum of a family lies in the sum of its brackets. -/
theorem Bracket.holds_sum {n : ℕ} {I : Fin n → Bracket 𝕋} {a : Fin n → ℝ}
    (h : ∀ i, (I i).Holds (a i)) : (Bracket.sum I).Holds (∑ i, a i) :=
  ⟨(sumDown_le_sum _).trans (Finset.sum_le_sum fun i _ => (h i).1),
    (Finset.sum_le_sum fun i _ => (h i).2).trans (sum_le_sumUp _)⟩


-- ===================================  `Bracket.holds_zero`  =================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The bracket of `0`. -/
theorem Bracket.holds_zero : (Bracket.point (zero : 𝕋)).Holds 0 :=
  ⟨toReal_zero.le, toReal_zero.ge⟩

end CORALean.Float


namespace CORALean

open Matrix

variable {α : Type} [Semiring α] {n m k d : ℕ}


-- ===================================  `CatCond.mem_ge_iff`  =================================== --
-- Authors:       Claude Opus 5.5
-- Written:       19-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The guard `CatCond.ge i j` holds at `x` exactly when `xᵢ ≥ xⱼ`. -/
theorem CatCond.mem_ge_iff (i j : Fin n) (x : Vec ℝ n) :
    x ∈ (CatCond.ge i j).toSet ↔ x j ≤ x i :=
  ⟨fun h => sub_nonpos.mp (h ⟨0, Nat.zero_lt_one⟩), fun h _ => sub_nonpos.mpr h⟩


-- ==================================  `CatCond.mem_neg_iff`  =================================== --
-- Authors:       Claude Opus 5.5
-- Written:       19-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The guard `CatCond.neg i` holds at `x` exactly when `xᵢ < 0`. -/
theorem CatCond.mem_neg_iff (i : Fin n) (x : Vec ℝ n) :
    x ∈ (CatCond.neg i).toSet ↔ x i < 0 :=
  ⟨fun h => h ⟨0, Nat.zero_lt_one⟩, fun h _ => h⟩


-- =================================  `CatCond.mem_nonneg_iff`  ================================= --
-- Authors:       Claude Opus 5.5
-- Written:       19-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The guard `CatCond.nonneg i` holds at `x` exactly when `xᵢ ≥ 0`. -/
theorem CatCond.mem_nonneg_iff (i : Fin n) (x : Vec ℝ n) :
    x ∈ (CatCond.nonneg i).toSet ↔ 0 ≤ x i :=
  ⟨fun h => neg_nonpos.mp (h ⟨0, Nat.zero_lt_one⟩), fun h _ => neg_nonpos.mpr h⟩


-- ====================================  `Chain.eval_cons`  ===================================== --
-- Authors:       Claude Opus 5.5
-- Written:       07-September-2026
-- Last update:   23-September-2026
-- Reviewed:      ---

/-- The head map first, then the rest's composite, by definition; stated so that a rewrite can name
it. -/
theorem Chain.eval_cons {k : ℕ} (f : Vec ℝ n → Vec ℝ m) (rest : Chain m k) (x : Vec ℝ n) :
    (Chain.cons f rest).eval x = rest.eval (f x) := rfl


-- =====================================  `Chain.eval_nil`  ===================================== --
-- Authors:       Claude Opus 5.5
-- Written:       07-September-2026
-- Last update:   23-September-2026
-- Reviewed:      ---

/-- By definition; stated so that a rewrite can name it. -/
theorem Chain.eval_nil (x : Vec ℝ n) : (Chain.nil : Chain n n).eval x = x := rfl


-- ===================================  `Schedule.head_cons`  =================================== --
-- Authors:       Claude Opus 5.5
-- Written:       05-September-2026
-- Last update:   23-September-2026
-- Reviewed:      ---

/-- Every index of the pattern is under the layer's width, so `cons`'s padding is never read. -/
theorem Schedule.head_cons (t : OrderPattern n) (sch : Schedule) :
    Schedule.head (Schedule.cons t sch) n = t := by
  funext i
  -- every index of the pattern is under the width, so the padding is not reached
  exact dif_pos i.isLt


-- ==================================  `WeightAcc.layer_eval`  ================================== --
-- Authors:       Claude Opus 5.5
-- Written:       03-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `acc.layer` and `acc` have the same map. -/
theorem WeightAcc.layer_eval (acc : WeightAcc α n d) (x : Fin n → α) :
    acc.layer.eval x = acc.eval x := by
  cases acc <;> rfl

end CORALean


namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =============================  `identityDerEnclosure_encloses`  ============================== --
-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   ---
-- Reviewed:      15-October-2026 (Tobias Ladner)

/-- The derivative is the constant `1`, and `1` reads as `1`. -/
theorem identityDerEnclosure_encloses :
    EnclosesScalar (identityDerEnclosure (𝕋 := 𝕋)) (fun _ => 1) :=
  fun _ _ _ _ => by simp [identityDerEnclosure, toReal_one]


-- ===============================  `identityEnclosure_encloses`  =============================== --
-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `id` is its own enclosure: a point of the box is a point of the box. -/
theorem identityEnclosure_encloses : EnclosesScalar (id : Interval 𝕋 → Interval 𝕋) id :=
  fun _ _ hl hu => ⟨hl, hu⟩


-- =================================  `reluEnclosure_encloses`  ================================= --
-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Monotonicity of `relu`, and `maximum` reads as `max`. -/
theorem reluEnclosure_encloses : EnclosesScalar (reluEnclosure (𝕋 := 𝕋)) Real.relu :=
  fun _ _ hl hu => by
    simp only [reluEnclosure, toReal_maximum, toReal_zero, Real.relu, max_comm _ (0 : ℝ)]
    exact ⟨max_le_max le_rfl hl, max_le_max le_rfl hu⟩


-- =================================  `toRealMat_map_absolute`  ================================= --
-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `absolute` is exact, so reading `W.map absolute` as reals is the entrywise absolute value of the
real reading of `W`. -/
theorem toRealMat_map_absolute {m n : ℕ} (W : Mat 𝕋 m n) :
    (toRealMat W).map abs = toRealMat (W.map absolute) :=
  funext fun _ => funext fun _ => (toReal_absolute _).symm

end CORALean.Float


namespace CORALean

open ContSet ContSetLike

variable {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] {n m : ℕ}


-- ==============================  `NeuralNetwork.enclose_outer`  =============================== --
-- Authors:       Claude Opus 5.5
-- Written:       24-September-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Its own function, on every input set, with no hypothesis: `sound_eval` read through
`Encloses.image_subset`. This is the guarantee a network gives as an `Enclose` kind. -/
theorem NeuralNetwork.enclose_outer (nn : NeuralNetwork S n m) (X : S n) :
    nn.eval.out '' toSet X ⊆ toSet (nn.enclose X) :=
  (NeuralNetwork.encloses_eval nn).image_subset X


-- =============================  `NeuralNetwork.encloses_output`  ============================== --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   24-September-2026
-- Reviewed:      ---

/-- The identity at `output`, which is the constructor read at `f = id`. -/
theorem NeuralNetwork.encloses_output : (NeuralNetwork.output : NeuralNetwork S n n).Encloses id :=
  .output fun _ => rfl


-- =============================  `NeuralNetwork.ofLayer_encloses`  ============================= --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   24-September-2026
-- Reviewed:      ---

/-- A single layer, sound at the function it is sound at. -/
theorem NeuralNetwork.ofLayer_encloses {Layer : ℕ → ℕ → Type} [Enclose Layer S] {curr : Layer n m}
    {f : Vec ℝ n → Vec ℝ m} (h : (Enclose.toLayer (S := S) curr).Encloses f) :
    (NeuralNetwork.ofLayer (S := S) curr).Encloses f :=
  .layer h (.output fun _ => rfl) fun _ => rfl


-- ===========================  `RefinableLayer.atPattern_encloses`  ============================ --
-- Authors:       Claude Opus 5.5
-- Written:       05-September-2026
-- Last update:   23-September-2026
-- Reviewed:      ---

/-- At the refinable layer's own `eval`, whatever the pattern: the obligation is stored once and
asked at each. -/
theorem RefinableLayer.atPattern_encloses (L : RefinableLayer S n m) (t : OrderPattern n) :
    (Enclose.toLayer (S := S) (L.atPattern t)).Encloses L.eval :=
  ⟨L.enclose_outer t⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
