module

public import CORALean.ContSet.ConZonotope.Float.Operations.ExcessHPolytope
public import CORALean.ContSet.ConZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.HPolytope.Float.Theorems.ErrFreeOfIsErrFree
public import CORALean.ContSet.HPolytope.Float.Theorems.MemNominalIffExact
public import CORALean.ContSet.HPolytope.Float.Theorems.ToSetEqNominal
public import CORALean.Global.LinProg.Certify.Theorems.CertifySound
public import CORALean.Global.LinProg.Certify.Theorems.WithBoundRowsFeasible

@[expose] public section

/-!
# What the certificate of `ConZonotope.excessHPolytope` proves

A point `x` of the set with factors `β` that satisfies the equalities of the polytope, and its rows
up to `t`, is the point `(t, x, β)` of the program. So a program proved empty leaves no such `x`,
and a proved lower bound is below every such `t` (`LinProg.certify_sound`).

## Inputs
* `boxRows` – whether the bounds of the factors enter as rows
* `cZ` – constrained zonotope
* `P` – H-polytope
* `q` – certificate
* `x` – point of the set
* `t` – excess of `x` over the rows

## Hypotheses
* `hq` – the operation returns `q`
* `hx` – `x` is a point of the set
* `heq` – `x` satisfies the equalities of the polytope
* `hle` – `x` satisfies the inequalities up to `t`

## Conclusion
* `q` does not claim emptiness, and its lower bound is at most `t`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic
open scoped Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- An entry of a matrix stored row-major. -/
private theorem aux_flat {M N : ℕ} (f : Fin M → Fin N → 𝕋) (a : Fin M)
    (v : Fin N) : -- --- CONCL ---
    (Array.ofFn fun k : Fin (M * N) =>
      f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).getD (a * N + v) zero
      = f a v := by -- --- PROOF ---
  have hlt : (a : ℕ) * N + v < M * N := by
    have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt a.2)
    rw [Nat.succ_mul] at this
    omega
  have hq : finProdFinEquiv.symm (⟨_, hlt⟩ : Fin (M * N)) = (a, v) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hlt, dif_pos, Option.getD_some, hq]

omit [ToRat 𝕋] in
/-- A box certified zero is the origin. -/
private theorem aux_zeroVec {k : ℕ} {v : Vec 𝕋 k} (h : HPolytope.isZeroVec v = true)
    (j : Fin k) : toReal (v j) = 0 := by
  exact (HPolytope.toReal_eq_of_eqScalar
    (List.all_eq_true.mp h j (List.mem_finRange j))).trans toReal_zero

/-- The values of the variables, in the program's numbering. -/
private noncomputable def aux_point (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (t : ℝ) (x : Vec ℝ n)
    (β : Vec ℝ cZ.h) : Fin (1 + (n + cZ.h)) → ℝ :=
  fun v => Sum.elim (fun _ => t) (Sum.elim x β) ((ConZonotope.step_excessIndex cZ).symm v)

omit [ToRat 𝕋] in
/-- A row against the point is the sum over the excess, the coordinates and the factors. -/
private theorem aux_row (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (t : ℝ) (x : Vec ℝ n) (β : Vec ℝ cZ.h)
    (f : ConZonotope.step_ExcessVar cZ → 𝕋) : -- --- CONCL ---
    ∑ v : Fin (1 + (n + cZ.h)), toReal (f ((ConZonotope.step_excessIndex cZ).symm v)) *
        aux_point cZ t x β v
      = toReal (f (.inl 0)) * t + (∑ k, toReal (f (.inr (.inl k))) * x k
        + ∑ j, toReal (f (.inr (.inr j))) * β j) := by -- --- PROOF ---
  rw [← Equiv.sum_comp (ConZonotope.step_excessIndex cZ)]
  simp only [aux_point, Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

omit [ToRat 𝕋] in
/-- The point with its factors and `t` is a point of the program's rows. -/
private theorem aux_rows (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (P : HPolytope 𝕋 (Vec 𝕋 n)) {t : ℝ}
    {x : Vec ℝ n} {β : Vec ℝ cZ.h}
    (hle : ∀ i, (toRealMat P.A *ᵥ x) i ≤ toReal (P.b i) + t)
    (heq : ∀ i, (toRealMat P.Ae *ᵥ x) i = toReal (P.be i))
    (hcle : ∀ i, (toRealMat cZ.P.A *ᵥ β) i ≤ toReal (cZ.P.b i))
    (hceq : ∀ i, (toRealMat cZ.P.Ae *ᵥ β) i = toReal (cZ.P.be i))
    (hx : ∀ r, x r = toReal (cZ.c r) + ∑ j, toReal (cZ.G j r) * β j) : -- --- CONCL ---
    (∀ i : Fin (cZ.step_excessRows P).rowsIneq, ∑ v : Fin (1 + (n + cZ.h)),
        toReal ((cZ.step_excessRows P).ineqAt i v) * aux_point cZ t x β v
          ≤ toReal ((cZ.step_excessRows P).bineq.getD i zero)) ∧
      ∀ i : Fin (cZ.step_excessRows P).rowsEq, ∑ v : Fin (1 + (n + cZ.h)),
        toReal ((cZ.step_excessRows P).eqAt i v) * aux_point cZ t x β v
          = toReal ((cZ.step_excessRows P).beq.getD i zero) := by -- --- PROOF ---
  constructor
  -- the inequality rows: `i` is a row of the polytope or one of the set's own
  · rintro ⟨i, hi⟩
    have hi' : i < P.m + cZ.P.m := by
      simp only [LinProg.rowsIneq, ConZonotope.step_excessRows, Array.size_ofFn] at hi
      split at hi <;> omega
    have hrow : ∀ v : Fin (1 + (n + cZ.h)), (cZ.step_excessRows P).ineqAt i v
        = cZ.step_excessLe P (finSumFinEquiv.symm ⟨i, hi'⟩)
          ((ConZonotope.step_excessIndex cZ).symm v) := fun v =>
      aux_flat (fun a v => cZ.step_excessLe P (finSumFinEquiv.symm a)
        ((ConZonotope.step_excessIndex cZ).symm v)) ⟨i, hi'⟩ v
    -- its right-hand side
    have hb : (cZ.step_excessRows P).bineq.getD i zero
        = Sum.elim P.b cZ.P.b (finSumFinEquiv.symm ⟨i, hi'⟩) := by
      simp only [ConZonotope.step_excessRows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi',
        dif_pos, Option.getD_some]
    simp only [hrow, hb]
    rw [aux_row cZ t x β (cZ.step_excessLe P (finSumFinEquiv.symm ⟨i, hi'⟩))]
    -- the excess lowers a row of the polytope by `t`; the set's own row holds at `β`
    rcases finSumFinEquiv.symm (⟨i, hi'⟩ : Fin (P.m + cZ.P.m)) with a | a
    · have h : ∑ k, toReal (P.A a k) * x k ≤ toReal (P.b a) + t := hle a
      simp only [ConZonotope.step_excessLe, Sum.elim_inl, toReal_neg, toReal_one, toReal_zero,
        zero_mul, Finset.sum_const_zero]
      linarith
    · have h : ∑ k, toReal (cZ.P.A a k) * β k ≤ toReal (cZ.P.b a) := hcle a
      simp only [ConZonotope.step_excessLe, Sum.elim_inr, toReal_zero, zero_mul,
        Finset.sum_const_zero]
      linarith
  -- the equality rows: of the polytope, of the point, or the set's own
  · rintro ⟨i, hi⟩
    have hi' : i < P.me + (n + cZ.P.me) := by
      simp only [LinProg.rowsEq, ConZonotope.step_excessRows, Array.size_ofFn] at hi
      split at hi <;> omega
    set r := (finSumFinEquiv.symm (⟨i, hi'⟩ : Fin (P.me + (n + cZ.P.me)))).map id
      finSumFinEquiv.symm with hr
    have hrow : ∀ v : Fin (1 + (n + cZ.h)), (cZ.step_excessRows P).eqAt i v
        = cZ.step_excessEq P r ((ConZonotope.step_excessIndex cZ).symm v) := fun v =>
      aux_flat (fun a v => cZ.step_excessEq P ((finSumFinEquiv.symm a).map id finSumFinEquiv.symm)
        ((ConZonotope.step_excessIndex cZ).symm v)) ⟨i, hi'⟩ v
    -- its right-hand side
    have hb : (cZ.step_excessRows P).beq.getD i zero
        = Sum.elim P.be (Sum.elim cZ.c cZ.P.be) r := by
      simp only [ConZonotope.step_excessRows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi',
        dif_pos, Option.getD_some, hr]
    simp only [hrow, hb]
    rw [aux_row cZ t x β (cZ.step_excessEq P r)]
    -- the middle block is `x = c + G β`
    rcases r with a | a | a
    · have h : ∑ k, toReal (P.Ae a k) * x k = toReal (P.be a) := heq a
      simp only [ConZonotope.step_excessEq, Sum.elim_inl, toReal_zero, zero_mul,
        Finset.sum_const_zero]
      linarith
    · have h1 : ∑ k, toReal (if k = a then (one : 𝕋) else zero) * x k = x a := by
        rw [Finset.sum_eq_single a]
        · rw [if_pos rfl, toReal_one, one_mul]
        · intro k _ hk; rw [if_neg hk, toReal_zero, zero_mul]
        · simp
      simp only [ConZonotope.step_excessEq, Sum.elim_inl, Sum.elim_inr, toReal_zero, toReal_neg,
        neg_mul, Finset.sum_neg_distrib, h1, hx a]
      ring
    · have h : ∑ k, toReal (cZ.P.Ae a k) * β k = toReal (cZ.P.be a) := hceq a
      simp only [ConZonotope.step_excessEq, Sum.elim_inr, toReal_zero, zero_mul,
        Finset.sum_const_zero]
      linarith

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- A stored bound of a factor is `b`, one of the other variables none. -/
private theorem aux_bound (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (b : 𝕋) {t : ℝ} {x : Vec ℝ n}
    {β : Vec ℝ cZ.h} (v : Fin (1 + (n + cZ.h))) {l : 𝕋}
    (h : (cZ.step_excessBound b).getD v none = some l) : -- --- CONCL ---
    l = b ∧ ∃ j, aux_point cZ t x β v = β j := by -- --- PROOF ---
  rw [Array.getD_eq_getD_getElem?, ConZonotope.step_excessBound, Array.getElem?_ofFn,
    dif_pos v.isLt, Option.getD_some] at h
  simp only [Fin.eta] at h
  unfold aux_point
  rcases hs : (ConZonotope.step_excessIndex cZ).symm v with a | a | j
  · rw [hs] at h; exact absurd h (by simp)
  · rw [hs] at h; exact absurd h (by simp)
  · rw [hs] at h
    exact ⟨(Option.some.inj h).symm, j, rfl⟩

omit [ToRat 𝕋] in
/-- The point is feasible, whichever way the bounds of the factors enter. -/
private theorem aux_feasible (boxRows : Bool) (cZ : ConZonotope 𝕋 (Vec 𝕋 n))
    (P : HPolytope 𝕋 (Vec 𝕋 n)) {t : ℝ} {x : Vec ℝ n} {β : Vec ℝ cZ.h} (hβ : ∀ j, |β j| ≤ 1)
    (h : (∀ i : Fin (cZ.step_excessRows P).rowsIneq, ∑ v : Fin (1 + (n + cZ.h)),
        toReal ((cZ.step_excessRows P).ineqAt i v) * aux_point cZ t x β v
          ≤ toReal ((cZ.step_excessRows P).bineq.getD i zero)) ∧
      ∀ i : Fin (cZ.step_excessRows P).rowsEq, ∑ v : Fin (1 + (n + cZ.h)),
        toReal ((cZ.step_excessRows P).eqAt i v) * aux_point cZ t x β v
          = toReal ((cZ.step_excessRows P).beq.getD i zero)) : -- --- CONCL ---
    ∃ z ∈ (cZ.step_excessProgram boxRows P).Feasible,
      LinProg.costOf cZ.step_excessCost z = t := by -- --- PROOF ---
  -- the bounds hold at the point
  have hlo : ∀ v : Fin (1 + (n + cZ.h)), ∀ l,
      (cZ.step_excessBound (neg one)).getD v none = some l → toReal l ≤ aux_point cZ t x β v := by
    intro v l hl
    obtain ⟨rfl, j, hj⟩ := aux_bound cZ _ (t := t) (x := x) (β := β) v hl
    rw [hj, toReal_neg, toReal_one]
    exact (abs_le.mp (hβ j)).1
  have hup : ∀ v : Fin (1 + (n + cZ.h)), ∀ u,
      (cZ.step_excessBound one).getD v none = some u → aux_point cZ t x β v ≤ toReal u := by
    intro v u hu
    obtain ⟨rfl, j, hj⟩ := aux_bound cZ _ (t := t) (x := x) (β := β) v hu
    rw [hj, toReal_one]
    exact (abs_le.mp (hβ j)).2
  -- the cost reads the first variable
  have hcost : LinProg.costOf cZ.step_excessCost (aux_point cZ t x β) = t := by
    have hentry : ∀ v : Fin (1 + (n + cZ.h)), cZ.step_excessCost.getD v zero
        = if v.1 = 0 then one else zero := fun v => by
      rw [Array.getD_eq_getD_getElem?, ConZonotope.step_excessCost, Array.getElem?_ofFn,
        dif_pos v.isLt]
      rfl
    unfold LinProg.costOf
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (1 + (n + cZ.h)))]
    · have h0 : (ConZonotope.step_excessIndex cZ).symm ⟨0, by omega⟩ = .inl 0 := by
        rw [Equiv.symm_apply_eq]; ext; simp [ConZonotope.step_excessIndex]
      rw [hentry, if_pos rfl, toReal_one, one_mul, aux_point, h0]
      rfl
    -- every other variable costs nothing
    · intro v _ hv
      have h0 : (v : ℕ) ≠ 0 := fun e => hv (Fin.ext e)
      rw [hentry, if_neg h0, toReal_zero, zero_mul]
    · simp
  -- the bounds as rows, or as the solver's bounds
  by_cases hrows : (boxRows || !ltStrict zero (divUp one zero : 𝕋)) = true
  · rw [ConZonotope.step_excessProgram, if_pos hrows] at *
    exact ⟨aux_point cZ t x β, (LinProg.withBoundRows_feasible (cZ.step_excessRows P) _ _
      (show 0 < 1 + (n + cZ.h) by omega) (aux_point cZ t x β)).mpr
      ⟨h.1, h.2, fun v => ⟨hlo v, hup v⟩⟩, hcost⟩
  · have hinf : ltStrict zero (divUp one zero : 𝕋) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or] at hrows
      simpa using hrows.2
    rw [ConZonotope.step_excessProgram, if_neg hrows]
    -- a finite entry of the solver's bounds is a bound, an infinite one none
    have hget : ∀ (b d : 𝕋) (v : Fin (1 + (n + cZ.h))),
        ((cZ.step_excessBound b).map (·.getD d)).getD v zero
          = ((cZ.step_excessBound b).getD v none).getD d := by
      intro b d v
      have hs : (v : ℕ) < (cZ.step_excessBound b).size := by
        simp [ConZonotope.step_excessBound]
      simp [Array.getD_eq_getD_getElem?, hs]
    -- so the lower and the upper bounds of the solver hold at the point
    refine ⟨aux_point cZ t x β, ⟨h.1, h.2, fun v => ⟨fun l hl => ?_, fun u hu => ?_⟩⟩, hcost⟩
    · unfold LinProg.lowerAt at hl
      split at hl
      · rename_i hfin
        obtain rfl := Option.some.inj hl
        change (!((cZ.step_excessBound (neg one)).map (·.getD (neg (divUp one zero)))).isEmpty &&
          LinProg.isFiniteBound (((cZ.step_excessBound (neg one)).map
            (·.getD (neg (divUp one zero)))).getD v zero)) = true at hfin
        show toReal (((cZ.step_excessBound (neg one)).map
          (·.getD (neg (divUp one zero)))).getD v zero) ≤ _
        rw [hget] at hfin ⊢
        cases hb : (cZ.step_excessBound (neg one)).getD v none with
        | some l => exact hlo v l hb
        -- an infinity is not a finite bound
        | none =>
          rw [hb] at hfin
          simp only [Option.getD_none, LinProg.isFiniteBound, hinf, Bool.not_true, Bool.false_or,
            Bool.and_eq_true] at hfin
          exact absurd (toReal_lt_of_ltStrict hfin.2.1) (lt_irrefl _)
      · exact absurd hl (by simp)
    -- the upper bounds likewise
    · unfold LinProg.upperAt at hu
      split at hu
      · rename_i hfin
        obtain rfl := Option.some.inj hu
        change (!((cZ.step_excessBound one).map (·.getD (divUp one zero))).isEmpty &&
          LinProg.isFiniteBound (((cZ.step_excessBound one).map
            (·.getD (divUp one zero))).getD v zero)) = true at hfin
        show _ ≤ toReal (((cZ.step_excessBound one).map (·.getD (divUp one zero))).getD v zero)
        rw [hget] at hfin ⊢
        cases hb : (cZ.step_excessBound one).getD v none with
        | some l => exact hup v l hb
        -- an infinity is not a finite bound
        | none =>
          rw [hb] at hfin
          simp only [Option.getD_none, LinProg.isFiniteBound, hinf, Bool.not_true, Bool.false_or,
            Bool.and_eq_true] at hfin
          exact absurd (toReal_lt_of_ltStrict hfin.2.2) (lt_irrefl _)
      · exact absurd hu (by simp)


-- =======================================  MAIN THEOREM  ======================================= --

/-- A point of the set in the polytope's equalities and in its rows up to `t` refutes emptiness, and
the lower bound is at most `t`. -/
theorem ConZonotope.excessHPolytope_sound {boxRows : Bool} {cZ : ConZonotope 𝕋 (Vec 𝕋 n)}
    {P : HPolytope 𝕋 (Vec 𝕋 n)} {q : LinProgCertificate 𝕋}
    (hq : cZ.excessHPolytope boxRows P = .ok q) {x : Vec ℝ n} (hx : x ∈ cZ.toSet) {t : ℝ}
    (heq : ∀ i, (toRealMat P.Ae *ᵥ x) i = toReal (P.be i))
    (hle : ∀ i, (toRealMat P.A *ᵥ x) i ≤ toReal (P.b i) + t) : -- --- CONCL ---
    q.empty = false ∧ ∀ v ∈ q.lower, toReal v ≤ t := by -- --- PROOF ---
  unfold ConZonotope.excessHPolytope at hq
  simp only [bind, Except.bind, pure, Except.pure] at hq
  split at hq
  · simp [throw, throwThe, MonadExceptOf.throw] at hq
  rename_i hfree
  -- the sets passed the check: no slacks and no error boxes
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hfree
  obtain ⟨⟨⟨hP, hcP⟩, hinf⟩, hsup⟩ := hfree
  cases hc : (cZ.step_excessProgram boxRows P).certify
      [cZ.step_excessCost] with
  | error e => rw [hc] at hq; simp at hq
  | ok qs =>
    rw [hc] at hq
    dsimp only at hq
    split at hq
    case h_2 => simp [throw, throwThe, MonadExceptOf.throw] at hq
    case h_1 p =>
      obtain rfl := Except.ok.inj hq
      -- what the certificate claims
      have hs := LinProg.certify_sound _ _ hc p (List.mem_singleton_self p)
      -- the certificate is of the one cost
      have hp1 : p.1 = cZ.step_excessCost := by
        unfold LinProg.certify LinProg.certifyExact at hc
        simp only [bind, Except.bind, pure, Except.pure, List.map_cons, List.map_nil,
          List.zipIdx_cons, List.zipIdx_nil] at hc
        split at hc
        · simp at hc
        · rename_i r hr
          split at hr
          · simp at hr
          · obtain rfl := Except.ok.inj hr
            simp only [List.map_cons, List.map_nil, Except.ok.injEq, List.cons.injEq,
              and_true] at hc
            rw [← hc]
      -- the factors of `x`; the error box is the origin
      obtain ⟨y, hy, e, he, rfl⟩ := hx
      have he0 : e = 0 := funext fun i => by
        have h := he i
        have h1 : toReal (cZ.I_error.inf i) ≤ e i := h.1
        have h2 : e i ≤ toReal (cZ.I_error.sup i) := h.2
        rw [aux_zeroVec hinf i] at h1
        rw [aux_zeroVec hsup i] at h2
        exact le_antisymm h2 h1
      subst he0
      -- its factors make the program's point
      obtain ⟨β, hβ, hβP, hyβ⟩ := ConZonotope.mem_nominalSet_iff.mp hy
      obtain ⟨hcle, hceq⟩ := (HPolytope.mem_nominal_iff_exact
        (HPolytope.errFree_of_isErrFree hcP).2).mp hβP
      simp only [add_zero] at heq hle
      obtain ⟨z, hz, hcost⟩ := aux_feasible boxRows cZ P hβ
        (aux_rows cZ P hle heq hcle hceq hyβ)
      refine ⟨Bool.eq_false_iff.mpr fun h => ?_, fun v hv => ?_⟩
      · have := hs.2.2.2 h
        rw [this] at hz
        exact hz
      · rw [← hcost, ← hp1]
        exact hs.1 v hv z hz

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
