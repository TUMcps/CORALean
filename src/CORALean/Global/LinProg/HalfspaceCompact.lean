module

public import CORALean.Global.LinProg.HalfspaceRows
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.RatUp
public import CORALean.Global.StepOf
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# CORA.cpp's normalization and first compaction of a polytope's rows, in its order

CORA.cpp's `priv_compact.cpp` on the host rows: the offsets made ±1, the rows made of length 1,
the equalities as two inequalities, the rows zero up to eps dropped (the set empty where a row that
is exactly zero has no solution) and a pair of exactly opposite rows made one equality. The last
three are proved of `toSet`: equal, outer with a sound empty verdict, and equal; the two
normalizations round their divisions and tilt the halfspaces, so nothing is proved of them.

## Inputs
* `H` – the rows

## Output
* the rows, and for `compactZerosFloat` whether the set is empty; none without a machine root
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋]

namespace HalfspaceCompact


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `std::abs`. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_abs (x : 𝕋) : 𝕋 := if le zero x then x else FloatOps.neg x

/-- `within_tol(a, b, tol)`: equal, else not infinite and `|a - b| ≤ tol` or
`|a - b| ≤ tol · fmin(|a|, |b|)`. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_withinTol (a b tol : 𝕋) : Bool :=
  let inf : 𝕋 := divUp one zero
  if le a b && le b a then true
  else if le inf (step_abs a) || le inf (step_abs b) then false
  else
    let d := step_abs (addUp a (FloatOps.neg b))
    let m := if ltStrict (step_abs b) (step_abs a) then step_abs b else step_abs a
    le d tol || le d (mulUp tol m)

/-- `eps`, `2^-52`. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_eps : 𝕋 := ratUp ((1 : ℚ) / 2 ^ 52)

/-- Zero up to eps. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_isZero (x : 𝕋) : Bool := step_withinTol x zero step_eps

/-- The row divided entry by entry. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_divide (row : Array 𝕋) (d : 𝕋) : Array 𝕋 := row.map (divUp · d)

/-- `x != 0`, the machine's. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_nonzero (x : 𝕋) : Bool := !(le x zero && le zero x)

/-- `priv_dot`: the products added in order, from zero. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_dot (a b : Array 𝕋) : 𝕋 :=
  (List.range a.size).foldl (fun s k => addUp s (mulUp (a.getD k zero) (b.getD k zero))) zero

/-- A zero row: every entry zero up to eps. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_zeroRow (a : Array 𝕋) : Bool := a.all step_isZero

/-- A row whose entries are all exactly zero. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_exactZeroRow (a : Array 𝕋) : Bool := a.all fun x => le x zero && le zero x

/-- `x = -y`, exactly. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_opposite (x y : 𝕋) : Bool := le x (FloatOps.neg y) && le (FloatOps.neg y) x

/-- The rows and offsets kept where `keep` holds. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_select (A : Array (Array 𝕋)) (b : Array 𝕋) (keep : Array Bool) :
    Array (Array 𝕋) × Array 𝕋 :=
  let idx := (List.range A.size).filter (keep.getD · true)
  (idx.toArray.map (A.getD · #[]), idx.toArray.map (b.getD · zero))

end HalfspaceCompact

open HalfspaceCompact


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

namespace HalfspaceCompact

open SoundFloatArithmetic

variable [SoundFloatArithmetic 𝕋]

/-- A row that is exactly zero has the value zero. -/
private theorem aux_rowValue_zero {n : ℕ} (a : Array 𝕋) (h : step_exactZeroRow a = true)
    (x : Fin n → ℝ) : -- --- CONCL ---
    ∑ k : Fin n, toReal (a.getD k zero) * x k = 0 := by -- --- PROOF ---
  refine Finset.sum_eq_zero fun k _ => ?_
  have h0 : toReal (a.getD k zero) = 0 := by
    by_cases hk : (k : ℕ) < a.size
    · have := Array.all_eq_true.mp h k hk
      rw [Bool.and_eq_true] at this
      have e : a.getD k zero = a[(k : ℕ)] := by simp [Array.getD, hk]
      have h1 := toReal_le_of_le this.1
      have h2 := toReal_le_of_le this.2
      rw [toReal_zero] at h1 h2
      rw [e]
      exact le_antisymm h1 h2
    · simp [Array.getD, hk, toReal_zero]
  rw [h0, zero_mul]

/-- Entry `i` of a list mapped into an array. -/
private theorem aux_getD_map {α : Type} (l : List ℕ) (f : ℕ → α) (i : ℕ) (d : α)
    (hi : i < l.length) : (l.toArray.map f).getD i d = f l[i] := by
  simp [Array.getD, hi]

omit [SoundFloatArithmetic 𝕋] in
/-- The selection is the list of kept indices mapped to their rows and offsets. -/
private theorem aux_select_eq (A : Array (Array 𝕋)) (b : Array 𝕋) (keep : Array Bool) :
    ∃ l : List ℕ, (∀ j, j ∈ l ↔ j < A.size ∧ keep.getD j true = true) ∧
      step_select A b keep = (l.toArray.map (A.getD · #[]), l.toArray.map (b.getD · zero)) :=
  ⟨(List.range A.size).filter (keep.getD · true), fun j => by
    rw [List.mem_filter, List.mem_range], rfl⟩

omit [SoundFloatArithmetic 𝕋] in
/-- A selection of the rows is a row of the original, with its offset. -/
private theorem aux_select (A : Array (Array 𝕋)) (b : Array 𝕋) (keep : Array Bool) (i : ℕ)
    (hi : i < (step_select A b keep).1.size) :
    ∃ j < A.size, keep.getD j true = true ∧ (step_select A b keep).1.getD i #[] = A.getD j #[] ∧
      (step_select A b keep).2.getD i zero = b.getD j zero := by
  obtain ⟨l, hl, e⟩ := aux_select_eq A b keep
  have hi' : i < l.length := by simpa [e] using hi
  have hmem := (hl _).mp (List.getElem_mem hi')
  refine ⟨l[i], hmem.1, hmem.2, ?_, ?_⟩ <;> rw [e] <;> exact aux_getD_map l _ i _ hi'

omit [SoundFloatArithmetic 𝕋] in
/-- Every row kept by the selection is among the selected rows. -/
private theorem aux_mem_select (A : Array (Array 𝕋)) (b : Array 𝕋) (keep : Array Bool) (j : ℕ)
    (hj : j < A.size) (hk : keep.getD j true = true) :
    ∃ i < (step_select A b keep).1.size, (step_select A b keep).1.getD i #[] = A.getD j #[] ∧
      (step_select A b keep).2.getD i zero = b.getD j zero := by
  obtain ⟨l, hl, e⟩ := aux_select_eq A b keep
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hl j).mpr ⟨hj, hk⟩)
  refine ⟨i, by simpa [e] using hi, ?_, ?_⟩ <;> rw [e] <;> exact aux_getD_map l _ i _ hi

end HalfspaceCompact


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `priv_normalize_offsets`: an inequality divided by `|b|`, its offset `±1`; an equality divided
by `be`, its offset `1`; a zero offset stays. -/
def HalfspaceRows.normalizeOffsetsFloat (H : HalfspaceRows 𝕋) : HalfspaceRows 𝕋 :=
  let ineq := (List.range H.A.size).toArray.map fun i =>
    let a := H.A.getD i #[]
    let c := H.b.getD i zero
    if step_nonzero c then (step_divide a (step_abs c), if ltStrict zero c then one
      else FloatOps.neg one)
    else (a, c)
  let eq := (List.range H.Ae.size).toArray.map fun i =>
    let a := H.Ae.getD i #[]
    let c := H.be.getD i zero
    if step_nonzero c then (step_divide a c, one) else (a, c)
  { H with A := ineq.map (·.1), b := ineq.map (·.2), Ae := eq.map (·.1), be := eq.map (·.2) }

/-- `priv_normalize_rows`: a row of length not zero up to eps divided by its length, its offset
too; none without the machine's square root. -/
def HalfspaceRows.normalizeRowsFloat (H : HalfspaceRows 𝕋) : Option (HalfspaceRows 𝕋) := do
  let root ← sqrtUpOverride (𝕋 := 𝕋)
  let scale := fun (A : Array (Array 𝕋)) (b : Array 𝕋) => (List.range A.size).toArray.map fun i =>
    let a := A.getD i #[]
    let norm := root 20 (step_dot a a)
    if step_isZero norm then (a, b.getD i zero)
    else (step_divide a norm, divUp (b.getD i zero) norm)
  let ineq := scale H.A H.b
  let eq := scale H.Ae H.be
  pure { H with A := ineq.map (·.1), b := ineq.map (·.2), Ae := eq.map (·.1), be := eq.map (·.2) }

/-- `priv_equality_to_inequality`: the inequalities, then each equality as `a x ≤ b`, then each as
`-a x ≤ -b`. -/
def HalfspaceRows.equalityToInequalityFloat (H : HalfspaceRows 𝕋) :
    Array (Array 𝕋) × Array 𝕋 :=
  (H.A ++ H.Ae ++ H.Ae.map (·.map FloatOps.neg), H.b ++ H.be ++ H.be.map FloatOps.neg)

/-- `priv_compact_zeros`: empty (all rows cleared) if a row that is exactly zero has no solution
(`0 ≤ b` with `b < 0`, `0 = be` with `be ≠ 0`, not within `tol` of 0), else the rows zero up to eps
go. -/
def HalfspaceRows.compactZerosFloat (H : HalfspaceRows 𝕋) (tol : 𝕋) : HalfspaceRows 𝕋 × Bool :=
  -- 1. a zero row without a solution: the set is empty
  let badIneq := (List.range H.A.size).any fun i =>
    let c := H.b.getD i zero
    step_exactZeroRow (H.A.getD i #[]) && ltStrict c zero && !step_withinTol c zero tol
  let badEq := (List.range H.Ae.size).any fun i =>
    let c := H.be.getD i zero
    step_exactZeroRow (H.Ae.getD i #[]) && (ltStrict c zero || ltStrict zero c) &&
      !step_withinTol c zero tol
  if badIneq || badEq then ({ H with A := #[], b := #[], Ae := #[], be := #[] }, true)
  else
    -- 2. the zero rows go
    let (A, b) := step_select H.A H.b (H.A.map fun a => !step_zeroRow a)
    let (Ae, be) := step_select H.Ae H.be (H.Ae.map fun a => !step_zeroRow a)
    ({ H with A, b, Ae, be }, false)

/-- `priv_compact_to_equality`: in order, a row not yet moved with rows `(a, c)` exactly opposite to
its own becomes an equality; those rows go. -/
def HalfspaceRows.compactToEqualityFloat (H : HalfspaceRows 𝕋) : HalfspaceRows 𝕋 :=
  let joined := (List.range H.A.size).toArray.map fun i => (H.A.getD i #[]).push (H.b.getD i zero)
  let (moved, Ae, be) := (List.range joined.size).foldl (fun (moved, Ae, be) i =>
    if moved.getD i false then (moved, Ae, be)
    else
      -- the rows opposite to row i
      let ji := joined.getD i #[]
      let opposite := joined.map fun jj => (List.range ji.size).all fun k =>
        step_opposite (jj.getD k zero) (ji.getD k zero)
      if opposite.any id then
        let moved := (List.range moved.size).toArray.map fun j =>
          moved.getD j false || opposite.getD j false || j == i
        (moved, Ae.push (H.A.getD i #[]), be.push (H.b.getD i zero))
      else (moved, Ae, be)) (Array.replicate joined.size false, H.Ae, H.be)
  let (A, b) := step_select H.A H.b (moved.map (!·))
  { H with A, b, Ae, be }


/-! ## The set of the rows -/

variable [SoundFloatArithmetic 𝕋]

/-- The value `aᵀx` of a row. -/
def HalfspaceRows.rowValue {n : ℕ} (a : Array 𝕋) (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, toReal (a.getD k zero) * x k

/-- The points of `ℝⁿ` that meet the rows: `A x ≤ b`, `Ae x = be`. -/
def HalfspaceRows.toSet (H : HalfspaceRows 𝕋) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i < H.A.size, rowValue (H.A.getD i #[]) x ≤ toReal (H.b.getD i zero)) ∧
    ∀ i < H.Ae.size, rowValue (H.Ae.getD i #[]) x = toReal (H.be.getD i zero)}


/-! ## What the three compactions keep -/

/-- The equalities as two inequalities describe the same set. -/
theorem HalfspaceRows.equalityToInequalityFloat_exact (H : HalfspaceRows 𝕋) (n : ℕ)
    (hb : H.b.size = H.A.size) (hbe : H.be.size = H.Ae.size) : -- --- CONCL ---
    { H with A := H.equalityToInequalityFloat.1, b := H.equalityToInequalityFloat.2,
             Ae := #[], be := #[] }.toSet n = H.toSet n := by -- --- PROOF ---
  have hsum : ∀ (a : Array 𝕋) (x : Fin n → ℝ),
      rowValue (a.map FloatOps.neg) x = -rowValue a x := by
    intro a x
    rw [rowValue, rowValue, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : toReal ((a.map FloatOps.neg).getD k zero) = -toReal (a.getD k zero) := by
      by_cases hk : (k : ℕ) < a.size
      · simp [Array.getD, hk, toReal_neg]
      · simp [Array.getD, hk, toReal_zero]
    rw [this, neg_mul]
  ext x
  -- the three blocks of the rows, as one list of conditions
  have key : (∀ i < H.equalityToInequalityFloat.1.size,
      rowValue (H.equalityToInequalityFloat.1.getD i #[]) x ≤
        toReal (H.equalityToInequalityFloat.2.getD i zero)) ↔
      (∀ i < H.A.size, rowValue (H.A.getD i #[]) x ≤ toReal (H.b.getD i zero)) ∧
        (∀ i < H.Ae.size, rowValue (H.Ae.getD i #[]) x ≤ toReal (H.be.getD i zero)) ∧
        ∀ i < H.Ae.size, -rowValue (H.Ae.getD i #[]) x ≤ -toReal (H.be.getD i zero) := by
    have hp : ∀ i < H.Ae.size, (H.Ae.map (·.map FloatOps.neg)).getD i #[] =
        (H.Ae.getD i #[]).map FloatOps.neg := fun i hi => by simp [Array.getD, hi]
    have hq : ∀ i < H.Ae.size, toReal ((H.be.map FloatOps.neg).getD i zero) =
        -toReal (H.be.getD i zero) := fun i hi => by
      simp [Array.getD, hbe ▸ hi, toReal_neg]
    -- an entry of two arrays one after the other
    have happ : ∀ {α : Type} (u v : Array α) (i : ℕ) (d : α),
        (u ++ v).getD i d = if i < u.size then u.getD i d else v.getD (i - u.size) d := by
      intro α u v i d
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
      split_ifs <;> rfl
    simp only [equalityToInequalityFloat, Array.size_append, Array.size_map]
    constructor
    -- each block read at its offset
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · have := h i (by omega)
        rwa [happ, happ, happ (H.b ++ H.be), happ H.b, if_pos (by simp; omega), if_pos hi,
          if_pos (by simp; omega), if_pos (by omega)] at this
      · have := h (H.A.size + i) (by omega)
        rw [happ, happ, happ (H.b ++ H.be), happ H.b, if_pos (by simp; omega), if_neg (by omega),
          if_pos (by simp; omega), if_neg (by omega)] at this
        simpa [hb] using this
      · have := h (H.A.size + H.Ae.size + i) (by omega)
        rw [happ, happ (H.b ++ H.be), if_neg (by simp), if_neg (by simp; omega)] at this
        simp only [Array.size_append, hb, hbe, Nat.add_sub_cancel_left] at this
        rwa [hp i hi, hsum, hq i hi] at this
    -- and back: the index tells the block
    · rintro ⟨h1, h2, h3⟩ i hi
      rcases lt_or_ge i (H.A.size + H.Ae.size) with h | h
      · rw [happ, if_pos (by simpa using h), happ (H.b ++ H.be),
          if_pos (by simpa [hb, hbe] using h), happ, happ H.b]
        rcases lt_or_ge i H.A.size with h' | h'
        · rw [if_pos h', if_pos (by omega)]
          exact h1 i h'
        · rw [if_neg (by omega), if_neg (by omega), hb]
          exact h2 _ (by omega)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        have hk : k < H.Ae.size := by omega
        rw [happ, if_neg (by simp), happ (H.b ++ H.be), if_neg (by simp [hb, hbe])]
        simp only [Array.size_append, hb, hbe, Nat.add_sub_cancel_left]
        rw [hp k hk, hsum, hq k hk]
        exact h3 k hk
  simp only [toSet, Set.mem_setOf_eq, Array.size_empty, Nat.not_lt_zero, IsEmpty.forall_iff,
    implies_true, and_true, key]
  -- two opposite inequalities are the equality
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun i hi => le_antisymm (h2 i hi) (neg_le_neg_iff.mp (h3 i hi))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi => le_of_eq (h2 i hi), fun i hi => le_of_eq (by rw [h2 i hi])⟩

/-- Dropping the zero rows loses no point, and `empty` is only answered for the empty set. -/
theorem HalfspaceRows.compactZerosFloat_outer (H : HalfspaceRows 𝕋) (tol : 𝕋)
    (n : ℕ) : -- --- CONCL ---
    ((H.compactZerosFloat tol).2 = true → H.toSet n = ∅) ∧
      H.toSet n ⊆ (H.compactZerosFloat tol).1.toSet n := by -- --- PROOF ---
  unfold compactZerosFloat
  dsimp only
  split_ifs with hbad
  · -- a row that is exactly zero and has no solution
    refine ⟨fun _ => Set.eq_empty_of_forall_notMem fun x hx => ?_, fun x _ =>
      ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
    rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hbad
    rcases hbad with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
    · simp only [Bool.and_eq_true] at h
      have h1 := hx.1 i (List.mem_range.mp hi)
      rw [HalfspaceRows.rowValue, aux_rowValue_zero _ h.1.1] at h1
      have h2 := toReal_lt_of_ltStrict h.1.2
      rw [toReal_zero] at h2
      linarith
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      have h1 := hx.2 i (List.mem_range.mp hi)
      rw [HalfspaceRows.rowValue, aux_rowValue_zero _ h.1.1] at h1
      rcases h.1.2 with h2 | h2 <;>
      · have := toReal_lt_of_ltStrict h2
        rw [toReal_zero] at this
        linarith
  · -- the rows kept are rows of the original
    refine ⟨fun h => absurd h (by simp), fun x hx => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · obtain ⟨j, hj, -, e1, e2⟩ := aux_select _ _ _ i hi
      rw [e1, e2]
      exact hx.1 j hj
    · obtain ⟨j, hj, -, e1, e2⟩ := aux_select _ _ _ i hi
      rw [e1, e2]
      exact hx.2 j hj

/-- A pair of exactly opposite rows made one equality describes the same set. -/
theorem HalfspaceRows.compactToEqualityFloat_exact (H : HalfspaceRows 𝕋) (n : ℕ)
    (hA : ∀ a ∈ H.A, a.size = n) (hbe : H.be.size = H.Ae.size) : -- --- CONCL ---
    H.compactToEqualityFloat.toSet n = H.toSet n := by -- --- PROOF ---
  ext x
  unfold compactToEqualityFloat
  dsimp only
  set joined := (List.range H.A.size).toArray.map fun i =>
    (H.A.getD i #[]).push (H.b.getD i zero) with hjoined
  have hsize : joined.size = H.A.size := by simp [hjoined]
  -- one pass of the loop; its state still describes the set
  set step := fun (st : Array Bool × Array (Array 𝕋) × Array 𝕋) (i : ℕ) =>
    if st.1.getD i false then (st.1, st.2.1, st.2.2)
    else
      let ji := joined.getD i #[]
      let opposite := joined.map fun jj => (List.range ji.size).all fun k =>
        step_opposite (jj.getD k zero) (ji.getD k zero)
      if opposite.any id then
        ((List.range st.1.size).toArray.map fun j =>
          st.1.getD j false || opposite.getD j false || j == i,
          st.2.1.push (H.A.getD i #[]), st.2.2.push (H.b.getD i zero))
      else (st.1, st.2.1, st.2.2) with hstep
  set Inv := fun (st : Array Bool × Array (Array 𝕋) × Array 𝕋) =>
    st.1.size = H.A.size ∧ st.2.2.size = st.2.1.size ∧
    (x ∈ H.toSet n ↔
      (∀ i < H.A.size, st.1.getD i false = false →
        rowValue (H.A.getD i #[]) x ≤ toReal (H.b.getD i zero)) ∧
      ∀ e < st.2.1.size, rowValue (st.2.1.getD e #[]) x = toReal (st.2.2.getD e zero)) with hInv
  -- before the loop every row is unmoved
  have hstart : Inv (Array.replicate joined.size false, H.Ae, H.be) := by
    refine ⟨by simp [hsize], hbe, ?_⟩
    refine ⟨fun h => ⟨fun i hi _ => h.1 i hi, h.2⟩, fun h => ⟨fun i hi => h.1 i hi ?_, h.2⟩⟩
    simp [Array.getD, hsize, hi]
  -- each pass keeps the invariant
  have hinv : ∀ (l : List ℕ) st, (∀ i ∈ l, i < H.A.size) → Inv st → Inv (l.foldl step st) := by
    intro l
    induction l with
    | nil => exact fun st _ h => h
    | cons i l ih =>
      intro st hl h
      refine ih _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)) ?_
      have hi : i < H.A.size := hl i List.mem_cons_self
      simp only [hstep]
      split_ifs with h1 h2
      · exact h
      swap
      · exact h
      -- row `i` becomes an equality, its opposites go
      set ji := joined.getD i #[] with hji
      set opposite := joined.map fun jj => (List.range ji.size).all fun k =>
        step_opposite (jj.getD k zero) (ji.getD k zero) with hopp
      obtain ⟨hm, hs, hiff⟩ := h
      have hAi : H.A.getInternal i hi = H.A.getD i #[] := by
        simp [Array.getD, Array.getInternal, hi]
      rw [hAi]
      -- row `j` of `joined` is the row with its offset
      have hrow : ∀ j < H.A.size, joined.getD j #[] =
          (H.A.getD j #[]).push (H.b.getD j zero) := fun j hj => by
        simp [hjoined, Array.getD, hj]
      have hlen : ∀ j < H.A.size, (H.A.getD j #[]).size = n := fun j hj =>
        hA _ (by simp [Array.getD, hj])
      -- an opposite row has the opposite value and offset
      have hop : ∀ j < H.A.size, opposite.getD j false = true →
          rowValue (H.A.getD j #[]) x = -rowValue (H.A.getD i #[]) x ∧
            toReal (H.b.getD j zero) = -toReal (H.b.getD i zero) := by
        intro j hj h
        have hall : ∀ k < n + 1, toReal ((joined.getD j #[]).getD k zero) =
            -toReal (ji.getD k zero) := by
          intro k hk
          have e : opposite.getD j false = (List.range ji.size).all fun k =>
              step_opposite ((joined.getD j #[]).getD k zero) (ji.getD k zero) := by
            simp [hopp, Array.getD, hsize, hj]
          rw [e, List.all_eq_true] at h
          have hk' : k < ji.size := by rw [hji, hrow i hi, Array.size_push, hlen i hi]; exact hk
          have := h k (List.mem_range.mpr hk')
          rw [step_opposite, Bool.and_eq_true] at this
          have h1 := toReal_le_of_le this.1
          have h2 := toReal_le_of_le this.2
          rw [toReal_neg] at h1 h2
          exact le_antisymm h1 h2
        -- both rows read as row and offset
        rw [hji, hrow i hi] at hall
        rw [hrow j hj] at hall
        -- the offset sits after the `n` coefficients
        have hpush : ∀ j < H.A.size, (∀ k < n,
            ((H.A.getD j #[]).push (H.b.getD j zero)).getD k zero = (H.A.getD j #[]).getD k zero) ∧
            ((H.A.getD j #[]).push (H.b.getD j zero)).getD n zero = H.b.getD j zero := by
          intro j hj
          -- a coefficient is read before the pushed entry, the offset at it
          refine ⟨fun k hk => ?_, ?_⟩
          · have : k < (H.A.getD j #[]).size := hlen j hj ▸ hk
            simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push] at this ⊢
            rw [if_neg (Nat.ne_of_lt this)]
          · rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, if_pos (hlen j hj).symm]
            rfl
        constructor
        · rw [rowValue, rowValue, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have := hall k (Nat.lt_succ_of_lt k.isLt)
          rw [(hpush j hj).1 k k.isLt, (hpush i hi).1 k k.isLt] at this
          rw [this, neg_mul]
        · have := hall n n.lt_succ_self
          rwa [(hpush j hj).2, (hpush i hi).2] at this
      obtain ⟨j₀, hj₀, hj₀t⟩ : ∃ j < H.A.size, opposite.getD j false = true := by
        obtain ⟨j, hj, h⟩ := Array.any_eq_true.mp h2
        refine ⟨j, by simpa [hopp, hsize] using hj, ?_⟩
        simpa [Array.getD, hj] using h
      -- the entries of the new marks and equalities
      have hnew : ∀ j < H.A.size, ((List.range st.1.size).toArray.map fun j =>
          st.1.getD j false || opposite.getD j false || j == i).getD j false =
          (st.1.getD j false || opposite.getD j false || j == i) := fun j hj => by
        simp [Array.getD, hm, hj]
      -- the equalities with row `i` appended
      have hpushA : ∀ e, (st.2.1.push (H.A.getD i #[])).getD e #[] =
          if e = st.2.1.size then H.A.getD i #[] else st.2.1.getD e #[] := fun e => by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
        split_ifs <;> rfl
      have hpushb : ∀ e, (st.2.2.push (H.b.getD i zero)).getD e zero =
          if e = st.2.1.size then H.b.getD i zero else st.2.2.getD e zero := fun e => by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, hs]
        split_ifs <;> rfl
      refine ⟨by simpa using hm, by simp [hs], ?_⟩
      constructor
      -- a point of the set meets the new state
      · intro hx
        obtain ⟨hineq, heq⟩ := hiff.mp hx
        refine ⟨fun j hj hnm => ?_, fun e he => ?_⟩
        · rw [hnew j hj] at hnm
          simp only [Bool.or_eq_false_iff] at hnm
          exact hineq j hj hnm.1.1
        rw [hpushA, hpushb]
        split_ifs with hee
        · have h1 := hx.1 i hi
          have h2 := hx.1 j₀ hj₀
          rw [(hop j₀ hj₀ hj₀t).1, (hop j₀ hj₀ hj₀t).2] at h2
          rw [hAi]
          exact le_antisymm h1 (neg_le_neg_iff.mp h2)
        · exact heq e (by simp only [Array.size_push] at he; omega)
      -- and the new state gives back the rows of the old one
      · rintro ⟨hineq, heq⟩
        have hiq : rowValue (H.A.getD i #[]) x = toReal (H.b.getD i zero) := by
          have := heq st.2.1.size (by simp)
          rwa [hpushA, hpushb, if_pos rfl, if_pos rfl] at this
        refine hiff.mpr ⟨fun j hj hnm => ?_, fun e he => ?_⟩
        · by_cases hjm : (opposite.getD j false || j == i) = true
          · rcases Bool.or_eq_true _ _ ▸ hjm with h | h
            · rw [(hop j hj h).1, (hop j hj h).2, hiq]
            · rw [beq_iff_eq.mp h, hiq]
          · refine hineq j hj ?_
            rw [hnew j hj, hnm]
            simpa [Bool.not_eq_true] using hjm
        · have := heq e (by simp only [Array.size_push]; omega)
          rwa [hpushA, hpushb, if_neg (by omega), if_neg (by omega)] at this
  -- the rows left after the loop are those not marked
  have hfin := hinv (List.range joined.size) _ (fun i hi => hsize ▸ List.mem_range.mp hi) hstart
  set fin := (List.range joined.size).foldl step
    (Array.replicate joined.size false, H.Ae, H.be) with hfindef
  change _ ∈ ({ H with A := (step_select H.A H.b (fin.1.map (!·))).1,
                       b := (step_select H.A H.b (fin.1.map (!·))).2,
                       Ae := fin.2.1, be := fin.2.2 } : HalfspaceRows 𝕋).toSet n ↔ _
  obtain ⟨hm, -, hiff⟩ := hfin
  have hkeep : ∀ j < H.A.size, (fin.1.map (!·)).getD j true = !(fin.1.getD j false) :=
    fun j hj => by simp [Array.getD, hm, hj]
  -- the rows left are the unmoved rows
  rw [hiff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj hnm => ?_, h2⟩
    obtain ⟨i, hi, e1, e2⟩ := aux_mem_select H.A H.b (fin.1.map (!·)) j hj (by
      rw [hkeep j hj, hnm]; rfl)
    have := h1 i hi
    rwa [e1, e2] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, h2⟩
    obtain ⟨j, hj, hk, e1, e2⟩ := aux_select _ _ _ i hi
    rw [e1, e2]
    rw [hkeep j hj] at hk
    exact h1 j hj (by simpa using hk)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
