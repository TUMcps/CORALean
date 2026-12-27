module

public import CORALean.Global.LinProg.Certify.Operations.SolveIndexedCertify
public import CORALean.Global.LinProg.Certify.Theorems.CertifySound
public import CORALean.Global.LinProg.Certify.Theorems.OfHalfspacesFeasible

@[expose] public section

/-!
# The checked bounds enclose the value of a program over named variables

Whatever the solver answers, what `IndexedProgram.certify` keeps of it is true of the real program:
`LinProg.certify_sound` at the rows of the program, whose points are those of `Feasible` in the
solver's order.

## Inputs
* `P` – program over the variables `ι`
* `q` – what `certify` returns

## Hypotheses
* `h` – `certify` returns `q`

## Conclusion
* `q.lower` is below the value at every feasible point, some feasible point has a value of at most
  `q.upper`, and with `q.empty` there is no feasible point
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

namespace IndexedProgram

variable {𝕋 ι : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] [Fintype ι]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] [Fintype ι] in
/-- An array in the solver's order read at one of its places. -/
private theorem aux_getD {α : Type} (P : IndexedProgram 𝕋 ι) (f : ι → α) (d : α) (j : Fin P.n) :
    (P.inOrder f).getD j d = f (P.order j) := by
  simp [inOrder, Array.getD]

omit [ToRat 𝕋] in
/-- A row in the solver's order against a point of it. -/
private theorem aux_row (P : IndexedProgram 𝕋 ι) (a : ι → 𝕋) (x : Fin P.n → ℝ) :
    ∑ j : Fin P.n, toReal ((P.inOrder a).getD j zero) * x j =
      ∑ i, toReal (a i) * x (P.order.symm i) := by
  rw [← Equiv.sum_comp P.order]
  exact Finset.sum_congr rfl fun j _ => by rw [aux_getD, Equiv.symm_apply_apply]

omit [ToRat 𝕋] in
/-- The points of the stored program are those of `Feasible` in the solver's order. -/
private theorem aux_feasible (P : IndexedProgram 𝕋 ι) (hn : 0 < P.n)
    (x : Fin P.n → ℝ) : -- --- CONCL ---
    x ∈ (LinProg.ofHalfspaces P.rows (P.inOrder P.lower) (P.inOrder P.upper)).Feasible ↔
      (fun i => x (P.order.symm i)) ∈ P.Feasible := by -- --- PROOF ---
  -- a statement on the places of a list of rows is one on its rows
  have hrows : ∀ (rows : List ((ι → 𝕋) × 𝕋)) (rel : ℝ → ℝ → Prop),
      (∀ i : Fin (rows.map (·.2)).toArray.size,
        rel (∑ j : Fin P.n, toReal ((((rows.map fun r => P.inOrder r.1).toArray).getD i
          #[]).getD j zero) * x j) (toReal ((rows.map (·.2)).toArray.getD i zero))) ↔
      ∀ r ∈ rows, rel (∑ i, toReal (r.1 i) * x (P.order.symm i)) (toReal r.2) := by
    intro rows rel
    rw [List.forall_mem_iff_forall_getElem, Fin.forall_iff]
    have hsize : (rows.map (·.2)).toArray.size = rows.length := by simp
    constructor
    · intro h i hi
      have := h i (by rw [hsize]; exact hi)
      have hA : (rows.map fun r => P.inOrder r.1).toArray.getD i #[] =
          P.inOrder rows[i].1 := by simp [Array.getD, hi]
      have hb : (rows.map (·.2)).toArray.getD i zero = rows[i].2 := by simp [Array.getD, hi]
      rwa [hA, hb, aux_row] at this
    -- back from the rows to their places
    · intro h i hi
      rw [hsize] at hi
      have hA : (rows.map fun r => P.inOrder r.1).toArray.getD i #[] =
          P.inOrder rows[i].1 := by simp [Array.getD, hi]
      have hb : (rows.map (·.2)).toArray.getD i zero = rows[i].2 := by simp [Array.getD, hi]
      rw [hA, hb, aux_row]
      exact h i hi
  refine (LinProg.ofHalfspaces_feasible P.rows _ _ hn x).trans ?_
  refine and_congr (hrows P.ineq (· ≤ ·)) (and_congr (hrows P.eq (· = ·)) ?_)
  -- the bounds
  have hbound : ∀ j : Fin P.n, (P.inOrder P.lower).getD j none = P.lower (P.order j) ∧
      (P.inOrder P.upper).getD j none = P.upper (P.order j) :=
    fun j => ⟨aux_getD P _ _ j, aux_getD P _ _ j⟩
  constructor
  · intro h i
    have := h (P.order.symm i)
    rwa [(hbound _).1, (hbound _).2, Equiv.apply_symm_apply] at this
  · intro h j
    have := h (P.order j)
    simp only [Equiv.symm_apply_apply] at this
    rwa [(hbound j).1, (hbound j).2]

omit [Fintype ι] in
/-- The one cost comes back with its certificate. -/
private theorem aux_certify_one (lp : LinProg 𝕋) (c : Array 𝕋)
    {qs : List (Array 𝕋 × LinProgCertificate 𝕋)} (h : lp.certify [c] = .ok qs) : -- --- CONCL ---
    ∃ q, qs = [(c, q)] := by -- --- PROOF ---
  unfold LinProg.certify LinProg.certifyExact at h
  simp only [List.map_cons, List.map_nil] at h
  cases hr : linprogFloat lp [c] with
  | error e => simp [hr, bind, Except.bind] at h
  | ok rs =>
    simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨_, h.symm⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem certify_encloses (P : IndexedProgram 𝕋 ι) {q : LinProgCertificate 𝕋}
    (h : P.certify = .ok q) : -- --- CONCL ---
    (∀ v, q.lower = some v → ∀ y ∈ P.Feasible, toReal v ≤ P.value y) ∧
      (∀ u, q.upper = some u → ∃ y ∈ P.Feasible, P.value y ≤ toReal u) ∧
      (q.empty = true → P.Feasible = ∅) := by -- --- PROOF ---
  -- the solver refuses a program without a variable
  have hn : 0 < P.n := by
    by_contra h0
    have h0 : P.n = 0 := by omega
    unfold certify LinProg.certify LinProg.certifyExact linprogFloat at h
    simp [LinProg.ofHalfspaces, LinProg.withBoundRows, rows, h0, bind, Except.bind, throw,
      throwThe, MonadExceptOf.throw] at h
  unfold certify at h
  -- what is kept is the certificate of the one cost
  cases hq : LinProg.certify
      (LinProg.ofHalfspaces P.rows (P.inOrder P.lower) (P.inOrder P.upper))
      [P.inOrder P.cost] with
  | error e => simp [hq, bind, Except.bind] at h
  | ok qs =>
    obtain ⟨c, rfl⟩ := aux_certify_one _ _ hq
    simp only [hq, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨h1, -, h3, h4⟩ := LinProg.certify_sound _ _ hq _ (List.mem_singleton_self _)
    -- a point of the program in the solver's order, and its cost
    have hmem : ∀ y ∈ P.Feasible, (fun j => y (P.order j)) ∈ (LinProg.ofHalfspaces P.rows
        (P.inOrder P.lower) (P.inOrder P.upper)).Feasible := fun y hy => by
      refine (aux_feasible P hn _).mpr ?_
      simpa using hy
    have hval : ∀ x : Fin P.n → ℝ, LinProg.costOf (P.inOrder P.cost) x =
        P.value fun i => x (P.order.symm i) := fun x => aux_row P P.cost x
    refine ⟨fun v hv y hy => ?_, fun u hu => ?_, fun he => ?_⟩
    · refine (h1 v hv _ (hmem y hy)).trans_eq ((hval _).trans ?_)
      simp
    · obtain ⟨x, hx, hle⟩ := h3 u hu
      exact ⟨_, (aux_feasible P hn x).mp hx, (hval x).symm.trans_le hle⟩
    · refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      have := hmem y hy
      rw [h4 he] at this
      exact this

end IndexedProgram

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
