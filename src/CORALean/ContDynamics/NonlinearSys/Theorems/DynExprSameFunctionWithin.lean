module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprAtomsParts
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprSameFunctionOfTerms

@[expose] public section

/-!
# Expressions found to be the same function agree up to the tolerance

Every way in which `DynExpr.sameFunction` answers `true` is one of `DynExpr.IsWithin`. A tolerance
that is negative counts as zero.

## Inputs
* `t` – the tolerance
* `f` – the first expression
* `g` – the second expression

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* the two agree up to the tolerance
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- Two numbers as expressions. -/
private theorem DynExpr.aux_numbers {t a b : ℝ} {f g : DynExpr 𝕋}
    (hf : ∀ (x : Vec ℝ n) (u : Vec ℝ m), f.eval x u = a)
    (hg : ∀ (x : Vec ℝ n) (u : Vec ℝ m), g.eval x u = b) (ht : 0 ≤ t)
    (h : |a - b| ≤ t ∨ |a - b| ≤ t * min |a| |b|) : -- --- CONCL ---
    f.IsWithin n m t g := by -- --- PROOF ---
  refine IsWithin.polynomial (k := 0) Fin.elim0 Fin.elim0 (MvPolynomial.C a) (MvPolynomial.C b)
    (fun i => i.elim0) (fun i => i.elim0) (fun x u => by simp [hf x u])
    (fun x u => by simp [hg x u]) fun e => ?_
  rw [MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs
  · exact h
  · exact Or.inl (by simpa using ht)

omit [ToRat 𝕋] in
/-- Every expression agrees with itself. -/
private theorem DynExpr.aux_refl {t : ℝ} (ht : 0 ≤ t) (f : DynExpr 𝕋) : -- --- CONCL ---
    f.IsWithin n m t f := by -- --- PROOF ---
  -- a leaf is one polynomial on both sides
  have hleaf : ∀ {f : DynExpr 𝕋} (p : MvPolynomial (Fin (n + m + 0)) ℝ),
      (∀ (x : Vec ℝ n) (u : Vec ℝ m), f.eval x u = MvPolynomial.eval
        (Fin.append (Fin.append x u) fun i : Fin 0 => i.elim0) p) → f.IsWithin n m t f :=
    fun p hp => IsWithin.polynomial (k := 0) (fun i => i.elim0) (fun i => i.elim0) p p
      (fun i => i.elim0) (fun i => i.elim0)
      (fun x u => (hp x u).trans (congrArg (fun v => MvPolynomial.eval (Fin.append _ v) p)
        (funext fun i => i.elim0)))
      (fun x u => (hp x u).trans (congrArg (fun v => MvPolynomial.eval (Fin.append _ v) p)
        (funext fun i => i.elim0))) fun e => Or.inl (by simpa using ht)
  induction f with
  | zero => exact hleaf (MvPolynomial.C 0) fun x u => by simp [eval]
  | one => exact hleaf (MvPolynomial.C 1) fun x u => by simp [eval]
  | const c => exact hleaf (MvPolynomial.C (toReal c)) fun x u => by simp [eval]
  -- a variable, zero beyond the last one
  | x i =>
    by_cases hi : i < n
    · refine hleaf (MvPolynomial.X (Fin.castAdd 0 (Fin.castAdd m ⟨i, hi⟩))) fun x u => ?_
      rw [eval, dif_pos hi, MvPolynomial.eval_X, Fin.append_left, Fin.append_left]
    · exact hleaf (MvPolynomial.C 0) fun x u => by simp [eval, hi]
  | u j =>
    by_cases hj : j < m
    · refine hleaf (MvPolynomial.X (Fin.castAdd 0 (Fin.natAdd n ⟨j, hj⟩))) fun x u => ?_
      rw [eval, dif_pos hj, MvPolynomial.eval_X, Fin.append_left, Fin.append_right]
    · exact hleaf (MvPolynomial.C 0) fun x u => by simp [eval, hj]
  -- the operations
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    exact IsWithin.two _ (by simp) iha ihb
  | neg a iha | sin a iha | cos a iha | exp a iha | sqrt a iha | log a iha | tan a iha
  | atan a iha => exact IsWithin.one _ (by simp) iha
  | pow a k iha => exact IsWithin.pow k iha

/-- The number of a leaf is its value. -/
private theorem DynExpr.aux_number {f : DynExpr 𝕋} {a : ℚ} (h : step_number f = some a)
    (x : Vec ℝ n) (u : Vec ℝ m) :
    f.eval x u = a := by
  cases f <;> simp only [step_number, Option.some.injEq, reduceCtorEq] at h
  all_goals subst h; simp [DynExpr.eval, ToRat.toReal_toRat]

omit [ToRat 𝕋] in
/-- One operation on operands that agree. -/
private theorem DynExpr.aux_operands {t : ℝ} {r : DynExpr 𝕋 → DynExpr 𝕋 → Bool}
    (hr : ∀ a b, r a b = true → a.IsWithin n m t b) {f g : DynExpr 𝕋}
    (h : step_operands r f g = true) : -- --- CONCL ---
    f.IsWithin n m t g := by -- --- PROOF ---
  cases f with
  | add a b | sub a b | mul a b | div a b =>
    cases g <;> simp only [step_operands, Bool.and_eq_true, Bool.false_eq_true] at h
    exact IsWithin.two _ (by simp) (hr _ _ h.1) (hr _ _ h.2)
  | neg a | sin a | cos a | exp a | sqrt a | log a | tan a | atan a =>
    cases g <;> simp only [step_operands, Bool.false_eq_true] at h
    exact IsWithin.one _ (by simp) (hr _ _ h)
  | pow a k =>
    cases g <;> simp only [step_operands, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    exact h.1 ▸ IsWithin.pow k (hr _ _ h.2)
  | _ => simp [step_operands] at h

/-- Trees that agree node by node. -/
private theorem DynExpr.aux_sameTree {t : ℚ} {f g : DynExpr 𝕋}
    (h : f.step_sameTree t g = true) : -- --- CONCL ---
    f.IsWithin n m (max (t : ℝ) 0) g := by -- --- PROOF ---
  have ht : 0 ≤ max (t : ℝ) 0 := le_max_right _ _
  -- two leaves that are numbers
  have hnum : ∀ {f g : DynExpr 𝕋} {a b : ℚ}, step_number f = some a →
      step_number g = some b → DynExpr.step_near t a b = true →
        f.IsWithin n m (max (t : ℝ) 0) g := fun ha hb h =>
    aux_numbers (aux_number ha) (aux_number hb) ht (sameFunction_near h)
  -- node by node
  induction f generalizing g with
  | zero | one | const =>
    cases g <;> simp only [step_sameTree, step_number, Bool.false_eq_true] at h
    all_goals exact hnum rfl rfl h
  | x i | u i =>
    cases g <;> simp only [step_sameTree, step_number, beq_iff_eq, Bool.false_eq_true] at h
    subst h
    exact aux_refl ht _
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    cases g <;> simp only [step_sameTree, step_number, Bool.and_eq_true, Bool.false_eq_true] at h
    exact IsWithin.two _ (by simp) (iha h.1) (ihb h.2)
  | neg a iha | sin a iha | cos a iha | exp a iha | sqrt a iha | log a iha | tan a iha
  | atan a iha =>
    cases g <;> simp only [step_sameTree, step_number, Bool.false_eq_true] at h
    exact IsWithin.one _ (by simp) (iha h)
  | pow a k iha =>
    cases g <;> simp only [step_sameTree, step_number, Bool.and_eq_true, beq_iff_eq,
      Bool.false_eq_true] at h
    exact h.2 ▸ IsWithin.pow k (iha h.1)

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- The matched operations are those of the two expressions, and agree or are the same. -/
private theorem DynExpr.aux_pairs {r : DynExpr 𝕋 → DynExpr 𝕋 → Bool}
    (A B : List (DynExpr 𝕋)) : -- --- CONCL ---
    ∀ p ∈ step_pairs r A B, (p.1 ∈ A ∨ p.1 ∈ B) ∧ (p.2 ∈ A ∨ p.2 ∈ B) ∧
      (r p.1 p.2 = true ∨ p.1 = p.2) := by -- --- PROOF ---
  -- what holds of a place, its partner none or one of `B`
  let P := fun p : DynExpr 𝕋 × Option (DynExpr 𝕋) => (p.1 ∈ A ∨ p.1 ∈ B) ∧
    ∀ b ∈ p.2, b ∈ B ∧ (r p.1 b = true ∨ p.1 = b)
  have hplace : ∀ b ∈ B, ∀ l : List _, (∀ p ∈ l, P p) → ∀ p ∈ step_place r b l, P p := by
    intro b hb l
    induction l with
    | nil =>
      intro _ p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨Or.inr hb, fun c hc => by obtain rfl := Option.mem_some.mp hc; exact ⟨hb, Or.inr rfl⟩⟩
    | cons q l ih =>
      intro hl p hp
      rw [step_place] at hp
      split_ifs at hp with hq <;> rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨(hl q List.mem_cons_self).1, fun c hc => ?_⟩
        obtain rfl := Option.mem_some.mp hc
        exact ⟨hb, Or.inl (Bool.and_eq_true_iff.mp hq).2⟩
      · exact hl p (List.mem_cons_of_mem _ hp)
      · exact hl _ List.mem_cons_self
      · exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) p hp
  -- so of all places
  have hall : ∀ C ⊆ B, ∀ l : List _, (∀ p ∈ l, P p) →
      ∀ p ∈ C.foldl (fun l b => step_place r b l) l, P p := by
    intro C
    induction C with
    | nil => exact fun _ l hl => hl
    | cons c C ih =>
      intro hC l hl
      exact ih (fun a ha => hC (List.mem_cons_of_mem _ ha)) _
        (hplace c (hC List.mem_cons_self) l hl)
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h1, h2⟩ := hall B (List.Subset.refl _) (A.map fun a => (a, none)) (fun p hp => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact ⟨Or.inl ha, fun b hb => by simp at hb⟩) q hq
  -- without a partner the operation stands on both sides
  cases hq2 : q.2 with
  | none => simpa [hq2] using h1
  | some b =>
    obtain ⟨hb, hr⟩ := h2 b hq2
    simpa [hq2] using ⟨h1, Or.inr hb, hr⟩

/-- The comparison at every depth. -/
private theorem DynExpr.aux_compare {t : ℚ} (k : ℕ) {f g : DynExpr 𝕋}
    (h : step_compare n m t k f g = true) : -- --- CONCL ---
    f.IsWithin n m (max (t : ℝ) 0) g := by -- --- PROOF ---
  induction k generalizing f g with
  | zero => simp [step_compare] at h
  | succ k ih =>
    rw [step_compare, Bool.or_eq_true] at h
    rcases h with h | h
    · exact aux_sameTree h
    split_ifs at h with hatom
    · exact aux_operands (fun a b => ih) h
    -- multiplied out, else operand by operand
    dsimp only at h
    split at h
    -- the matched operations are parts
    · rename_i s l hs hl
      have hP := aux_pairs (r := step_compare n m t k) (f.atoms n m) (g.atoms n m)
      set P := step_pairs (step_compare n m t k) (f.atoms n m) (g.atoms n m)
      have hf := atoms_parts n m f
      have hg := atoms_parts n m g
      refine sameFunction_of_terms (k := P.length) (by simp) (by simp) (fun i hi => ?_)
        (fun i hi => ?_) s hs l hl h
      · obtain ⟨h1, h2, -⟩ := hP P[i] (List.getElem_mem hi)
        simp only [List.getElem_map]
        exact ⟨h1.imp (hf _) (hg _), h2.imp (hf _) (hg _)⟩
      · simp only [List.getElem_map]
        rcases (hP P[i] (List.getElem_mem hi)).2.2 with hr | hr
        · exact ih hr
        · exact hr ▸ aux_refl (le_max_right _ _) _
    · exact aux_operands (fun a b => ih) h


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.sameFunction_within {t : ℚ} {f g : DynExpr 𝕋}
    (h : f.sameFunction n m t g = true) : f.IsWithin n m (max (t : ℝ) 0) g :=
  aux_compare _ h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
