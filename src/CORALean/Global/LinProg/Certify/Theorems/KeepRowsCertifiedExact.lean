module

public import CORALean.Global.LinProg.Certify.Operations.KeepRowsCertified
public import CORALean.Global.LinProg.Certify.Theorems.CertifySound
public import CORALean.Global.LinProg.Certify.Theorems.OfHalfspacesFeasible

@[expose] public section

/-!
# The kept rows have the same points as all rows

A row left out has a certified bound over the kept rows that does not exceed its offset, so every
point of the kept rows satisfies it; the kept rows are rows of the polytope. The points are those of
the programs of both (`ofHalfspaces_feasible`: every row holds).

## Inputs
* `H` – the rows of the polytope
* `keep` – positions of the inequality rows to keep
* `K` – the polytope of the kept rows

## Hypotheses
* `h` – the kept rows are what `keepRowsCertified` answers

## Conclusion
* a point satisfies the kept rows iff it satisfies all rows
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The costs of the certificates are those asked for, in order. -/
private theorem aux_certify_costs (lp : LinProg 𝕋) (costs : List (Array 𝕋))
    {qs : List (Array 𝕋 × LinProgCertificate 𝕋)} (h : lp.certify costs = .ok qs) : -- --- CONCL ---
    qs.map (·.1) = costs := by -- --- PROOF ---
  unfold certify certifyExact at h
  cases hl : linprogFloat lp ((costs.map fun c =>
      (c, (fun j => ToRat.toRat (c.getD j zero)), (0 : ℚ))).map (·.1)) with
  | error e => rw [hl] at h; exact absurd h (by simp [bind, Except.bind])
  | ok r =>
    rw [hl] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]
    simp only [List.map_map]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp

omit [ToRat 𝕋] in
/-- An entry of the cost of a row left out. -/
private theorem aux_cost (H : HalfspaceRows 𝕋) (i : ℕ) (x : Fin H.n → ℝ) :
    costOf ((List.range H.n).toArray.map fun j => neg ((H.A.getD i #[]).getD j zero)) x
      = -∑ j : Fin H.n, toReal ((H.A.getD i #[]).getD j zero) * x j := by
  rw [costOf, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Array.getD_eq_getD_getElem?]
  simp [toReal_neg]


-- =======================================  MAIN THEOREM  ======================================= --

theorem keepRowsCertified_exact {H : HalfspaceRows 𝕋} {keep : List ℕ} {K : HalfspaceRows 𝕋}
    (h : K ∈ keepRowsCertified H keep) : -- --- CONCL ---
    ∃ hn : K.n = H.n, ∀ x : Fin H.n → ℝ,
      (fun j => x (Fin.cast hn j)) ∈ (ofHalfspaces K #[] #[]).Feasible ↔
        x ∈ (ofHalfspaces H #[] #[]).Feasible := by -- --- PROOF ---
  rw [Option.mem_def] at h
  unfold keepRowsCertified at h
  simp only at h
  split at h
  · simp at h
  rename_i qs hqs
  rw [Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨hn, hkeep, hall⟩, rfl⟩ := h
  refine ⟨rfl, fun x => ?_⟩
  -- the rows of the kept polytope at a position
  have hrow : ∀ k (hk : k < keep.length), (step_keptRows H keep).A.getD k #[] = H.A.getD keep[k] #[]
      ∧ (step_keptRows H keep).b.getD k zero = H.b.getD keep[k] zero := fun k hk => by
    constructor <;> simp [step_keptRows, Array.getD, hk]
  have hsize : (step_keptRows H keep).b.size = keep.length := by simp [step_keptRows]
  have hfeas := ofHalfspaces_feasible (step_keptRows H keep) #[] #[] hn x
  constructor
  · intro hx
    obtain ⟨h1, h2, -⟩ := hfeas.mp hx
    refine (ofHalfspaces_feasible H #[] #[] hn x).mpr ⟨fun i => ?_, h2, by simp⟩
    by_cases hi : i.val ∈ keep
    · -- a kept row
      obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hi
      have := h1 ⟨k, by rw [hsize]; exact hk⟩
      rw [(hrow k hk).1, (hrow k hk).2, hki] at this
      exact this
    · -- a row left out, by its certificate
      have hmem : i.val ∈ (List.range H.b.size).filter fun i => !keep.contains i := by
        simp [hi]
      obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hmem
      have hcosts := aux_certify_costs _ _ hqs
      have hlen : k < qs.length := by
        have := congrArg List.length hcosts
        simp only [List.length_map] at this
        omega
      have hq := certify_sound _ _ hqs qs[k] (List.getElem_mem hlen)
      have hc : qs[k].1 = (List.range H.n).toArray.map fun j =>
          neg ((H.A.getD i #[]).getD j zero) := by
        have := List.getElem_of_eq hcosts (i := k) (by simpa using hlen)
        simp only [List.getElem_map] at this
        rw [this, hki]
      -- the test passed at the row's certificate
      have hf := List.all_eq_true.mp hall ((((List.range H.b.size).filter
        fun i => !keep.contains i))[k], qs[k]) (by
          rw [← List.getElem_zip (h := by simp [List.length_zip]; exact ⟨by simpa using hk, hlen⟩)]
          exact List.getElem_mem _)
      rw [hki, step_follows, Bool.or_eq_true] at hf
      rcases hf with he | hv
      · exact absurd hx (by rw [hq.2.2.2 he]; exact Set.notMem_empty _)
      · obtain ⟨v, hv, hle⟩ := (Option.any_eq_true _ _).mp hv
        -- the certified bound of the cost, read as one of the row
        have hlow := hq.1 v hv _ hx
        rw [hc] at hlow
        have hcost := aux_cost H i x
        have hb := toReal_le_of_le hle
        rw [toReal_neg] at hb
        have hlow' : toReal v ≤ -∑ j : Fin H.n, toReal ((H.A.getD i #[]).getD j zero) * x j :=
          hlow.trans_eq hcost
        linarith
  · intro hx
    obtain ⟨h1, h2, -⟩ := (ofHalfspaces_feasible H #[] #[] hn x).mp hx
    refine hfeas.mpr ⟨fun k => ?_, h2, by simp⟩
    have hk : k.val < keep.length := by rw [← hsize]; exact k.isLt
    rw [(hrow k hk).1, (hrow k hk).2]
    exact h1 ⟨keep[k.val], by simpa using List.all_eq_true.mp hkeep _ (List.getElem_mem hk)⟩

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
