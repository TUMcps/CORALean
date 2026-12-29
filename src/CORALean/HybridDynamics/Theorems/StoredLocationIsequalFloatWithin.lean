module

public import CORALean.HybridDynamics.Operations.StoredLocationIsequalFloat
public import CORALean.HybridDynamics.Theorems.StoredTransitionIsequalFloatWithin

@[expose] public section

/-!
# Locations found equal agree up to the tolerance

What `IsWithin` states, at any tolerance and whatever the solver returned. A tolerance that is not
positive counts as zero.

## Inputs
* `tol` – the tolerance
* `a` – the first location
* `b` – the second location

## Hypotheses
* `ha` – every region of `a` has an offset per row
* `hb` – every region of `b` has an offset per row
* `h` – the answer is `true`

## Conclusion
* the same invariant, flow and, in some order, transitions up to the tolerance
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The transitions matched one by one agree in the order of the matching. -/
private theorem StoredLocation.aux_matched {tol : 𝕋} (ts us : List (StoredTransition 𝕋))
    (hts : ∀ t ∈ ts, t.guard.IsWellFormed) (hus : ∀ t ∈ us, t.guard.IsWellFormed)
    (h : StoredLocation.step_matched tol ts us = true) : -- --- CONCL ---
    ∃ l, l.Perm us ∧
      List.Forall₂ (StoredTransition.IsWithin (max (toReal tol) 0)) ts l := by -- --- PROOF ---
  induction ts generalizing us with
  | nil =>
    rw [step_matched, List.isEmpty_iff] at h
    exact ⟨[], by rw [h], List.Forall₂.nil⟩
  | cons t ts ih =>
    rw [step_matched] at h
    split at h
    · rename_i j hj
      -- the first one left that is equal
      obtain ⟨hlt, hsame, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
      obtain ⟨l, hl, hf⟩ := ih (us.eraseIdx j) (fun s hs => hts s (List.mem_cons_of_mem _ hs))
        (fun s hs => hus s (List.mem_of_mem_eraseIdx hs)) h
      refine ⟨us[j] :: l, (hl.cons _).trans (List.getElem_cons_eraseIdx_perm hlt), ?_⟩
      exact List.Forall₂.cons (StoredTransition.isequalFloat_within
        (hts t List.mem_cons_self) (hus _ (List.getElem_mem hlt)) hsame) hf
    · exact absurd h (by simp)


-- =======================================  MAIN THEOREM  ======================================= --

theorem StoredLocation.isequalFloat_within {tol : 𝕋} {a b : StoredLocation 𝕋}
    (ha : a.IsWellFormed) (hb : b.IsWellFormed) (h : a.isequalFloat tol b = true) :
    a.IsWithin (max (toReal tol) 0) b := by
  simp only [isequalFloat, Bool.and_eq_true] at h
  exact ⟨LinProg.equalCertified_within ha.1.1 ha.1.2 hb.1.1 hb.1.2 h.1.1,
    StoredFields.isequalFloat_within h.1.2, StoredLocation.aux_matched _ _ ha.2 hb.2 h.2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
