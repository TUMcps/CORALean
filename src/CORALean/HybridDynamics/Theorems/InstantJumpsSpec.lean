module

public import CORALean.HybridDynamics.Operations.InstantJumps
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The livelock check is right: a flagged chain of instant jumps never ends, any other one does

Of an automaton with `L` locations the check returns after at most `L` jumps. The returned
locations are the run of the instant transitions from the start. Without the flag no location
repeats and the last one has no instant transition, so the analysis goes on in it. With the flag
instant jumps follow each other forever: time cannot pass.

## Inputs
* `target` – the instant transitions
* `L` – number of locations
* `ℓ₀` – start location

## Hypotheses
* `htarget` – the targets are locations
* `hstart` – the start is a location

## Conclusion
* the `k`-th returned location is `k` instant jumps from `ℓ₀`; without the flag the locations are
  distinct, at most `L`, and the last has no instant transition; with the flag `k` instant jumps
  from `ℓ₀` exist for every `k`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `L + 1` distinct numbers are not all below `L`. -/
private theorem aux_length_le {l : List ℕ} {L : ℕ} (hn : l.Nodup) (h : ∀ x ∈ l, x < L) :
    l.length ≤ L := by
  have hs : l ⊆ List.range L := fun x hx => List.mem_range.mpr (h x hx)
  simpa using (hn.subperm hs).length_le

/-- A location that comes back makes the jumps go on forever. -/
private theorem aux_forever (f : Option ℕ → Option ℕ) (hf : f none = none) (x : Option ℕ)
    {i p ℓ : ℕ} (hp : 0 < p) (hi : f^[i] x = some ℓ) (hip : f^[i + p] x = some ℓ)
    (m : ℕ) : -- --- CONCL ---
    (f^[m] x).isSome = true := by -- --- PROOF ---
  -- every `t`-th period ends at `ℓ`
  have hcycle : ∀ t : ℕ, f^[i + t * p] x = some ℓ := by
    intro t
    induction t with
    | zero => simpa using hi
    | succ t ih =>
      have h : i + (t + 1) * p = p + (i + t * p) := by ring
      rw [h, Function.iterate_add_apply, ih, ← hi, ← Function.iterate_add_apply, add_comm, hip, hi]
  -- a run that has ended stays ended, so it has not ended at `m`
  have hnone : ∀ k, f^[k] none = none := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, hf, ih]
  cases hm : f^[m] x with
  | some _ => rfl
  | none =>
    have hle : m ≤ i + m * p := le_add_of_le_right (Nat.le_mul_of_pos_right m hp)
    have h := hcycle m
    rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hm, hnone] at h
    cases h

/-- The claim for the jumps after those of `chain`. -/
private theorem aux_spec (target : ℕ → Option ℕ) (L ℓ₀ : ℕ)
    (htarget : ∀ i j, target i = some j → j < L) : -- --- CONCL ---
    ∀ (fuel : ℕ) (chain : List ℕ) (ℓ : ℕ), chain.length + fuel = L + 1 → chain.Nodup →
      (∀ x ∈ chain, x < L) → ℓ < L →
      (∀ k, k < (chain ++ [ℓ]).length →
        (fun o : Option ℕ => o.bind target)^[k] (some ℓ₀) = (chain ++ [ℓ])[k]?) →
      (∀ k, k < (HybridAutomaton.instantJumps target fuel chain ℓ).1.length →
          (fun o : Option ℕ => o.bind target)^[k] (some ℓ₀)
            = (HybridAutomaton.instantJumps target fuel chain ℓ).1[k]?) ∧
        ((HybridAutomaton.instantJumps target fuel chain ℓ).2 = false →
          (HybridAutomaton.instantJumps target fuel chain ℓ).1.Nodup ∧
          (HybridAutomaton.instantJumps target fuel chain ℓ).1.length ≤ L ∧
          ∃ e, (HybridAutomaton.instantJumps target fuel chain ℓ).1.getLast? = some e ∧
            target e = none) ∧
        ((HybridAutomaton.instantJumps target fuel chain ℓ).2 = true →
          ∀ m, ((fun o : Option ℕ => o.bind target)^[m] (some ℓ₀)).isSome = true)
      := by -- --- PROOF ---
  -- by induction on the fuel, which does not run out
  intro fuel
  induction fuel with
  | zero =>
    intro chain ℓ hlen hnd hlt _ _
    have := aux_length_le hnd hlt
    omega
  | succ fuel ih =>
    -- the location entered is new among those left, or it closes a cycle
    intro chain ℓ hlen hnd hlt hℓ hrun
    have happ : ℓ ∉ chain → (chain ++ [ℓ]).Nodup ∧ ∀ x ∈ chain ++ [ℓ], x < L := fun hmem => by
      refine ⟨List.Nodup.append hnd (List.nodup_singleton ℓ) (by simpa using hmem), fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact hlt x hx
      · rw [List.mem_singleton.mp hx]; exact hℓ
    -- without an instant transition the jumps end here
    cases htℓ : target ℓ with
    | none =>
      simp only [HybridAutomaton.instantJumps, htℓ]
      refine ⟨hrun, fun _ => ?_, fun h => by simp at h⟩
      -- a location without instant transition has not been left before
      have hnot : ℓ ∉ chain := by
        intro hin
        obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hin
        have h1 := hrun (i + 1) (by rw [List.length_append]; simp; omega)
        have h0 := hrun i (by rw [List.length_append]; simp; omega)
        rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hie] at h0
        rw [Function.iterate_succ_apply', h0] at h1
        simp only [Option.bind_some, htℓ] at h1
        rw [eq_comm, List.getElem?_eq_none_iff, List.length_append] at h1
        simp at h1
        omega
      -- so the chain with it is still without repetition
      exact ⟨(happ hnot).1, aux_length_le (happ hnot).1 (happ hnot).2, ℓ,
        List.getLast?_concat .., htℓ⟩
    -- with one: either a livelock, or one more jump
    | some next =>
      simp only [HybridAutomaton.instantJumps, htℓ]
      by_cases hin : ℓ ∈ chain
      · rw [if_pos hin]
        refine ⟨hrun, fun h => by simp at h, fun _ m => ?_⟩
        obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hin
        have h0 := hrun i (by rw [List.length_append]; simp; omega)
        rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hie] at h0
        have h1 := hrun chain.length (by simp)
        rw [List.getElem?_concat_length] at h1
        have h2 : i + (chain.length - i) = chain.length := by omega
        exact aux_forever (fun o => o.bind target) rfl (some ℓ₀) (p := chain.length - i)
          (by omega) h0 (by rw [h2]; exact h1) m
      -- a new location: the run of the jumps grows by one
      · rw [if_neg hin]
        refine ih (chain ++ [ℓ]) next (by simp; omega) (happ hin).1 (happ hin).2
          (htarget ℓ next htℓ) fun k hk => ?_
        rcases Nat.lt_or_ge k (chain ++ [ℓ]).length with hk' | hk'
        · rw [List.getElem?_append_left hk']
          exact hrun k hk'
        · have hke : k = (chain ++ [ℓ]).length := by
            rw [List.length_append] at hk
            simp only [List.length_singleton] at hk
            omega
          have h1 := hrun chain.length (by simp)
          rw [List.getElem?_concat_length] at h1
          rw [hke, List.getElem?_concat_length, List.length_append, List.length_singleton,
            Function.iterate_succ_apply', h1]
          exact htℓ


-- =======================================  MAIN THEOREM  ======================================= --

theorem HybridAutomaton.instantJumps_spec (target : ℕ → Option ℕ) (L ℓ₀ : ℕ)
    (htarget : ∀ i j, target i = some j → j < L) (hstart : ℓ₀ < L) : -- --- CONCL ---
    let r := HybridAutomaton.instantJumps target (L + 1) [] ℓ₀
    (∀ k, k < r.1.length → (fun o : Option ℕ => o.bind target)^[k] (some ℓ₀) = r.1[k]?) ∧
      (r.2 = false →
        r.1.Nodup ∧ r.1.length ≤ L ∧ ∃ e, r.1.getLast? = some e ∧ target e = none) ∧
      (r.2 = true → ∀ m, ((fun o : Option ℕ => o.bind target)^[m] (some ℓ₀)).isSome = true)
      := by -- --- PROOF ---
  refine aux_spec target L ℓ₀ htarget (L + 1) [] ℓ₀ (by simp) List.nodup_nil (by simp) hstart
    fun k hk => ?_
  simp at hk
  subst hk
  rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
