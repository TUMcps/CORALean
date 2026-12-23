module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.VerifySplitFloat
public import CORALean.ContSet.Interval.Float.Interval

@[expose] public section

/-!
# A verified verdict of the splits holds on the whole box

If every box the verdict accepts is safe, point by point, and so is the whole set when its own
verdict accepts, then every point of the box is safe when the splits verify: the two halves of a cut
cover the box, whatever the dimension and however the midpoint is rounded.

## Inputs
* `whole` – the verdict of the whole set
* `verdict` – the verdict of a box
* `cut` – the dimension a box is cut at, and its next state
* `depth` – number of levels of the splits
* `lo` – lower ends of the box
* `hi` – upper ends of the box
* `c` – the state of `cut`
* `Safe` – the property of a point

## Hypotheses
* `hw` – the whole set's verdict gives safety on the box
* `hv` – a box's verdict gives safety on it
* `h` – the splits verified

## Conclusion
* every point of the box is safe
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ} {σ : Type}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The two halves of a cut cover the box. -/
private theorem aux_halves_cover (lo hi : Vec 𝕋 n) (d : ℕ) (x : Vec ℝ n)
    (hx : x ∈ (⟨lo, hi⟩ : Interval (Vec 𝕋 n)).toSet) : -- --- CONCL ---
    let h := NeurNetContrSys.halvesFloat lo hi d
    x ∈ (⟨h.1.1, h.1.2⟩ : Interval (Vec 𝕋 n)).toSet ∨
      x ∈ (⟨h.2.1, h.2.2⟩ : Interval (Vec 𝕋 n)).toSet := by -- --- PROOF ---
  by_cases hd : d < n
  -- below the rounded midpoint the lower half, else the upper one
  · by_cases hm : x ⟨d, hd⟩ ≤
        toReal (FloatOps.mulUp (FloatOps.addUp (lo ⟨d, hd⟩) (hi ⟨d, hd⟩))
          (FloatOps.half FloatOps.one))
    · refine Or.inl fun i => ⟨(hx i).1, ?_⟩
      show x i ≤ toReal (if i.val = d then
          FloatOps.mulUp (FloatOps.addUp (lo i) (hi i)) (FloatOps.half FloatOps.one)
          else hi i)
      split_ifs with h
      · have : i = ⟨d, hd⟩ := Fin.ext h
        exact this ▸ hm
      · exact (hx i).2
    · refine Or.inr fun i => ⟨?_, (hx i).2⟩
      show toReal (if i.val = d then
          FloatOps.mulUp (FloatOps.addUp (lo i) (hi i)) (FloatOps.half FloatOps.one)
          else lo i) ≤ x i
      split_ifs with h
      · have : i = ⟨d, hd⟩ := Fin.ext h
        exact this ▸ (lt_of_not_ge hm).le
      · exact (hx i).1
  -- a dimension outside the box cuts nothing
  · refine Or.inl fun i => ⟨(hx i).1, ?_⟩
    show x i ≤ toReal (if i.val = d then
          FloatOps.mulUp (FloatOps.addUp (lo i) (hi i)) (FloatOps.half FloatOps.one)
        else hi i)
    rw [if_neg (fun h : i.val = d => hd (h ▸ i.isLt))]
    exact (hx i).2

/-- A piece that leaves the run verified was verified before and is safe. -/
private theorem aux_piece_sound (verdict : Vec 𝕋 n → Vec 𝕋 n → Bool)
    (cut : σ → Vec 𝕋 n → Vec 𝕋 n → ℕ × σ) (Safe : Vec ℝ n → Prop)
    (hv : ∀ lo hi, verdict lo hi = true → ∀ x ∈ (⟨lo, hi⟩ : Interval (Vec 𝕋 n)).toSet, Safe x)
    (r : ℕ) (lo hi : Vec 𝕋 n) (run : NeurNetContrSys.SplitRun 𝕋 n σ)
    (h : (NeurNetContrSys.step_piece verdict cut r lo hi run).verified = true) : -- --- CONCL ---
    run.verified = true ∧
      ∀ x ∈ (⟨lo, hi⟩ : Interval (Vec 𝕋 n)).toSet, Safe x := by -- --- PROOF ---
  induction r generalizing lo hi run with
  | zero =>
    rw [NeurNetContrSys.step_piece] at h
    split_ifs at h with hok
    exact ⟨h, hv lo hi hok⟩
  | succ r ih =>
    rw [NeurNetContrSys.step_piece] at h
    split_ifs at h with hok
    · exact ⟨h, hv lo hi hok⟩
    -- both halves verified
    · simp only at h
      split_ifs at h with hlow
      · have hu := ih _ _ _ h
        have hl := ih _ _ _ hlow
        refine ⟨hl.1, fun x hx => ?_⟩
        rcases aux_halves_cover lo hi _ x hx with hx | hx
        · exact hl.2 x hx
        · exact hu.2 x hx
      · exact absurd h hlow


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeurNetContrSys.verifySplitFloat_sound (whole : Bool)
    (verdict : Vec 𝕋 n → Vec 𝕋 n → Bool) (cut : σ → Vec 𝕋 n → Vec 𝕋 n → ℕ × σ) (depth : ℕ)
    (lo hi : Vec 𝕋 n) (c : σ) (Safe : Vec ℝ n → Prop)
    (hw : whole = true → ∀ x ∈ (⟨lo, hi⟩ : Interval (Vec 𝕋 n)).toSet, Safe x)
    (hv : ∀ lo hi, verdict lo hi = true → ∀ x ∈ (⟨lo, hi⟩ : Interval (Vec 𝕋 n)).toSet, Safe x)
    (h : (NeurNetContrSys.verifySplitFloat whole verdict cut depth lo hi c).verified
      = true) : -- --- CONCL ---
    ∀ x ∈ (⟨lo, hi⟩ : Interval (Vec 𝕋 n)).toSet, Safe x := by -- --- PROOF ---
  unfold NeurNetContrSys.verifySplitFloat at h
  split_ifs at h with hwhole
  · exact hw hwhole
  · match depth with
    | 0 => simp at h
    | 1 => simp at h
    | r + 2 =>
      simp only at h
      split_ifs at h with hlow
      · have hu := aux_piece_sound verdict cut Safe hv _ _ _ _ h
        have hl := aux_piece_sound verdict cut Safe hv _ _ _ _ hlow
        intro x hx
        rcases aux_halves_cover lo hi _ x hx with hx | hx
        · exact hl.2 x hx
        · exact hu.2 x hx
      · exact absurd h hlow

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
