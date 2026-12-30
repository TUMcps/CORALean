module

public import CORALean.ContSet.Ellipsoid.Float.Operations.CheckStrip
public import CORALean.ContSet.Ellipsoid.Float.Theorems.HoldsOffsetSound
public import CORALean.ContSet.Ellipsoid.Float.Theorems.InverseExactSound
public import CORALean.ContSet.Ellipsoid.Float.Theorems.HomogeneousFormCenterEq
public import CORALean.ContSet.Ellipsoid.Float.Theorems.SymmOfMulEqOne
public import CORALean.ContSet.Ellipsoid.Float.Theorems.MemOfShapeIffInverse

@[expose] public section

/-!
# A result that passes the check holds the intersection

## Inputs
* `m` – the confidence bound
* `tol` – tolerance
* `a` – witness of the ellipsoid
* `b` – witness of the strip
* `Q` – the shape matrix
* `q` – the center
* `C` – matrix of the strip
* `y` – a vector
* `M` – a matrix
* `R` – the claimed result
* `x` – a point

## Hypotheses
* `h` – the check passes
* `htol` – `tol < 1`
* `hM` – `M` is symmetric
* `hx` – a point of the ellipsoid
* `hs` – and of the strip

## Conclusion
* there is a result and the form of `x` in it is at most `1 + tol`: with `tol ≥ 0`, `x` lies in
  the result scaled by `1 + tol`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.checkStrip_sound {m : ℕ} {tol a b : ℚ} {Q : Matrix (Fin n) (Fin n) ℚ}
    {q : Fin n → ℚ} {C : Matrix (Fin m) (Fin n) ℚ} {y : Fin m → ℚ} {M : Matrix (Fin m) (Fin m) ℚ}
    {R : Option (Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ))}
    (h : Ellipsoid.checkStrip tol Q q C y M R a b = true) (htol : tol < 1)
    (hM : Mᵀ = M) {x : Fin n → ℝ}
    (hx : x ∈ (Real.Ellipsoid.ofShape (Q.map (Rat.cast : ℚ → ℝ)) fun i => (q i : ℝ)).toSet)
    (hs : ((fun i => (y i : ℝ)) - C.map (Rat.cast : ℚ → ℝ) *ᵥ x) ⬝ᵥ (M.map (Rat.cast : ℚ → ℝ) *ᵥ
      ((fun i => (y i : ℝ)) - C.map (Rat.cast : ℚ → ℝ) *ᵥ x)) ≤ 1) : -- --- CONCL ---
    ∃ Q2 q2 P2, R = some (Q2, q2) ∧ Q2 * P2 = 1 ∧ (Q2.map (Rat.cast : ℚ → ℝ)).PosSemidef ∧
      (x - fun i => (q2 i : ℝ)) ⬝ᵥ (P2.map (Rat.cast : ℚ → ℝ) *ᵥ (x - fun i => (q2 i : ℝ))) ≤
        1 + tol := by -- --- PROOF ---
  simp only [Ellipsoid.checkStrip] at h
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i P hP
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i T hT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hQo⟩, hcert⟩ := h
  -- the symmetry and the inverse of the shape matrix
  have hQpsd := (Ellipsoid.holdsOffset_sound hQo).1
  have symm_of : ∀ M : Matrix (Fin n) (Fin n) ℚ, (M.map (Rat.cast : ℚ → ℝ)).PosSemidef →
      Mᵀ = M := by
    intro M hM
    ext i j
    have := congrFun (congrFun hM.isHermitian.eq i) j
    simp only [conjTranspose_apply, map_apply, star_trivial, Rat.cast_inj] at this
    exact this
  have hQs := symm_of Q hQpsd
  obtain ⟨hPQ, hPQr⟩ := Ellipsoid.inverseExact_sound _ _ hP
  have hPs := Ellipsoid.symm_of_mul_eq_one hQs hPQ
  have hE : (x - fun i => (q i : ℝ)) ⬝ᵥ
      (P.map (Rat.cast : ℚ → ℝ) *ᵥ (x - fun i => (q i : ℝ))) ≤ 1 :=
    (Ellipsoid.mem_ofShape_iff_inverse hQpsd hPQr _ x).mp hx
  -- the certificate at `(1, x)`
  have h0 := (Ellipsoid.holdsOffset_sound hcert).1.dotProduct_mulVec_nonneg (Fin.cons 1 x)
  -- the form of the certificate is the sum of the forms
  have hmap : ∀ (A B D F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ),
      (a • A + b • B - D + F).map (Rat.cast : ℚ → ℝ) =
        (a : ℝ) • A.map (Rat.cast : ℚ → ℝ) + (b : ℝ) • B.map (Rat.cast : ℚ → ℝ) -
          D.map (Rat.cast : ℚ → ℝ) + F.map (Rat.cast : ℚ → ℝ) := by
    intro A B D F
    ext i j
    simp
  rw [star_trivial, hmap] at h0
  simp only [add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h0
  -- the form of the ellipsoid
  have f1 := Ellipsoid.homogeneousForm_center_eq hPs q (-1) x
  rw [← sub_eq_add_neg] at f1
  -- the form of the strip
  have f2 := Ellipsoid.homogeneousForm_eq (y ⬝ᵥ (M *ᵥ y) - 1) (C.transpose *ᵥ (M *ᵥ y))
    (C.transpose * M * C) x
  -- the casts of the entries of the strip's matrix
  set Cr := C.map (Rat.cast : ℚ → ℝ) with hCr
  set Mr := M.map (Rat.cast : ℚ → ℝ) with hMr
  set yr : Fin m → ℝ := fun i => (y i : ℝ) with hyr
  have hMy : (fun i => (((M *ᵥ y) i : ℚ) : ℝ)) = Mr *ᵥ yr := by
    funext i
    exact RingHom.map_mulVec (Rat.castHom ℝ) M y i
  have g1 : (fun i => (((C.transpose *ᵥ (M *ᵥ y)) i : ℚ) : ℝ)) = Crᵀ *ᵥ (Mr *ᵥ yr) := by
    funext i
    have := RingHom.map_mulVec (Rat.castHom ℝ) C.transpose (M *ᵥ y) i
    simp only [Rat.coe_castHom, Function.comp_def] at this
    rw [this, hMy, hCr, transpose_map]
  have g2 : ((y ⬝ᵥ (M *ᵥ y) : ℚ) : ℝ) = yr ⬝ᵥ (Mr *ᵥ yr) := by
    have := RingHom.map_dotProduct (Rat.castHom ℝ) y (M *ᵥ y)
    simp only [Rat.coe_castHom, Function.comp_def] at this
    rw [this, hMy]
  -- the quadratic term, and the symmetry of the weight
  have g3 : (C.transpose * M * C).map (Rat.cast : ℚ → ℝ) = Crᵀ * Mr * Cr := by
    have e := fun {a b d : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (B : Matrix (Fin b) (Fin d) ℚ) =>
      Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
    simp only [Rat.coe_castHom] at e
    rw [e, e, transpose_map]
  have hMt : Mrᵀ = Mr := by rw [hMr, ← transpose_map, hM]
  have g4 : (Mr *ᵥ yr) ⬝ᵥ (Cr *ᵥ x) = yr ⬝ᵥ (Mr *ᵥ (Cr *ᵥ x)) := by
    rw [dotProduct_mulVec yr, ← mulVec_transpose, hMt]
  have g5 : (Cr *ᵥ x) ⬝ᵥ (Mr *ᵥ yr) = yr ⬝ᵥ (Mr *ᵥ (Cr *ᵥ x)) := by rw [dotProduct_comm, g4]
  -- the form of the strip at `x` is not positive
  have s2 : Fin.cons 1 x ⬝ᵥ ((Ellipsoid.homogeneousForm (y ⬝ᵥ (M *ᵥ y) - 1)
      (C.transpose *ᵥ (M *ᵥ y)) (C.transpose * M * C)).map
        (Rat.cast : ℚ → ℝ) *ᵥ Fin.cons 1 x) ≤ 0 := by
    have hs' : yr ⬝ᵥ (Mr *ᵥ yr) - 2 * (yr ⬝ᵥ (Mr *ᵥ (Cr *ᵥ x))) +
        (Cr *ᵥ x) ⬝ᵥ (Mr *ᵥ (Cr *ᵥ x)) ≤ 1 := by
      have hs2 := hs
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, g5] at hs2
      linarith
    -- the three terms of the strip's form
    have k1 : (Crᵀ *ᵥ (Mr *ᵥ yr)) ⬝ᵥ x = yr ⬝ᵥ (Mr *ᵥ (Cr *ᵥ x)) := by
      rw [mulVec_transpose, ← dotProduct_mulVec, g4]
    have k2 : x ⬝ᵥ ((Crᵀ * Mr * Cr) *ᵥ x) = (Cr *ᵥ x) ⬝ᵥ (Mr *ᵥ (Cr *ᵥ x)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [f2, g1, g3, Rat.cast_sub, g2, k1, k2, Rat.cast_one]
    linarith
  -- the slack is the constant `tol`
  have s0 := Ellipsoid.homogeneousForm_eq tol 0 0 x
  have z0 : (fun i => (((0 : Fin n → ℚ) i : ℚ) : ℝ)) ⬝ᵥ x = 0 := by simp [dotProduct]
  have z1 : ((0 : Matrix (Fin n) (Fin n) ℚ).map (Rat.cast : ℚ → ℝ)) = 0 := by
    ext i j
    simp
  rw [z0, z1, zero_mulVec, dotProduct_zero] at s0
  have har : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hbr : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hT0 : Fin.cons 1 x ⬝ᵥ (T.map (Rat.cast : ℚ → ℝ) *ᵥ Fin.cons 1 x) ≤ tol := by
    have p1 : (a : ℝ) * (Fin.cons 1 x ⬝ᵥ ((Ellipsoid.homogeneousForm (q ⬝ᵥ (P *ᵥ q) - 1) (P *ᵥ q)
        P).map (Rat.cast : ℚ → ℝ) *ᵥ Fin.cons 1 x)) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos har ?_
      rw [f1]
      push_cast
      linarith
    have p2 := mul_nonpos_of_nonneg_of_nonpos hbr s2
    linarith
  -- an empty result contradicts the strip; else read the result's form
  cases R with
  | none =>
    obtain rfl := Option.some.inj hT
    have s1 := Ellipsoid.homogeneousForm_eq 1 0 0 x
    rw [z0, z1, zero_mulVec, dotProduct_zero] at s1
    rw [s1] at hT0
    have : (tol : ℝ) < 1 := by exact_mod_cast htol
    simp only [Rat.cast_one, mul_zero, sub_zero, add_zero] at hT0
    linarith
  | some R =>
    obtain ⟨Q2, q2⟩ := R
    obtain ⟨P2, hP2, hif⟩ := Option.bind_eq_some_iff.mp hT
    split_ifs at hif with hQ2
    obtain rfl := Option.some.inj hif
    have hQ2psd := (Ellipsoid.holdsOffset_sound hQ2).1
    -- the inverse of the result and the form about its center
    obtain ⟨hPQ2, -⟩ := Ellipsoid.inverseExact_sound _ _ hP2
    have hP2s := Ellipsoid.symm_of_mul_eq_one (symm_of Q2 hQ2psd) hPQ2
    have f3 := Ellipsoid.homogeneousForm_center_eq hP2s q2 (-1) x
    rw [← sub_eq_add_neg] at f3
    refine ⟨Q2, q2, P2, rfl, hPQ2, hQ2psd, ?_⟩
    rw [f3] at hT0
    push_cast at hT0
    linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
