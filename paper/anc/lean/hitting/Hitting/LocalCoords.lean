import Hitting.Laplace
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# A local change of coordinates

For a nonsingular `B₀` with inverse `Y₀` and a set `S` of coordinates, put `R = Y₀[S,S]` and
increment the diagonal of `B₀` on `S` by the reciprocals `x_s = 1/v_s` of new variables.  The paper
shows that, after multiplying by `x^S`'s inverse `v^S`, every complementary
determinant of the updated matrix with at most `d` deletions is `det B₀` times an element of
`𝒱_d(R)` (the span `𝒫_d(R)` of Section 5.1 written in the reciprocal variables `v`).

`local_change` proves this inclusion.  The proof follows the paper: the determinant lemma
(`g = det B'/det B₀`), the Woodbury identity (`B'⁻¹ = Y₀ - Y₀ E W Eᵀ Y₀`), Jacobi's identity, and
an expansion of the resulting minor, here done by a Schur complement and Laplace expansion along
constant rows and columns (`det_bordered_mem_Vspace`).
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {F : Type*} [Field F]

/-- `B₀ + diag(x)` with `x_s = 1/v_s` for `s ∈ S` and no increment off `S`, over the field of
rational functions in the variables `v_s`, `s ∈ S`. -/
noncomputable def recipShift (B₀ : Matrix ι ι F) (S : Finset ι) :
    Matrix ι ι (FractionRing (MvPolynomial S F)) :=
  B₀.map (algebraMap F _) + diagonal fun i =>
    if h : i ∈ S then
      (algebraMap (MvPolynomial S F) (FractionRing (MvPolynomial S F)) (X ⟨i, h⟩))⁻¹
    else 0

lemma submatrix_mul_id {α β γ δ ε : Type*} [Fintype β] {R : Type*} [CommRing R]
    (A : Matrix α β R) (B : Matrix β γ R) (f : δ → α) (g : ε → γ) :
    (A * B).submatrix f g = A.submatrix f id * B.submatrix id g := by
  ext i j; rfl

/-- **Local change of coordinates**, the inclusion used in Section 5.1: for
`#I = #J` with at most `d` deleted rows, `v^S · det (B₀ + diag(1/v)_S)[I,J]` equals
`det B₀` times an element of `𝒱_d(Y₀[S,S])`, viewed in the rational function field. -/
theorem local_change [CharP F 2] (d : ℕ) (B₀ : Matrix ι ι F) (hB : IsUnit B₀.det)
    (S : Finset ι) (I J : Finset ι) (hIJ : I.card = J.card) (hd : Iᶜ.card ≤ d) :
    ∃ q ∈ Vspace d (B₀⁻¹.submatrix (Subtype.val : S → ι) Subtype.val),
      algebraMap (MvPolynomial S F) (FractionRing (MvPolynomial S F)) (∏ s : S, X s) *
          minor (recipShift B₀ S) I J =
        algebraMap (MvPolynomial S F) (FractionRing (MvPolynomial S F)) (C B₀.det * q) := by
  classical
  -- notation
  obtain ⟨φ, hφdef⟩ : ∃ φ, φ = algebraMap (MvPolynomial S F) (FractionRing (MvPolynomial S F)) :=
    ⟨_, rfl⟩
  have hφ : Function.Injective φ := hφdef ▸ IsFractionRing.injective _ _
  obtain ⟨φ₀, hφ₀def⟩ : ∃ φ₀, φ₀ = algebraMap F (FractionRing (MvPolynomial S F)) := ⟨_, rfl⟩
  have hφ₀ : ∀ a, φ₀ a = φ (C a) := fun a => by
    rw [hφ₀def, hφdef]; exact IsScalarTower.algebraMap_apply F (MvPolynomial S F) _ a
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix S S F, M = B₀⁻¹.submatrix Subtype.val Subtype.val := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v : S → FractionRing (MvPolynomial S F), v = fun s => φ (X s) := ⟨_, rfl⟩
  have hv : ∀ s, v s ≠ 0 := fun s => by rw [hvdef]; exact (map_ne_zero_iff φ hφ).mpr (X_ne_zero s)
  obtain ⟨E, hEdef⟩ : ∃ E : Matrix ι S (FractionRing (MvPolynomial S F)),
    E = Matrix.of fun i s => if i = s.1 then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨Xd, hXddef⟩ : ∃ Xd : Matrix S S (FractionRing (MvPolynomial S F)),
    Xd = diagonal fun s => (v s)⁻¹ := ⟨_, rfl⟩
  obtain ⟨Y', hY'def⟩ : ∃ Y', Y' = B₀⁻¹.map φ₀ := ⟨_, rfl⟩
  have hB₀' : IsUnit (B₀.map φ₀).det := by rw [det_map']; exact hB.map φ₀
  have hY' : (B₀.map φ₀)⁻¹ = Y' := by rw [hY'def]; exact inv_map_field φ₀ B₀
  obtain ⟨G, hGdef⟩ : ∃ G, G = (shifted M).map φ := ⟨_, rfl⟩
  have hG : IsUnit G.det := by
    rw [hGdef, det_map']
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ hφ).mpr (det_shifted_ne_zero M))
  -- the updated matrix
  have hEXE : E * Xd * Eᵀ = diagonal fun i => if h : i ∈ S then (v ⟨i, h⟩)⁻¹ else 0 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, hEdef, hXddef, of_apply]
    by_cases hij : i = j
    · subst hij
      rw [diagonal_apply_eq]
      by_cases hi : i ∈ S
      · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro b _ hb
          have : i ≠ b.1 := fun h => hb (Subtype.ext h.symm)
          simp [this]
        · simp
      · rw [dite_eq_right hi]
        refine Finset.sum_eq_zero fun b _ => ?_
        have : i ≠ b.1 := fun h => hi (h ▸ b.2)
        simp [this]
    · rw [diagonal_apply_ne _ hij]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : i = b.1
      · have : j ≠ b.1 := fun h => hij (h1.trans h.symm)
        simp [this]
      · simp [h1]
  have hB' : recipShift B₀ S = B₀.map φ₀ + E * Xd * Eᵀ := by
    rw [hEXE, recipShift, ← hφ₀def, ← hφdef, hvdef]
  have hEYE : Eᵀ * Y' * E = M.map φ₀ := by
    ext s t
    rw [hEdef, hY'def, hMdef]
    simp only [mul_apply, transpose_apply, of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    rfl
  have hXdinv : Xd⁻¹ = diagonal v := by
    apply Matrix.inv_eq_left_inv
    rw [hXddef, diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext s
    exact mul_inv_cancel₀ (hv s)
  have hGeq : G = Xd⁻¹ + Eᵀ * Y' * E := by
    rw [hXdinv, hEYE, hGdef]
    ext s t
    by_cases hst : s = t
    · subst hst; simp [shifted, hvdef, hφ₀, add_comm]
    · simp [shifted, hst, hφ₀]
  have hXd : IsUnit Xd.det := by
    rw [hXddef, det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun s _ => inv_ne_zero (hv s))
  -- Woodbury and the determinant lemma
  have hinv : (recipShift B₀ S)⁻¹ = Y' - Y' * E * G⁻¹ * Eᵀ * Y' := by
    rw [hB', add_mul_mul_inv_eq_sub (B₀.map φ₀) E Xd Eᵀ ((isUnit_iff_isUnit_det _).mpr hB₀')
      ((isUnit_iff_isUnit_det _).mpr hXd), hY', ← hGeq]
    rw [hY', ← hGeq]
    exact (isUnit_iff_isUnit_det _).mpr hG
  have hdet : (recipShift B₀ S).det = (B₀.map φ₀).det * (G.det * Xd.det) := by
    rw [hB', det_add_mul (E * Xd) Eᵀ hB₀', hY', ← det_mul]
    congr 2
    have h1 : Eᵀ * Y' * (E * Xd) = (Eᵀ * Y' * E) * Xd := by
      simp only [Matrix.mul_assoc]
    have h2 : Xd⁻¹ * Xd = 1 := Matrix.nonsing_inv_mul Xd hXd
    rw [h1, hGeq, Matrix.add_mul, h2, add_comm]
  have hdetB' : IsUnit (recipShift B₀ S).det := by
    rw [hdet]; exact hB₀'.mul (hG.mul hXd)
  -- Jacobi's identity for the updated matrix
  have hJ := jacobi (recipShift B₀ S) hdetB' Jᶜ Iᶜ (by rw [card_compl, card_compl, hIJ])
  rw [compl_compl, compl_compl] at hJ
  rw [← hJ, hinv]
  -- the complementary minor of `Y' - Y' E G⁻¹ Eᵀ Y'`
  obtain ⟨k, hkJ⟩ : ∃ k, Jᶜ.card = k := ⟨_, rfl⟩
  have hk : Iᶜ.card = k := by rw [← hkJ, card_compl, card_compl, hIJ]
  have hkd : k ≤ d := hk ▸ hd
  set oJ := Jᶜ.orderEmbOfFin hkJ
  set oI := Iᶜ.orderEmbOfFin hk
  have hmin : minor (Y' - Y' * E * G⁻¹ * Eᵀ * Y') Jᶜ Iᶜ =
      ((Y' - Y' * E * G⁻¹ * Eᵀ * Y').submatrix oJ oI).det := by
    subst hkJ
    rw [minor, dite_eq_left hk]
  set Cm : Matrix (Fin k) (Fin k) F := B₀⁻¹.submatrix oJ oI
  set Pm : Matrix (Fin k) S F := B₀⁻¹.submatrix oJ Subtype.val
  set Qm : Matrix S (Fin k) F := B₀⁻¹.submatrix Subtype.val oI
  have hYE : Y' * E = (B₀⁻¹.submatrix id Subtype.val).map φ₀ := by
    ext i s
    rw [hEdef, hY'def]
    simp [mul_apply]
  have hEY : Eᵀ * Y' = (B₀⁻¹.submatrix Subtype.val id).map φ₀ := by
    ext s j
    rw [hEdef, hY'def]
    simp [mul_apply]
  have hsub : (Y' - Y' * E * G⁻¹ * Eᵀ * Y').submatrix oJ oI =
      Cm.map φ₀ - Pm.map φ₀ * G⁻¹ * Qm.map φ₀ := by
    have h1 : (Y' - Y' * E * G⁻¹ * Eᵀ * Y').submatrix oJ oI =
        Y'.submatrix oJ oI - ((Y' * E) * G⁻¹ * (Eᵀ * Y')).submatrix oJ oI := by
      rw [show Y' * E * G⁻¹ * Eᵀ * Y' = (Y' * E) * G⁻¹ * (Eᵀ * Y') by
        simp only [Matrix.mul_assoc]]
      ext; rfl
    rw [h1, submatrix_mul_id, submatrix_mul_id, hYE, hEY, hY'def]
    rfl
  -- Schur complement
  let _ := invertibleOfIsUnitDet G hG
  have hschur := det_fromBlocks₂₂ (Cm.map φ₀) (Pm.map φ₀) (Qm.map φ₀) G
  rw [invOf_eq_nonsing_inv] at hschur
  set G₀ := fromBlocks (Cm.map C) (Pm.map C) (Qm.map C) (shifted M)
  have hG₀ : fromBlocks (Cm.map φ₀) (Pm.map φ₀) (Qm.map φ₀) G = G₀.map φ := by
    rw [fromBlocks_map, hGdef]
    congr 1 <;> ext <;> simp [hφ₀]
  have hmem := det_bordered_mem_Vspace d M (κ := Fin k) (by simpa using hkd) Cm Pm Qm
  refine ⟨G₀.det, by rw [← hMdef]; exact hmem, ?_⟩
  rw [hmin, hsub, hdet, map_mul, ← hφdef]
  have hprod : φ (∏ s : S, X s) * Xd.det = 1 := by
    rw [map_prod, hXddef, det_diagonal, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun s _ => ?_
    have := hv s
    rw [hvdef] at this ⊢
    exact mul_inv_cancel₀ this
  have hB0 : (B₀.map φ₀).det = φ (C B₀.det) := by rw [det_map', hφ₀]
  calc φ (∏ s : S, X s) * ((B₀.map φ₀).det * (G.det * Xd.det) *
        (Cm.map φ₀ - Pm.map φ₀ * G⁻¹ * Qm.map φ₀).det)
      = (φ (∏ s : S, X s) * Xd.det) * (B₀.map φ₀).det *
          (G.det * (Cm.map φ₀ - Pm.map φ₀ * G⁻¹ * Qm.map φ₀).det) := by ring
    _ = φ (C B₀.det) * φ G₀.det := by
      rw [hprod, one_mul, hB0, ← hschur, hG₀, det_map']

end Hitting
