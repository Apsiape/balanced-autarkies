import Hitting.Defs
import Hitting.Ultra

/-!
# Formal diagonal increments as polynomial conditions

For a finite label set `σ`, a set `T ⊆ σ` of incremented labels and a matrix `Y` over a field `E`,
`updMat T Y = (I + Y Δ)⁻¹ Y` over `E(u_σ)`, `Δ = diag(u_t : t ∈ T)`, is the formally updated
principal subarray of Section 5.4.

The proof of Proposition 6.1 says: "A persistence condition is a polynomial implication
after clearing denominators and comparing coefficients in the formal increments."  This file makes
that precise: for every integer polynomial `P` there are universal integer polynomials
`updCoeff T P m` (one for each monomial `m` in the increments) such that over every field
`P(updMat T Y) = 0 ↔ ∀ m, (updCoeff T P m)(Y) = 0` (`aeval_updMat_eq_zero_iff`).
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset

section Numer

variable {ι : Type*}

/-- The cleared numerator `Σ_d c_d W^d δ^{k-|d|}` of `P(W/δ)`, `k = totalDegree P`. -/
def numer {R : Type*} [CommRing R] (P : MvPolynomial ι ℤ) (W : ι → R) (δ : R) : R :=
  ∑ d ∈ P.support, (P.coeff d : R) * (∏ i ∈ d.support, W i ^ d i) *
    δ ^ (P.totalDegree - ∑ i ∈ d.support, d i)

lemma map_numer {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P : MvPolynomial ι ℤ)
    (W : ι → R) (δ : R) : φ (numer P W δ) = numer P (fun i => φ (W i)) (φ δ) := by
  simp [numer, map_sum, map_prod, map_pow, map_mul, map_intCast]

lemma numer_eq {L : Type*} [Field L] [Algebra ℤ L] (P : MvPolynomial ι ℤ) (W : ι → L) (δ : L) (hδ : δ ≠ 0) :
    numer P W δ = δ ^ P.totalDegree * aeval (fun i => W i / δ) P := by
  rw [aeval_def, eval₂_eq, Finset.mul_sum]
  apply sum_congr rfl
  intro d hd
  have hdeg : ∑ i ∈ d.support, d i ≤ P.totalDegree := le_totalDegree hd
  have e1 : ∏ i ∈ d.support, (W i / δ) ^ d i =
      (∏ i ∈ d.support, W i ^ d i) / δ ^ (∑ i ∈ d.support, d i) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    exact prod_congr rfl fun i _ => div_pow _ _ _
  rw [e1, pow_sub₀ δ hδ hdeg]
  simp only [eq_intCast]
  rw [div_eq_mul_inv]
  ring

end Numer

section Upd

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `Δ = diag(u_t : t ∈ T)` with `u_t = X t`. -/
noncomputable def incDiag (R : Type*) [CommRing R] (T : Finset σ) :
    Matrix σ σ (MvPolynomial σ R) :=
  diagonal fun s => if s ∈ T then X s else 0

/-- `I + Y Δ` over `R[u]`. -/
noncomputable def updA {R : Type*} [CommRing R] (T : Finset σ) (Y : Matrix σ σ R) :
    Matrix σ σ (MvPolynomial σ R) :=
  1 + Y.map C * incDiag R T

/-- `adj(I + Y Δ) Y` over `R[u]`. -/
noncomputable def updW {R : Type*} [CommRing R] (T : Finset σ) (Y : Matrix σ σ R) :
    Matrix σ σ (MvPolynomial σ R) :=
  (updA T Y).adjugate * Y.map C

/-- **The formally updated subarray** `Z'_T = (I + Z_T Δ)⁻¹ Z_T` over
`E(u_σ)`, with increments `u_t` for `t ∈ T` and zero increment elsewhere. -/
noncomputable def updMat {E : Type*} [Field E] (T : Finset σ) (Y : Matrix σ σ E) :
    Matrix σ σ (FractionRing (MvPolynomial σ E)) :=
  (1 + Y.map (algebraMap E (FractionRing (MvPolynomial σ E))) *
      diagonal (fun s => if s ∈ T then algebraMap (MvPolynomial σ E) _ (X s) else 0))⁻¹ *
    Y.map (algebraMap E (FractionRing (MvPolynomial σ E)))

lemma constantCoeff_det_updA {R : Type*} [CommRing R] (T : Finset σ) (Y : Matrix σ σ R) :
    constantCoeff (updA T Y).det = 1 := by
  rw [RingHom.map_det]
  have : (constantCoeff : MvPolynomial σ R →+* R).mapMatrix (updA T Y) = 1 := by
    ext i j
    simp only [updA, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, map_add]
    rw [Matrix.mul_apply]
    simp only [incDiag, diagonal_apply, Matrix.map_apply, mul_ite, mul_zero, map_sum]
    rw [Finset.sum_eq_zero]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _
      split_ifs <;> simp
  rw [this, det_one]

lemma det_updA_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (T : Finset σ)
    (Y : Matrix σ σ R) : (updA T Y).det ≠ 0 := by
  intro h
  have := constantCoeff_det_updA T Y
  rw [h, map_zero] at this
  exact zero_ne_one this

variable {E : Type*} [Field E]

lemma updMat_eq (T : Finset σ) (Y : Matrix σ σ E) (x y : σ) :
    updMat T Y x y = algebraMap _ (FractionRing (MvPolynomial σ E)) (updW T Y x y) /
      algebraMap _ (FractionRing (MvPolynomial σ E)) (updA T Y).det := by
  set ι := algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
  have hE : ∀ e : E, algebraMap E (FractionRing (MvPolynomial σ E)) e = ι (C e) := by
    intro e
    rw [IsScalarTower.algebraMap_apply E (MvPolynomial σ E), MvPolynomial.algebraMap_eq]
  have hY : Y.map (algebraMap E (FractionRing (MvPolynomial σ E))) = ι.mapMatrix (Y.map C) := by
    ext i j; simp [hE]
  have hA : 1 + Y.map (algebraMap E (FractionRing (MvPolynomial σ E))) *
      diagonal (fun s => if s ∈ T then ι (X s) else 0) = ι.mapMatrix (updA T Y) := by
    rw [hY, updA, map_add, map_one, map_mul]
    congr 2
    ext i j
    simp only [incDiag, RingHom.mapMatrix_apply, Matrix.map_apply, diagonal_apply]
    split_ifs <;> simp
  have hdet : (ι.mapMatrix (updA T Y)).det = ι (updA T Y).det := (RingHom.map_det _ _).symm
  rw [updMat, hA, Matrix.inv_def, hdet, ← RingHom.map_adjugate, hY, Ring.inverse_eq_inv',
    Matrix.smul_mul, ← map_mul, Matrix.smul_apply]
  rw [smul_eq_mul, div_eq_inv_mul]
  rfl

theorem aeval_updMat_eq_zero_iff_numer {_ : Algebra ℤ (FractionRing (MvPolynomial σ E))}
    (T : Finset σ) (Y : Matrix σ σ E)
    (P : MvPolynomial (σ × σ) ℤ) :
    aeval (fun xy : σ × σ => updMat T Y xy.1 xy.2) P = 0 ↔
      numer P (fun xy : σ × σ => updW T Y xy.1 xy.2) (updA T Y).det = 0 := by
  set ι := algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hδ : ι (updA T Y).det ≠ 0 :=
    (map_ne_zero_iff ι hinj).mpr (det_updA_ne_zero T Y)
  have key : ι (numer P (fun xy : σ × σ => updW T Y xy.1 xy.2) (updA T Y).det) =
      (ι (updA T Y).det) ^ P.totalDegree *
        aeval (fun xy : σ × σ => updMat T Y xy.1 xy.2) P := by
    have hfun : (fun xy : σ × σ => updMat T Y xy.1 xy.2) =
        fun xy => ι (updW T Y xy.1 xy.2) / ι (updA T Y).det :=
      funext fun xy => updMat_eq T Y xy.1 xy.2
    rw [hfun, map_numer, numer_eq _ _ _ hδ]
  constructor
  · intro h
    apply hinj
    rw [key, h, mul_zero, map_zero]
  · intro h
    rw [h, map_zero] at key
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hδ)

/-- The generic matrix `(X (x, y))` over `ℤ[y]`. -/
noncomputable def genMat (σ : Type*) : Matrix σ σ (MvPolynomial (σ × σ) ℤ) :=
  Matrix.of fun x y => X (x, y)

/-- **Universal coefficient polynomials** of a persistence condition: the coefficient of `u^m`
in the cleared numerator of `P(Z'_T)`, as an integer polynomial in the entries of `Z_T`. -/
noncomputable def updCoeff (T : Finset σ) (P : MvPolynomial (σ × σ) ℤ) (m : σ →₀ ℕ) :
    MvPolynomial (σ × σ) ℤ :=
  (numer P (fun xy : σ × σ => updW T (genMat σ) xy.1 xy.2) (updA T (genMat σ)).det).coeff m

lemma map_updA {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (T : Finset σ)
    (Y : Matrix σ σ R) : (MvPolynomial.map φ).mapMatrix (updA T Y) = updA T (φ.mapMatrix Y) := by
  rw [updA, updA, map_add, map_one, map_mul]
  congr 2
  · ext i j; simp
  · ext i j
    simp only [incDiag, RingHom.mapMatrix_apply, Matrix.map_apply, diagonal_apply]
    split_ifs <;> simp

/-- **Persistence conditions are polynomial**: over every field,
`P(Z'_T) = 0` iff all universal coefficient polynomials vanish at `Z_T`. -/
theorem aeval_updMat_eq_zero_iff {instE : Algebra ℤ E}
    {instF : Algebra ℤ (FractionRing (MvPolynomial σ E))}
    (T : Finset σ) (Y : Matrix σ σ E)
    (P : MvPolynomial (σ × σ) ℤ) :
    aeval (fun xy : σ × σ => updMat T Y xy.1 xy.2) P = 0 ↔
      ∀ m, aeval (fun xy : σ × σ => Y xy.1 xy.2) (updCoeff T P m) = 0 := by
  rw [aeval_updMat_eq_zero_iff_numer]
  set φ : MvPolynomial (σ × σ) ℤ →+* E := (aeval fun xy : σ × σ => Y xy.1 xy.2).toRingHom
  have hY : φ.mapMatrix (genMat σ) = Y := by
    ext i j; simp [φ, genMat]
  have hA : (MvPolynomial.map φ).mapMatrix (updA T (genMat σ)) = updA T Y := by
    rw [map_updA, hY]
  have hW : (MvPolynomial.map φ).mapMatrix (updW T (genMat σ)) = updW T Y := by
    rw [updW, updW, map_mul, RingHom.map_adjugate, hA]
    congr 1
    ext i j; simp [φ, genMat]
  have key : MvPolynomial.map φ
      (numer P (fun xy : σ × σ => updW T (genMat σ) xy.1 xy.2) (updA T (genMat σ)).det) =
      numer P (fun xy : σ × σ => updW T Y xy.1 xy.2) (updA T Y).det := by
    rw [map_numer, RingHom.map_det, hA]
    congr 1
    funext xy
    rw [← hW]
    rfl
  rw [← key, MvPolynomial.ext_iff]
  refine forall_congr' fun m => ?_
  rw [coeff_map]
  simp [updCoeff, φ]

end Upd

end Hitting
