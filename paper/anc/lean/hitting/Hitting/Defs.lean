import Hitting.Minors
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.CharP.Algebra

/-!
# Basic facts about `B(t) = D + diag t`, `𝒱_d(D)` and faithful points

* `minor_shifted_expand`: the minors of `B(t)` are multiaffine, with explicit coefficients
  (the expansion behind Section 5 and Appendix B).
* `det_shifted_ne_zero`: `det B(t) ≠ 0`, so `B(t)⁻¹` exists over `K(t)`.
* `minor_shiftedInv_eq`, `minor_inv_at_eq`: the minor of `B(t)⁻¹` on `I,J` is `N / (det B(t))^k`
  with a polynomial `N`, and the minor of `B(p)⁻¹` is `N(p) / (det B(p))^k`.  This justifies
  reading "stays nonzero at `p`" as nonvanishing of the minor of `B(p)⁻¹`.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

section General

variable {R S : Type*} [CommRing R] [CommRing S]

lemma minor_map (f : R →+* S) (A : Matrix ι ι R) (I J : Finset ι) :
    minor (A.map f) I J = f (minor A I J) := by
  unfold minor
  split_ifs
  · rw [RingHom.map_det]; rfl
  · simp

lemma minor_smul (c : R) (A : Matrix ι ι R) (I J : Finset ι) (h : I.card = J.card) :
    minor (c • A) I J = c ^ I.card * minor A I J := by
  unfold minor
  rw [dite_eq_left h.symm, dite_eq_left h.symm]
  rw [show (c • A).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h.symm) =
    c • A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h.symm) from rfl, det_smul,
    Fintype.card_fin]

@[simp] lemma minor_empty (A : Matrix ι ι R) : minor A ∅ ∅ = 1 := by
  unfold minor
  rw [dite_eq_left rfl]
  exact det_eq_one_of_card_eq_zero (by rw [Fintype.card_fin, card_empty])

lemma minor_singleton (A : Matrix ι ι R) (i j : ι) : minor A {i} {j} = A i j := by
  unfold minor
  rw [dite_eq_left (by simp), det_eq_elem_of_card_eq_one (by simp) ⟨0, by simp⟩]
  simp only [submatrix_apply]
  rw [mem_singleton.mp (orderEmbOfFin_mem _ _ _), mem_singleton.mp (orderEmbOfFin_mem _ _ _)]

lemma minor_univ [CharP R 2] (A : Matrix ι ι R) : minor A univ univ = A.det := by
  classical
  rw [minor_eq_det A univ univ (Equiv.subtypeUnivEquiv (fun x => mem_univ x)).symm
    (Equiv.subtypeUnivEquiv (fun x => mem_univ x)).symm]
  rfl

end General

variable {K : Type*} [Field K]

instance charP_fractionRing_mvPolynomial {σ : Type*} [CharP K 2] :
    CharP (FractionRing (MvPolynomial σ K)) 2 :=
  charP_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial σ K) _) 2

lemma shifted_map_eval (D : Matrix ι ι K) (p : ι → K) :
    (shifted D).map (eval p) = D + diagonal p := by
  ext i j
  by_cases h : i = j
  · subst h; simp [shifted]
  · simp [shifted, h]

lemma eval_minor_shifted (D : Matrix ι ι K) (p : ι → K) (I J : Finset ι) :
    eval p (minor (shifted D) I J) = minor (D + diagonal p) I J := by
  rw [← shifted_map_eval, minor_map]

lemma aeval_minor_shifted {K' : Type*} [Field K'] [Algebra K K'] (D : Matrix ι ι K)
    (p : ι → K') (I J : Finset ι) :
    aeval p (minor (shifted D) I J) = minor (D.map (algebraMap K K') + diagonal p) I J := by
  rw [← AlgHom.coe_toRingHom, ← minor_map]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp [shifted]
  · simp [shifted, h]

/-- Multiaffine expansion of the minors of `B(t)` (characteristic two). -/
theorem minor_shifted_expand [CharP K 2] (D : Matrix ι ι K) (I J : Finset ι)
    (hIJ : I.card = J.card) :
    minor (shifted D) I J =
      ∑ U ∈ (I ∩ J).powerset, (∏ k ∈ U, X k) * C (minor D (I \ U) (J \ U)) := by
  unfold shifted
  rw [minor_add_diagonal _ _ I J hIJ]
  simp_rw [minor_map]

lemma degreeOf_prod_X_le (U : Finset ι) (i : ι) :
    degreeOf i (∏ k ∈ U, (X k : MvPolynomial ι K)) ≤ 1 := by
  classical
  refine (degreeOf_prod_le i U _).trans ?_
  simp only [degreeOf_X]
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

/-- Minors of `B(t)` are multiaffine: of degree at most one in each variable. -/
theorem degreeOf_minor_shifted_le [CharP K 2] (D : Matrix ι ι K) (I J : Finset ι)
    (hIJ : I.card = J.card) (i : ι) : degreeOf i (minor (shifted D) I J) ≤ 1 := by
  rw [minor_shifted_expand D I J hIJ]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun U _ => ?_)
  refine (degreeOf_mul_le i _ _).trans ?_
  rw [degreeOf_C, add_zero]
  exact degreeOf_prod_X_le U i

/-- `det B(t)` is a nonzero polynomial: specializing all `t_i` to one variable gives a
characteristic polynomial, which is monic. -/
theorem det_shifted_ne_zero (D : Matrix ι ι K) : (shifted D).det ≠ 0 := by
  classical
  intro h
  have h2 := congrArg (aeval (R := K) (fun _ : ι => (Polynomial.X : Polynomial K))) h
  rw [map_zero, ← AlgHom.coe_toRingHom, RingHom.map_det] at h2
  apply (Matrix.charpoly_monic (-D)).ne_zero
  rw [← h2, charpoly]
  congr 1
  ext i j : 1
  by_cases hij : i = j
  · subst hij; simp [shifted, add_comm]
  · simp [shifted, hij]

lemma det_map' {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix n n R) : (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

lemma adjugate_map {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix n n R) : (M.map f).adjugate = M.adjugate.map f :=
  (RingHom.map_adjugate f M).symm

/-- Inversion commutes with a ring homomorphism between fields. -/
lemma inv_map_field {n K₂ : Type*} [Fintype n] [DecidableEq n] [Field K₂] (f : K →+* K₂)
    (A : Matrix n n K) :
    (A.map f)⁻¹ = A⁻¹.map f := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv', Ring.inverse_eq_inv',
    adjugate_map, det_map', ← map_inv₀]
  ext i j
  simp

/-- The rational function `det (B(t)⁻¹[I,J])` equals `N / (det B(t))^{#I}` with the polynomial
numerator `N = det (adj B(t))[I,J]`. -/
theorem minor_shiftedInv_eq (D : Matrix ι ι K) (I J : Finset ι) (h : I.card = J.card) :
    minor (shiftedInv D) I J =
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
          (minor (adjugate (shifted D)) I J) /
        (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (shifted D).det) ^
          I.card := by
  unfold shiftedInv
  rw [Matrix.inv_def, Ring.inverse_eq_inv', minor_smul _ _ _ _ h, adjugate_map, minor_map,
    det_map', inv_pow, div_eq_inv_mul]

/-- The value at `p` of the rational function of `minor_shiftedInv_eq` is the minor of `B(p)⁻¹`
(the denominator does not vanish at `p` when `B(p)` is invertible). -/
theorem minor_inv_at_eq (D : Matrix ι ι K) (p : ι → K) (I J : Finset ι) (h : I.card = J.card) :
    minor (D + diagonal p)⁻¹ I J =
      eval p (minor (adjugate (shifted D)) I J) / (eval p (shifted D).det) ^ I.card := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', minor_smul _ _ _ _ h, ← shifted_map_eval,
    adjugate_map, minor_map, det_map', inv_pow, div_eq_inv_mul]

end Hitting
