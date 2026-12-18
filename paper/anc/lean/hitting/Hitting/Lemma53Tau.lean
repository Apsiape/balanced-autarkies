import Hitting.Lemma53

/-!
# Lemma 5.3, part 2: differentiating in a diagonal indeterminate

On `K(w)` we construct the ring map `τ_ℓ : K(w) → K(w)[ε]`, `f ↦ f + ε ∂f/∂w_ℓ`, as the extension
of `w_k ↦ w_k + ε [k = ℓ]` to the fraction field.  It sends `Z = (M + diag w)⁻¹` to
`Z + ε Z E_ℓℓ Z` (characteristic two: the derivative of an inverse has positive sign).
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset TrivSqZeroExt

variable {H : Type*} [Fintype H] [DecidableEq H] [LinearOrder H] {K : Type*} [Field K]

local notation "Fw" => FractionRing (MvPolynomial H K)
local notation "ε" => (DualNumber.eps : DualNumber (FractionRing (MvPolynomial H K)))

/-- `w_k ↦ w_k + ε [k = ℓ]` on polynomials. -/
noncomputable def tauPoly (ℓ : H) : MvPolynomial H K →+* DualNumber Fw :=
  eval₂Hom ((inlHom Fw Fw).comp (algebraMap K Fw)) fun k =>
    inl (algebraMap (MvPolynomial H K) Fw (X k)) + if k = ℓ then ε else 0

lemma fst_tauPoly (ℓ : H) (p : MvPolynomial H K) :
    (tauPoly ℓ p).fst = algebraMap (MvPolynomial H K) Fw p := by
  have : (fstHom Fw Fw Fw).toRingHom.comp (tauPoly ℓ) = algebraMap (MvPolynomial H K) Fw := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [tauPoly, IsScalarTower.algebraMap_apply K (MvPolynomial H K) Fw]
    · intro k
      by_cases hk : k = ℓ <;> simp [tauPoly, hk]
  exact RingHom.congr_fun this p

/-- The derivation `τ_ℓ = id + ε ∂/∂w_ℓ` on `K(w)`. -/
noncomputable def tau (ℓ : H) : Fw →+* DualNumber Fw :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial H K)) (g := tauPoly ℓ) fun y => by
    rw [isUnit_iff_isUnit_fst, fst_tauPoly]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (nonZeroDivisors.ne_zero y.2))

lemma tau_algebraMap (ℓ : H) (p : MvPolynomial H K) :
    tau ℓ (algebraMap (MvPolynomial H K) Fw p) = tauPoly ℓ p :=
  IsLocalization.lift_eq _ _

lemma fst_tau (ℓ : H) (x : Fw) : (tau ℓ x).fst = x := by
  have : (fstHom Fw Fw Fw).toRingHom.comp (tau ℓ) = RingHom.id Fw := by
    apply IsFractionRing.ringHom_ext (A := MvPolynomial H K)
    intro p
    simp [tau_algebraMap, fst_tauPoly]
  exact RingHom.congr_fun this x

lemma tau_eq (ℓ : H) (x : Fw) :
    tau ℓ x = inlHom Fw Fw x + ε * inlHom Fw Fw (tau ℓ x).snd := by
  apply TrivSqZeroExt.ext <;> simp [fst_tau]

/-- Inversion commutes with ring maps when the determinant is a unit. -/
lemma inv_map_of_isUnit {n A B : Type*} [Fintype n] [DecidableEq n] [CommRing A] [CommRing B]
    (f : A →+* B) (N : Matrix n n A) (hN : IsUnit N.det) : (N.map f)⁻¹ = N⁻¹.map f := by
  apply inv_eq_right_inv
  rw [← Matrix.map_mul, mul_nonsing_inv N hN, Matrix.map_one _ (map_zero f) (map_one f)]

/-- `τ_ℓ (Z) = Z + ε Z E_ℓℓ Z` for `Z = (M + diag w)⁻¹` (characteristic two), entrywise. -/
theorem tau_Zw [CharP K 2] (M : Matrix H H K) (ℓ : H) (a b : H) :
    tau ℓ (Zw M a b) = inlHom Fw Fw (Zw M a b) +
      ε * inlHom Fw Fw ((Zw M * Matrix.single ℓ ℓ (1 : Fw) * Zw M) a b) := by
  set N := (shifted M).map (algebraMap (MvPolynomial H K) Fw)
  have hN : IsUnit N.det := by
    rw [det_map']
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (det_shifted_ne_zero M))
  have hZ : Zw M = N⁻¹ := rfl
  set s : Matrix H H (DualNumber Fw) := Matrix.scalar H ε
  set Z' := N⁻¹.map (inlHom Fw Fw)
  set E' := (Matrix.single ℓ ℓ (1 : Fw)).map (inlHom Fw Fw)
  have hNτ : N.map (tau ℓ) = N.map (inlHom Fw Fw) + s * E' := by
    refine Matrix.ext fun i j => ?_
    simp only [N, s, E', map_apply, Matrix.add_apply, scalar_apply, diagonal_mul, tau_algebraMap]
    by_cases hij : i = j
    · subst hij
      by_cases hil : i = ℓ
      · subst hil; simp [shifted, tauPoly, add_assoc,
          IsScalarTower.algebraMap_apply K (MvPolynomial H K) Fw]
      · simp [shifted, tauPoly, hil, Ne.symm hil,
          IsScalarTower.algebraMap_apply K (MvPolynomial H K) Fw]
    · simp [shifted, tauPoly, hij, Matrix.single_apply,
        IsScalarTower.algebraMap_apply K (MvPolynomial H K) Fw]
      intro h1 h2; exact absurd (h1.symm.trans h2) hij
  have hNZ : N.map (inlHom Fw Fw) * Z' = 1 := by
    rw [← Matrix.map_mul, mul_nonsing_inv N hN, Matrix.map_one _ (map_zero _) (map_one _)]
  have hss : s * s = 0 := by
    rw [show s * s = Matrix.scalar H (ε * ε) by simp [s]]
    rw [DualNumber.eps_mul_eps]; simp
  have hs2 : s + s = 0 := by
    rw [show s + s = Matrix.scalar H (ε + ε) by simp [s]]
    rw [show ε + ε = 0 by rw [← two_mul, CharTwo.two_eq_zero, zero_mul]]; simp
  have hcomm : ∀ X : Matrix H H (DualNumber Fw), X * s = s * X := fun X =>
    (Matrix.scalar_commute ε (fun _ => Commute.all _ _) X).symm.eq
  have hinv : (N.map (tau ℓ))⁻¹ = Z' + s * (Z' * E' * Z') := by
    rw [hNτ]
    apply inv_eq_right_inv
    set N' := N.map (inlHom Fw Fw)
    set X := Z' * E' * Z'
    have e1 : N' * (s * X) = s * (E' * Z') := by
      rw [← Matrix.mul_assoc, hcomm N', Matrix.mul_assoc]
      congr 1
      simp only [X, ← Matrix.mul_assoc, hNZ, Matrix.one_mul]
    have e2 : s * E' * (s * X) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc E' s X, hcomm E', Matrix.mul_assoc,
        ← Matrix.mul_assoc s s, hss, Matrix.zero_mul]
    have e3 : s * E' * Z' = s * (E' * Z') := Matrix.mul_assoc _ _ _
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hNZ, e1, e2, e3, add_zero, add_assoc,
      ← Matrix.add_mul, hs2, Matrix.zero_mul, add_zero]
  have h1 := congrFun (congrFun hinv a) b
  rw [inv_map_of_isUnit _ _ hN, map_apply] at h1
  rw [hZ, h1]
  simp only [Matrix.add_apply, s, scalar_apply, diagonal_mul, Z', E', map_apply]
  congr 1
  rw [← Matrix.map_mul, ← Matrix.map_mul, map_apply]

end Hitting
