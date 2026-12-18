import Hitting.Persistence
import Hitting.UpdateCoeff

/-!
# Persistence for reindexed principal subarrays

The array of Proposition 6.1 is built from principal subarrays `Z[g(σ), g(σ)]` of the finite
matrices `Z = (M + diag w)⁻¹`, read through an injective relabelling `g : σ → H`.  Here we show that
the formally updated subarray `updMat T (Z[g,g]) = (I + Z[g,g] Δ)⁻¹ Z[g,g]` over `K(w)(u_σ)` is the
image of `Z[g,g]` under a field embedding (the substitution `w_{g s} ↦ w_{g s} + u_s` for `s ∈ T`);
hence every integer polynomial identity among the entries persists (`persistence_sub`), and in
coefficient form (`persistence_sub_coeff`).

`diag_update_emb` is the update formula of Section 5.4 for an arbitrary relabelling `g`.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset

section UpdateEmb

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {σ : Type*} [Fintype σ] [DecidableEq σ]
  {F : Type*} [Field F]

/-- The diagonal increment `Σ_s δ_s E_{g s, g s}`. -/
def diagEmb (g : σ → κ) (δ : σ → F) : Matrix κ κ F :=
  diagonal fun k => ∑ s, if g s = k then δ s else 0

/-- **Diagonal update formula** for a relabelled principal subarray. -/
theorem diag_update_emb (A : Matrix κ κ F) (hA : IsUnit A.det) (g : σ → κ) (δ : σ → F)
    (hunit : IsUnit (A + diagEmb g δ).det) :
    (A + diagEmb g δ)⁻¹.submatrix g g =
      (1 + A⁻¹.submatrix g g * diagonal δ)⁻¹ * A⁻¹.submatrix g g := by
  set Z := A⁻¹
  set E : Matrix κ σ F := Matrix.of fun k s => if k = g s then 1 else 0
  have hET : ∀ X : Matrix κ κ F, Eᵀ * X * E = X.submatrix g g := by
    intro X; ext s t; simp [E, mul_apply]
  have hΔ : diagEmb g δ = E * (diagonal δ * Eᵀ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [diagonal_mul, transpose_apply, E, of_apply, diagEmb, diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      apply sum_congr rfl
      intro s _
      by_cases h : i = g s
      · simp [h]
      · simp [h, Ne.symm h]
    · rw [ite_eq_right hij]
      symm
      apply sum_eq_zero
      intro s _
      by_cases h : i = g s
      · have : j ≠ g s := fun h' => hij (h.trans h'.symm)
        simp [h, this]
      · simp [h]
  have hdet : (A + diagEmb g δ).det = A.det * (1 + Z.submatrix g g * diagonal δ).det := by
    rw [hΔ, det_add_mul E (diagonal δ * Eᵀ) hA]
    congr 1
    rw [show diagonal δ * Eᵀ * A⁻¹ * E = diagonal δ * (Eᵀ * Z * E) by
      simp only [Z, Matrix.mul_assoc]]
    rw [det_one_add_mul_comm, hET Z]
  have h : IsUnit (1 + Z.submatrix g g * diagonal δ).det := by
    rw [hdet] at hunit; exact isUnit_of_mul_isUnit_right hunit
  set Z' := (A + diagEmb g δ)⁻¹
  have key : (1 + Z.submatrix g g * diagonal δ) * Z'.submatrix g g = Z.submatrix g g := by
    have h1 : Eᵀ * Z * E * diagonal δ * (Eᵀ * Z' * E) = Eᵀ * (Z * diagEmb g δ * Z') * E := by
      rw [hΔ]; simp only [Matrix.mul_assoc]
    have h2 : Z' + Z * diagEmb g δ * Z' = Z := by
      have h3 : Z * (A + diagEmb g δ) * Z' = Z := by
        rw [Matrix.mul_assoc, mul_nonsing_inv _ hunit, Matrix.mul_one]
      rw [Matrix.mul_add, nonsing_inv_mul _ hA, Matrix.add_mul, Matrix.one_mul] at h3
      exact h3
    rw [← hET Z, ← hET Z', Matrix.add_mul, Matrix.one_mul, h1, ← Matrix.add_mul,
      ← Matrix.mul_add, h2]
  calc Z'.submatrix g g
      = (1 + Z.submatrix g g * diagonal δ)⁻¹ *
          ((1 + Z.submatrix g g * diagonal δ) * Z'.submatrix g g) :=
        (nonsing_inv_mul_cancel_left _ _ h).symm
    _ = _ := by rw [key]

end UpdateEmb

section PersistSub

variable {H : Type*} [Fintype H] [DecidableEq H] [LinearOrder H] {K : Type*} [Field K]
  {σ : Type*} [Fintype σ] [DecidableEq σ]

local notation "Fw" => FractionRing (MvPolynomial H K)
local notation "Fu" => FractionRing (MvPolynomial σ (FractionRing (MvPolynomial H K)))

/-- The polynomial substitution `w_h ↦ w_h + Σ_{g s = h, s ∈ T} u_s`, `K[w] → K(w)[u]`. -/
noncomputable def subIncPoly (g : σ → H) (T : Finset σ) :
    MvPolynomial H K →ₐ[K] MvPolynomial σ Fw :=
  aeval fun h => C (algebraMap (MvPolynomial H K) Fw (X h)) +
    ∑ s, if g s = h then (if s ∈ T then (X s : MvPolynomial σ Fw) else 0) else 0

omit [Fintype σ] in
lemma algebraMap_C_Fu (x : Fw) : algebraMap (MvPolynomial σ Fw) Fu (C x) = algebraMap Fw Fu x := by
  rw [IsScalarTower.algebraMap_apply Fw (MvPolynomial σ Fw) Fu x, MvPolynomial.algebraMap_eq]

lemma algebraMap_C_Fw (a : K) : algebraMap (MvPolynomial H K) Fw (C a) = algebraMap K Fw a := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial H K) Fw a, MvPolynomial.algebraMap_eq]

lemma constantCoeff_comp_subIncPoly (g : σ → H) (T : Finset σ) :
    (constantCoeff : MvPolynomial σ Fw →+* Fw).comp (subIncPoly (K := K) g T).toRingHom =
      algebraMap (MvPolynomial H K) Fw := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, subIncPoly,
      aeval_C]
    rw [MvPolynomial.algebraMap_apply, constantCoeff_C, algebraMap_C_Fw]
  · intro h
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, subIncPoly,
      aeval_X, map_add, constantCoeff_C, map_sum]
    rw [Finset.sum_eq_zero, add_zero]
    intro s _
    split_ifs <;> simp

lemma subIncPoly_injective (g : σ → H) (T : Finset σ) :
    Function.Injective (subIncPoly (K := K) g T) := by
  intro a b hab
  have := congrArg (constantCoeff : MvPolynomial σ Fw →+* Fw) hab
  have e := constantCoeff_comp_subIncPoly (K := K) g T
  have ha := RingHom.congr_fun e a
  have hb := RingHom.congr_fun e b
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at ha hb
  rw [ha, hb] at this
  exact IsFractionRing.injective _ _ this

/-- The same substitution as a ring map `K[w] → K(w)(u)`. -/
noncomputable def subInc0 (g : σ → H) (T : Finset σ) : MvPolynomial H K →+* Fu :=
  (algebraMap (MvPolynomial σ Fw) Fu).comp (subIncPoly (K := K) g T).toRingHom

lemma subInc0_injective (g : σ → H) (T : Finset σ) :
    Function.Injective (subInc0 (K := K) g T) :=
  (IsFractionRing.injective (MvPolynomial σ Fw) Fu).comp (subIncPoly_injective g T)

/-- The field embedding `K(w) → K(w)(u)`, `w_h ↦ w_h + Σ_{g s = h, s ∈ T} u_s`. -/
noncomputable def subInc (g : σ → H) (T : Finset σ) : Fw →+* Fu :=
  IsFractionRing.lift (subInc0_injective (K := K) g T)

/-- **Persistence for relabelled subarrays**: the formally updated subarray is the image of the
subarray under the field embedding `subInc`. -/
theorem updMat_eq_map (M : Matrix H H K) (g : σ → H) (T : Finset σ) :
    updMat T ((Zw M).submatrix g g) = ((Zw M).submatrix g g).map (subInc g T) := by
  set A' : Matrix H H Fu :=
    ((shifted M).map (algebraMap (MvPolynomial H K) Fw)).map (algebraMap Fw Fu)
  set δ : σ → Fu := fun s => if s ∈ T then algebraMap (MvPolynomial σ Fw) Fu (X s) else 0
  have hψ : ∀ a, subInc g T (algebraMap (MvPolynomial H K) Fw a) = subInc0 g T a :=
    fun a => IsFractionRing.lift_algebraMap _ a
  have hK : ∀ a : K, subInc0 (K := K) g T (C a) =
      algebraMap Fw Fu (algebraMap (MvPolynomial H K) Fw (C a)) := by
    intro a
    simp only [subInc0, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      subIncPoly, aeval_C]
    rw [MvPolynomial.algebraMap_apply, algebraMap_C_Fu, algebraMap_C_Fw]
  have hX : ∀ h : H, subInc0 (K := K) g T (X h) =
      algebraMap Fw Fu (algebraMap (MvPolynomial H K) Fw (X h)) +
        ∑ s, if g s = h then δ s else 0 := by
    intro h
    simp only [subInc0, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      subIncPoly, aeval_X, map_add, map_sum]
    rw [algebraMap_C_Fu]
    congr 1
    apply sum_congr rfl
    intro s _
    simp only [δ]
    split_ifs <;> simp
  have hmap : ((shifted M).map (algebraMap (MvPolynomial H K) Fw)).map (subInc g T) =
      A' + diagEmb g δ := by
    ext i j
    simp only [Matrix.map_apply, hψ, A', diagEmb, Matrix.add_apply, shifted, diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, map_add, hX, hK]
      ring
    · simp only [hij, ite_false, add_zero, hK]
  have hdet0 : ((shifted M).map (algebraMap (MvPolynomial H K) Fw)).det ≠ 0 := by
    rw [det_map']
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (det_shifted_ne_zero M)
  have hA : IsUnit A'.det := by
    rw [det_map']
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (algebraMap Fw Fu)
      (RingHom.injective (algebraMap Fw Fu))).mpr hdet0)
  have hunit : IsUnit (A' + diagEmb g δ).det := by
    rw [← hmap, det_map']
    exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff (subInc g T) (RingHom.injective (subInc (K := K) g T))).mpr hdet0)
  have hAinv : A'⁻¹ = (Zw M).map (algebraMap Fw Fu) := by
    rw [Zw, inv_map_field]
  have hupd := diag_update_emb A' hA g δ hunit
  rw [← hmap, inv_map_field, hAinv] at hupd
  rw [updMat]
  have e1 : ((Zw M).submatrix g g).map (algebraMap Fw Fu) =
      ((Zw M).map (algebraMap Fw Fu)).submatrix g g := rfl
  rw [e1]
  have e2 : (diagonal fun s => if s ∈ T then algebraMap (MvPolynomial σ Fw) Fu (X s) else 0) =
      diagonal δ := rfl
  rw [e2, ← hupd]
  rfl

/-- **Persistence** for relabelled principal subarrays: every integer
polynomial identity among the entries of `Z[g,g]` survives the formal update. -/
theorem persistence_sub (M : Matrix H H K) (g : σ → H) (T : Finset σ)
    (P : MvPolynomial (σ × σ) ℤ)
    (hP : aeval (fun xy : σ × σ => Zw M (g xy.1) (g xy.2)) P = 0) :
    aeval (fun xy : σ × σ => updMat T ((Zw M).submatrix g g) xy.1 xy.2) P = 0 := by
  rw [aeval_int_eq_eval₂] at hP ⊢
  rw [updMat_eq_map]
  have := map_eval₂_int (subInc (K := K) g T) (fun xy : σ × σ => Zw M (g xy.1) (g xy.2)) P
  rw [hP, map_zero] at this
  exact this.symm

/-- Persistence in coefficient form. -/
theorem persistence_sub_coeff (M : Matrix H H K) (g : σ → H) (T : Finset σ)
    (P : MvPolynomial (σ × σ) ℤ)
    (hP : aeval (fun xy : σ × σ => Zw M (g xy.1) (g xy.2)) P = 0) (m : σ →₀ ℕ) :
    aeval (fun xy : σ × σ => Zw M (g xy.1) (g xy.2)) (updCoeff T P m) = 0 :=
  (aeval_updMat_eq_zero_iff T ((Zw M).submatrix g g) P).mp (persistence_sub M g T P hP) m

end PersistSub

end Hitting
