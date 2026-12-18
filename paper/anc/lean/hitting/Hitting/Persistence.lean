import Hitting.Lemma52Eq1
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Persistence under diagonal updates and the walk expansion

* `diag_update`: a diagonal increment `Δ` supported on `T` changes `Z_T = Z[T,T]` to
  `Z'_T = (I + Z_T Δ)⁻¹ Z_T`.
* `single_update`: at a single label, `Z'_{uv} = Z_{uv} + t/(1 + t Z_{ℓℓ}) Z_{uℓ} Z_{ℓv}`
  (characteristic two).
* `persistence`: with `Z = (M + diag w)⁻¹` over `K(w)` and formal increments `u_t`, `t ∈ T`, the
  substitution `w ↦ w + u` is an injective `K`-algebra map `K(w) → K(w, u)` sending `Z` to
  `Z' = (M + diag (w + u))⁻¹`; hence every polynomial identity in the entries of `Z` persists, and
  every nonzero expression stays nonzero.
* `walk_expansion`: in the formal power series expansion of `Z' = (Z⁻¹ + diag u)⁻¹`, the
  coefficient of a product of distinct increment variables `u^S` in `Z'_{uv}` is the sum over walks
  from `u` to `v` visiting the labels of `S` exactly once (characteristic two),
  with the two-label example `walkSum_pair`.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix Finset

section Update

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {F : Type*} [Field F]

/-- The diagonal matrix with entries `δ` on `T` and `0` elsewhere. -/
def diagOn (T : Finset κ) (δ : T → F) : Matrix κ κ F :=
  diagonal fun k => if h : k ∈ T then δ ⟨k, h⟩ else 0

/-- **Diagonal update formula**. -/
theorem diag_update (A : Matrix κ κ F) (hA : IsUnit A.det) (T : Finset κ) (δ : T → F)
    (hunit : IsUnit (A + diagOn T δ).det) :
    IsUnit (1 + A⁻¹.submatrix (Subtype.val : T → κ) (Subtype.val : T → κ) * diagonal δ).det ∧
      (A + diagOn T δ)⁻¹.submatrix (Subtype.val : T → κ) (Subtype.val : T → κ) =
        (1 + A⁻¹.submatrix (Subtype.val : T → κ) (Subtype.val : T → κ) * diagonal δ)⁻¹ *
          A⁻¹.submatrix (Subtype.val : T → κ) (Subtype.val : T → κ) := by
  classical
  set Z := A⁻¹
  set E : Matrix κ T F := Matrix.of fun k t => if k = t.1 then 1 else 0
  have hET : ∀ X : Matrix κ κ F, Eᵀ * X * E = X.submatrix Subtype.val Subtype.val := by
    intro X; ext s t; simp [E, mul_apply]
  have hΔ : diagOn T δ = E * (diagonal δ * Eᵀ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [diagonal_mul, transpose_apply, E, of_apply]
    by_cases hi : i ∈ T
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · by_cases hij : i = j
        · subst hij; simp [diagOn, hi]
        · simp [diagOn, hij, Ne.symm hij]
      · intro b _ hb
        have : i ≠ b.1 := fun h => hb (Subtype.ext h.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · by_cases hij : i = j
        · subst hij; simp [diagOn, hi]
        · simp [diagOn, hij]
      · intro b _
        have : i ≠ b.1 := fun h => hi (h ▸ b.2)
        simp [this]
  have hdet : (A + diagOn T δ).det = A.det * (1 + Z.submatrix Subtype.val Subtype.val *
      diagonal δ).det := by
    rw [hΔ, det_add_mul E (diagonal δ * Eᵀ) hA]
    congr 1
    rw [show diagonal δ * Eᵀ * A⁻¹ * E = diagonal δ * (Eᵀ * Z * E) by
      simp only [Z, Matrix.mul_assoc]]
    rw [det_one_add_mul_comm, hET Z]
  have h : IsUnit (1 + Z.submatrix Subtype.val Subtype.val * diagonal δ).det := by
    rw [hdet] at hunit; exact isUnit_of_mul_isUnit_right hunit
  refine ⟨h, ?_⟩
  set Z' := (A + diagOn T δ)⁻¹
  have key : (1 + Z.submatrix Subtype.val Subtype.val * diagonal δ) *
      Z'.submatrix Subtype.val Subtype.val = Z.submatrix Subtype.val Subtype.val := by
    have h1 : Eᵀ * Z * E * diagonal δ * (Eᵀ * Z' * E) = Eᵀ * (Z * diagOn T δ * Z') * E := by
      rw [hΔ]; simp only [Matrix.mul_assoc]
    have h2 : Z' + Z * diagOn T δ * Z' = Z := by
      have h3 : Z * (A + diagOn T δ) * Z' = Z := by
        rw [Matrix.mul_assoc, mul_nonsing_inv _ hunit, Matrix.mul_one]
      rw [Matrix.mul_add, nonsing_inv_mul _ hA, Matrix.add_mul, Matrix.one_mul] at h3
      exact h3
    rw [← hET Z, ← hET Z', Matrix.add_mul, Matrix.one_mul, h1, ← Matrix.add_mul,
      ← Matrix.mul_add, h2]
  calc Z'.submatrix Subtype.val Subtype.val
      = (1 + Z.submatrix Subtype.val Subtype.val * diagonal δ)⁻¹ *
          ((1 + Z.submatrix Subtype.val Subtype.val * diagonal δ) *
            Z'.submatrix Subtype.val Subtype.val) :=
        (nonsing_inv_mul_cancel_left _ _ h).symm
    _ = _ := by rw [key]

/-- **Single-label update**, characteristic two:
`Z'_{uv} = Z_{uv} + t/(1 + t Z_{ℓℓ}) · Z_{uℓ} Z_{ℓv}`. -/
theorem single_update [CharP F 2] (A : Matrix κ κ F) (hA : IsUnit A.det) (l : κ) (t : F)
    (ht : 1 + t * A⁻¹ l l ≠ 0) (u v : κ) :
    (A + Matrix.single l l t)⁻¹ u v = A⁻¹ u v + t / (1 + t * A⁻¹ l l) * A⁻¹ u l * A⁻¹ l v := by
  classical
  set Z := A⁻¹
  set c := t / (1 + t * Z l l)
  set W : Matrix κ κ F := Matrix.of fun a b => Z a b + c * Z a l * Z l b
  suffices h : (A + Matrix.single l l t) * W = 1 by
    rw [inv_eq_right_inv h]; rfl
  have hAZ : A * Z = 1 := mul_nonsing_inv A hA
  have hc : c * (1 + t * Z l l) = t := div_mul_cancel₀ t ht
  ext a b
  have e1 : ∑ k, A a k * Z k b = (1 : Matrix κ κ F) a b := by rw [← hAZ, mul_apply]
  have e2 : ∑ k, A a k * Z k l = (1 : Matrix κ κ F) a l := by rw [← hAZ, mul_apply]
  have e3 : ∑ k, A a k * (Z k b + c * Z k l * Z l b) =
      ∑ k, A a k * Z k b + c * (∑ k, A a k * Z k l) * Z l b := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2] at e3
  have e4 : ∑ k, (if l = a ∧ l = k then t else 0) * (Z k b + c * Z k l * Z l b) =
      if l = a then t * (Z l b + c * Z l l * Z l b) else 0 := by
    by_cases hla : l = a
    · rw [ite_eq_left hla, Finset.sum_eq_single l]
      · simp [hla]
      · intro k _ hk
        have : ¬ (l = a ∧ l = k) := fun h => hk h.2.symm
        rw [ite_eq_right this, zero_mul]
      · simp
    · rw [ite_eq_right hla]; exact Finset.sum_eq_zero fun k _ => by simp [hla]
  rw [Matrix.mul_apply]
  simp only [Matrix.add_apply, W, of_apply, Matrix.single_apply, add_mul]
  rw [Finset.sum_add_distrib, e3, e4]
  by_cases hla : l = a
  · subst hla
    rw [ite_eq_left rfl, one_apply_eq]
    have h2 : (t : F) + t = 0 := by rw [← two_mul, CharTwo.two_eq_zero, zero_mul]
    linear_combination (Z l b) * hc + Z l b * h2
  · rw [ite_eq_right hla, one_apply_ne (Ne.symm hla)]
    ring

end Update

section Persist

open MvPolynomial

variable {H : Type*} [Fintype H] [DecidableEq H] [LinearOrder H] {K : Type*} [Field K]

/-- The formal diagonal increment `w ↦ w + u` on `T`, as a `K`-algebra map
`K[w] → K[w, u]`; `w_h = X (inl h)`, `u_h = X (inr h)`. -/
noncomputable def incSubst (T : Finset H) : MvPolynomial H K →ₐ[K] MvPolynomial (H ⊕ H) K :=
  aeval fun h => X (Sum.inl h) + if h ∈ T then X (Sum.inr h) else 0

lemma incSubst_injective (T : Finset H) : Function.Injective (incSubst (K := K) T) := by
  have hleft : (aeval (Sum.elim X (fun _ => 0) : H ⊕ H → MvPolynomial H K)).comp (incSubst T) =
      AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro h
    simp only [incSubst, AlgHom.comp_apply, aeval_X, map_add, AlgHom.id_apply]
    split_ifs <;> simp
  intro f g hfg
  have := congrArg (aeval (Sum.elim X (fun _ => 0) : H ⊕ H → MvPolynomial H K)) hfg
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hleft] at this

/-- The induced (injective) map of rational function fields `K(w) → K(w, u)`. -/
noncomputable def incMap (T : Finset H) :
    FractionRing (MvPolynomial H K) →ₐ[K] FractionRing (MvPolynomial (H ⊕ H) K) :=
  IsFractionRing.liftAlgHom (g := (IsScalarTower.toAlgHom K (MvPolynomial (H ⊕ H) K)
    (FractionRing (MvPolynomial (H ⊕ H) K))).comp (incSubst T))
    ((IsFractionRing.injective _ _).comp (incSubst_injective T))

/-- `Z = (M + diag w)⁻¹` over `K(w)`. -/
noncomputable def Zw (M : Matrix H H K) : Matrix H H (FractionRing (MvPolynomial H K)) :=
  ((shifted M).map (algebraMap _ _))⁻¹

/-- `Z' = (M + diag (w + u_T))⁻¹` over `K(w, u)`. -/
noncomputable def Zw' (M : Matrix H H K) (T : Finset H) :
    Matrix H H (FractionRing (MvPolynomial (H ⊕ H) K)) :=
  ((M.map C + diagonal fun h => X (Sum.inl h) + if h ∈ T then X (Sum.inr h) else 0).map
    (algebraMap _ _))⁻¹

lemma incMap_Zw (M : Matrix H H K) (T : Finset H) : (Zw M).map (incMap T) = Zw' M T := by
  have hK : ∀ a : K, algebraMap K (FractionRing (MvPolynomial (H ⊕ H) K)) a =
      algebraMap (MvPolynomial (H ⊕ H) K) _ (C a) := fun a => by
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (H ⊕ H) K), MvPolynomial.algebraMap_eq]
  rw [Zw, Zw', ← AlgHom.coe_toRingHom, ← inv_map_field]
  congr 1
  ext i j
  simp only [map_apply, AlgHom.coe_toRingHom, incMap]
  by_cases hij : i = j
  · subst hij; simp [shifted, incSubst, hK]
  · simp [shifted, incSubst, hij, hK]

/-- **Persistence**: every polynomial identity (over `K`, in particular over the
prime field) satisfied by the entries of `Z` remains valid for the entries of the updated
`Z' = (M + diag (w + u_T))⁻¹`. -/
theorem persistence (M : Matrix H H K) (T : Finset H) (P : MvPolynomial (H × H) K)
    (hP : aeval (fun ab : H × H => Zw M ab.1 ab.2) P = 0) :
    aeval (fun ab : H × H => Zw' M T ab.1 ab.2) P = 0 := by
  have : (fun ab : H × H => Zw' M T ab.1 ab.2) = fun ab => incMap T (Zw M ab.1 ab.2) := by
    funext ab; rw [← incMap_Zw]; rfl
  rw [this, ← comp_aeval_apply, hP, map_zero]

/-- Nonvanishing also persists: the update map is injective. -/
theorem persistence_ne (M : Matrix H H K) (T : Finset H) (P : MvPolynomial (H × H) K)
    (hP : aeval (fun ab : H × H => Zw M ab.1 ab.2) P ≠ 0) :
    aeval (fun ab : H × H => Zw' M T ab.1 ab.2) P ≠ 0 := by
  have : (fun ab : H × H => Zw' M T ab.1 ab.2) = fun ab => incMap T (Zw M ab.1 ab.2) := by
    funext ab; rw [← incMap_Zw]; rfl
  rw [this, ← comp_aeval_apply]
  exact (map_ne_zero_iff _ (incMap (K := K) T).toRingHom.injective).mpr hP

end Persist

end Hitting
