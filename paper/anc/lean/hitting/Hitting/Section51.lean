import Hitting.Multiaffine
import Hitting.LocalCoords

/-!
# Section 5.1: from a failed test to the constant polynomial

* `Vspace_degreeOf_le`: elements of `𝒱_d(D)` are multiaffine.
* `failed_test_support`: a nonzero `f ∈ 𝒱_d(D)` vanishing on `𝓗_D(p)` has a minimum-size support
  `H` of `f(p + x)` with `#H > L`, and setting `x` to zero off `H` leaves `c x^H`, `c ≠ 0`.
* `one_mem_Vspace_of_failed_test`: then `1 ∈ 𝒱_d(M)` for `M = B(p)⁻¹[H,H]`, in variables `w`.
* `top_monomial_mem_Vspace`: if `1 ∈ 𝒱_d(M)` then, with `Z = (M + diag w)⁻¹` over `K(w)` and any
  `S ⊆ H`, the top monomial `v^S` lies in `𝒱_d(Z[S,S])` over `K(w)`.  In the reciprocal
  variables `x = 1/v` this is the statement `1 ∈ 𝒫_d(Z[S,S])` of Section 5.1
  (see `Hitting/Pspace.lean` for the translation).
-/

set_option linter.unusedSectionVars false

namespace Hitting

open MvPolynomial Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {K : Type*} [Field K]

theorem Vspace_degreeOf_le [CharP K 2] (d : ℕ) (D : Matrix ι ι K) {f : MvPolynomial ι K}
    (hf : f ∈ Vspace d D) (i : ι) : degreeOf i f ≤ 1 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨I, J, hIJ, -, rfl⟩ := hg
    exact degreeOf_minor_shifted_le D I J hIJ i
  | zero => simp
  | add f g _ _ hf hg => exact (degreeOf_add_le i f g).trans (max_le hf hg)
  | smul c f _ hf =>
    rw [smul_eq_C_mul]
    exact (degreeOf_C_mul_le f i c).trans hf

/-- **Minimal support of a failed test**. -/
theorem failed_test_support [CharP K 2] (D : Matrix ι ι K) (p : ι → K) (d L : ℕ)
    (f : MvPolynomial ι K) (hf : f ∈ Vspace d D) (hf0 : f ≠ 0)
    (hvan : ∀ q ∈ hittingSet p L, eval q f = 0) :
    ∃ H : Finset ι, L < H.card ∧ (translate p f).coeff (sqmono H) ≠ 0 ∧
      (∀ T : Finset ι, T.card < H.card → (translate p f).coeff (sqmono T) = 0) ∧
      aeval (fun i => if i ∈ H then X i else 0) (translate p f) =
        C ((translate p f).coeff (sqmono H)) * ∏ i ∈ H, X i := by
  classical
  have hdeg := Vspace_degreeOf_le d D hf
  set g := translate p f with hg_def
  have hg0 : g ≠ 0 := fun h => hf0 (translate_injective p (by rw [← hg_def, h, map_zero]))
  obtain ⟨γ', hγ'⟩ := translate_isMultiaffine p ⟨_, multiaffine_eq_msum f hdeg⟩
  rw [← hg_def] at hγ'
  set γ : Finset ι → K := fun U => g.coeff (sqmono U) with hγ_def
  have hγ : g = msum γ := by
    have : γ' = γ := by funext U; rw [hγ_def]; simp only; rw [hγ', coeff_msum]
    rw [hγ', this]
  -- the small coefficients vanish
  have hsmall : ∀ T : Finset ι, T.card ≤ L → γ T = 0 := by
    intro T hT
    simp only [hγ_def, hg_def]
    rw [taylor_coeff f hdeg p T]
    refine Finset.sum_eq_zero fun U hU => hvan _ ⟨U, ?_, rfl⟩
    exact (card_le_card (mem_powerset.mp hU)).trans hT
  -- a support of minimum size
  have hne : (univ.filter fun T : Finset ι => γ T ≠ 0).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    apply hg0
    rw [hγ]
    have : γ = 0 := funext fun T => by simpa using h (mem_univ T)
    simp [this, msum]
  obtain ⟨H, hH, hmin⟩ := exists_min_image _ Finset.card hne
  have hH0 : γ H ≠ 0 := (mem_filter.mp hH).2
  have hlow : ∀ T : Finset ι, T.card < H.card → γ T = 0 := by
    intro T hT
    by_contra h
    have := hmin T (mem_filter.mpr ⟨mem_univ T, h⟩)
    omega
  refine ⟨H, ?_, hH0, hlow, ?_⟩
  · by_contra h
    exact hH0 (hsmall H (by omega))
  · show aeval _ g = C (γ H) * ∏ i ∈ H, X i
    conv_lhs => rw [hγ]
    simp only [msum, map_sum, map_mul, aeval_C, map_prod, aeval_X]
    rw [Finset.sum_eq_single H]
    · rw [algebraMap_eq]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by simp [hi]
    · intro U _ hU
      by_cases hUH : U ⊆ H
      · have : U.card < H.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUH, hU⟩)
        simp [hlow U this]
      · obtain ⟨i, hiU, hiH⟩ := not_subset.mp hUH
        rw [Finset.prod_eq_zero hiU (by simp [hiH]), mul_zero]
    · simp

section Transfer

variable {F : Type*} [Field F] {K₀ : Type*} [Field K₀] [Algebra K₀ F]

/-- Transfer of the local change of coordinates to a whole span: if an algebra map `Ψ` sends each
minor of `B(t)` (for `D₀` over `K₀`) to the corresponding minor of `B₀ + diag(1/v)_S`, then it
sends `𝒱_d(D₀)`, after multiplication by `v^S`, into `det B₀ · 𝒱_d(B₀⁻¹[S,S])`. -/
theorem transfer [CharP F 2] (d : ℕ) (D₀ : Matrix ι ι K₀) (B₀ : Matrix ι ι F)
    (hB : IsUnit B₀.det) (S : Finset ι)
    (Ψ : MvPolynomial ι K₀ →ₐ[K₀] FractionRing (MvPolynomial S F))
    (hΨ : ∀ I J, Ψ (minor (shifted D₀) I J) = minor (recipShift B₀ S) I J)
    {g : MvPolynomial ι K₀} (hg : g ∈ Vspace d D₀) :
    ∃ q ∈ Vspace d (B₀⁻¹.submatrix (Subtype.val : S → ι) Subtype.val),
      algebraMap (MvPolynomial S F) (FractionRing (MvPolynomial S F)) (∏ s : S, X s) * Ψ g =
        algebraMap (MvPolynomial S F) (FractionRing (MvPolynomial S F)) (C B₀.det * q) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨I, J, hIJ, hd, rfl⟩ := hg
    rw [hΨ]
    exact local_change d B₀ hB S I J hIJ hd
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨q₁, hq₁, e₁⟩ := hf
    obtain ⟨q₂, hq₂, e₂⟩ := hg
    exact ⟨q₁ + q₂, add_mem hq₁ hq₂, by rw [map_add, mul_add, e₁, e₂, mul_add, map_add]⟩
  | smul c f _ hf =>
    obtain ⟨q, hq, e⟩ := hf
    refine ⟨algebraMap K₀ F c • q, Submodule.smul_mem _ _ hq, ?_⟩
    have hc : algebraMap K₀ (FractionRing (MvPolynomial S F)) c =
        algebraMap (MvPolynomial S F) _ (C (algebraMap K₀ F c)) := by
      rw [IsScalarTower.algebraMap_apply K₀ (MvPolynomial S F), MvPolynomial.algebraMap_apply]
    rw [map_smul, mul_smul_comm, e, Algebra.smul_def, hc, smul_eq_C_mul, ← map_mul]
    congr 1
    ring

end Transfer

/-- `t ↦ p + x` with `x_i = 1/v_i` for `i ∈ H` and `x_i = 0` off `H`. -/
noncomputable def recipSubst (p : ι → K) (H : Finset ι) :
    MvPolynomial ι K →ₐ[K] FractionRing (MvPolynomial H K) :=
  aeval fun i => algebraMap K _ (p i) +
    if h : i ∈ H then (algebraMap (MvPolynomial H K) _ (X ⟨i, h⟩))⁻¹ else 0

lemma recipSubst_minor (D : Matrix ι ι K) (p : ι → K) (H I J : Finset ι) :
    recipSubst p H (minor (shifted D) I J) = minor (recipShift (D + diagonal p) H) I J := by
  rw [← AlgHom.coe_toRingHom, ← minor_map]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [recipSubst, recipShift, shifted, add_assoc]
  · simp [recipSubst, recipShift, shifted, hij]

/-- **Section 5.1**: if a nonzero `f ∈ 𝒱_d(D)` vanishes on the hitting set
`𝓗_D(p)` of radius `L` around a point `p` with `B(p)` invertible, then there is a set `H` of more
than `L` labels such that, for `M = B(p)⁻¹[H,H]`, the constant polynomial `1` lies in `𝒱_d(M)`
(in the variables `w_h`, `h ∈ H`). -/
theorem one_mem_Vspace_of_failed_test [CharP K 2] (D : Matrix ι ι K) (p : ι → K)
    (hp : IsUnit (D + diagonal p).det) (d L : ℕ) (f : MvPolynomial ι K) (hf : f ∈ Vspace d D)
    (hf0 : f ≠ 0) (hvan : ∀ q ∈ hittingSet p L, eval q f = 0) :
    ∃ H : Finset ι, L < H.card ∧
      (1 : MvPolynomial H K) ∈
        Vspace d ((D + diagonal p)⁻¹.submatrix (Subtype.val : H → ι) Subtype.val) := by
  classical
  obtain ⟨H, hHL, hc, hlow, -⟩ := failed_test_support D p d L f hf hf0 hvan
  refine ⟨H, hHL, ?_⟩
  obtain ⟨q, hq, e⟩ := transfer d D (D + diagonal p) hp H (recipSubst p H)
    (recipSubst_minor D p H) hf
  set φ := algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  set c := (translate p f).coeff (sqmono H)
  -- evaluate the left side: only the monomial `x^H` survives
  have hsub : recipSubst p H f = (aeval fun i => if h : i ∈ H then (φ (X ⟨i, h⟩))⁻¹ else 0)
      (translate p f) := by
    rw [← AlgHom.comp_apply]
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    simp [recipSubst, translate, φ]
  have hdeg := Vspace_degreeOf_le d D hf
  have hγ : translate p f = msum fun U => (translate p f).coeff (sqmono U) := by
    obtain ⟨γ', hγ'⟩ := translate_isMultiaffine p ⟨_, multiaffine_eq_msum f hdeg⟩
    have : γ' = fun U => (translate p f).coeff (sqmono U) := by
      funext U; rw [hγ', coeff_msum]
    rw [← this]; exact hγ'
  have heval : recipSubst p H f = algebraMap K _ c * ∏ s : H, (φ (X s))⁻¹ := by
    rw [hsub, hγ]
    simp only [msum, map_sum, map_mul, aeval_C, map_prod, aeval_X]
    rw [Finset.sum_eq_single H]
    · congr 1
      rw [← Finset.prod_coe_sort H]
      exact Finset.prod_congr rfl fun s _ => by simp [s.2]
    · intro U _ hU
      by_cases hUH : U ⊆ H
      · have : U.card < H.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUH, hU⟩)
        rw [show (translate p f).coeff (sqmono U) = 0 from hlow U this, map_zero, zero_mul]
      · obtain ⟨i, hiU, hiH⟩ := not_subset.mp hUH
        rw [Finset.prod_eq_zero hiU (by simp [hiH]), mul_zero]
    · simp
  rw [heval] at e
  have hprod : φ (∏ s : H, X s) * ∏ s : H, (φ (X s))⁻¹ = 1 := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun s _ =>
      mul_inv_cancel₀ ((map_ne_zero_iff φ hφ).mpr (X_ne_zero s))
  have e' : φ (C c) = φ (C (D + diagonal p).det * q) := by
    rw [← e, mul_left_comm, hprod, mul_one]
    exact (IsScalarTower.algebraMap_apply K (MvPolynomial H K) _ c)
  have e'' := hφ e'
  -- `q = (c / det B(p)) • 1`, hence `1 ∈ 𝒱_d(M)`
  have hdet := hp.ne_zero
  have hq' : q = C (c / (D + diagonal p).det) := by
    have : C (D + diagonal p).det * q = C (D + diagonal p).det * C (c / (D + diagonal p).det) := by
      rw [← e'', ← C_mul, mul_div_cancel₀ _ hdet]
    exact mul_left_cancel₀ (C_ne_zero.mpr hdet) this
  have h1 : (1 : MvPolynomial H K) = ((D + diagonal p).det / c) • q := by
    rw [hq', smul_eq_C_mul, ← C_mul, ← C_1]
    congr 1
    field_simp
  rw [h1]
  exact Submodule.smul_mem _ _ hq

section Persistence

variable {H : Type*} [Fintype H] [DecidableEq H] [LinearOrder H]

/-- `w ↦ w + x` on `S` with `x_s = 1/v_s`, from `K[w]` to the rational functions in `v_S` over
`K(w)`. -/
noncomputable def shiftSubst (S : Finset H) :
    MvPolynomial H K →ₐ[K] FractionRing (MvPolynomial S (FractionRing (MvPolynomial H K))) :=
  aeval fun i => algebraMap (FractionRing (MvPolynomial H K)) _
      (algebraMap (MvPolynomial H K) _ (X i)) +
    if h : i ∈ S then (algebraMap (MvPolynomial S (FractionRing (MvPolynomial H K))) _
      (X ⟨i, h⟩))⁻¹ else 0

lemma shiftSubst_minor (M : Matrix H H K) (S I J : Finset H) :
    shiftSubst S (minor (shifted M) I J) =
      minor (recipShift ((shifted M).map
        (algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K)))) S) I J := by
  have hK : ∀ a : K, algebraMap K (FractionRing (MvPolynomial S (FractionRing (MvPolynomial H K))))
      a = algebraMap (FractionRing (MvPolynomial H K)) _
        (algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K)) (C a)) := by
    intro a
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  rw [← AlgHom.coe_toRingHom, ← minor_map]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [shiftSubst, recipShift, shifted, hK, add_assoc]
  · simp [shiftSubst, recipShift, shifted, hK, hij]

/-- **Persistence of the constant identity**: if `1 ∈ 𝒱_d(M)` then, with
`Z = (M + diag w)⁻¹` over `K(w)`, for every `S ⊆ H` the top monomial `v^S = ∏_{s ∈ S} v_s` lies in
`𝒱_d(Z[S,S])` over `K(w)`.  In the reciprocal variables `x = 1/v` this says `1 ∈ 𝒫_d(Z[S,S])`
(see `one_mem_Pspace`). -/
theorem top_monomial_mem_Vspace [CharP K 2] (M : Matrix H H K) (d : ℕ)
    (h1 : (1 : MvPolynomial H K) ∈ Vspace d M) (S : Finset H) :
    (∏ s : S, X s : MvPolynomial S (FractionRing (MvPolynomial H K))) ∈
      Vspace d ((((shifted M).map
        (algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K))))⁻¹).submatrix
          (Subtype.val : S → H) Subtype.val) := by
  set φw := algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K))
  have hB : IsUnit ((shifted M).map φw).det := by
    rw [det_map']
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φw (IsFractionRing.injective _ _)).mpr
      (det_shifted_ne_zero M))
  obtain ⟨q, hq, e⟩ := transfer d M ((shifted M).map φw) hB S (shiftSubst S)
    (shiftSubst_minor M S) h1
  rw [map_one, mul_one] at e
  have e' := IsFractionRing.injective _ _ e
  rw [e', ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ hq

end Persistence

end Hitting
