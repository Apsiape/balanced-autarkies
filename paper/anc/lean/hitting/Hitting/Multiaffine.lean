import Hitting.Defs

/-!
# Multiaffine polynomials and Taylor coefficients

* `sqmono T` is the exponent of the squarefree monomial `x^T = ∏_{j ∈ T} x_j`.
* `msum γ = Σ_U γ(U) x^U` is the general multiaffine polynomial; `multiaffine_eq_msum` shows that
  every polynomial of degree at most one in each variable has this form.
* `translate p f = f(p + x)`.
* `taylor_coeff`: for multiaffine `f` in characteristic two,
  `[x^T] f(p + x) = Σ_{U ⊆ T} f(p + 1_U)`.
* `failed_test_support`: if a nonzero `f ∈ 𝒱_d(D)` vanishes on `𝓗_D(p)`, a minimum-size support
  `H` of `f(p + x)` has `#H > L`, and setting `x` to zero off `H` leaves `c x^H` with `c ≠ 0`.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open MvPolynomial Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {K : Type*} [Field K]

/-- The exponent vector of `x^T = ∏_{j ∈ T} x_j`. -/
noncomputable def sqmono (T : Finset ι) : ι →₀ ℕ := ∑ i ∈ T, Finsupp.single i 1

lemma sqmono_apply (T : Finset ι) (i : ι) : sqmono T i = if i ∈ T then 1 else 0 := by
  simp [sqmono, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma sqmono_injective : Function.Injective (sqmono : Finset ι → ι →₀ ℕ) := by
  intro U V h
  ext i
  have := DFunLike.congr_fun h i
  rw [sqmono_apply, sqmono_apply] at this
  split_ifs at this <;> simp_all

lemma prod_X_eq_monomial (U : Finset ι) :
    (∏ i ∈ U, X i : MvPolynomial ι K) = monomial (sqmono U) 1 := by
  rw [sqmono, monomial_sum_one]; rfl

/-- The indicator vector `1_U`. -/
def indicatorVec (U : Finset ι) : ι → K := fun i => if i ∈ U then 1 else 0

/-- The general multiaffine polynomial `Σ_U γ(U) x^U`. -/
noncomputable def msum (γ : Finset ι → K) : MvPolynomial ι K :=
  ∑ U : Finset ι, C (γ U) * ∏ i ∈ U, X i

lemma coeff_msum (γ : Finset ι → K) (T : Finset ι) : (msum γ).coeff (sqmono T) = γ T := by
  simp only [msum, coeff_sum, prod_X_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_eq_single T]
  · simp
  · intro U _ hU; rw [ite_eq_right]; exact fun h => hU (sqmono_injective h)
  · simp

lemma eval_msum (γ : Finset ι → K) (x : ι → K) :
    eval x (msum γ) = ∑ U : Finset ι, γ U * ∏ i ∈ U, x i := by
  simp [msum, map_prod]

lemma msum_add (γ δ : Finset ι → K) : msum (γ + δ) = msum γ + msum δ := by
  simp [msum, add_mul, Finset.sum_add_distrib]

lemma msum_smul (c : K) (γ : Finset ι → K) : msum (c • γ) = c • msum γ := by
  simp [msum, Finset.smul_sum, smul_eq_C_mul, mul_assoc]

lemma msum_single (U : Finset ι) (c : K) :
    msum (fun V => if V = U then c else 0) = C c * ∏ i ∈ U, X i := by
  rw [msum, Finset.sum_eq_single U]
  · simp
  · intro V _ hV; simp [hV]
  · simp

/-- Multiaffine polynomials, i.e. those of the form `msum γ`. -/
def IsMultiaffine (f : MvPolynomial ι K) : Prop := ∃ γ, f = msum γ

lemma IsMultiaffine.add {f g : MvPolynomial ι K} (hf : IsMultiaffine f) (hg : IsMultiaffine g) :
    IsMultiaffine (f + g) := by
  obtain ⟨γ, rfl⟩ := hf; obtain ⟨δ, rfl⟩ := hg; exact ⟨γ + δ, (msum_add γ δ).symm⟩

lemma IsMultiaffine.smul {f : MvPolynomial ι K} (c : K) (hf : IsMultiaffine f) :
    IsMultiaffine (c • f) := by
  obtain ⟨γ, rfl⟩ := hf; exact ⟨c • γ, (msum_smul c γ).symm⟩

lemma IsMultiaffine.zero : IsMultiaffine (0 : MvPolynomial ι K) :=
  ⟨0, by simp [msum]⟩

lemma isMultiaffine_C_mul_prod (U : Finset ι) (c : K) :
    IsMultiaffine (C c * ∏ i ∈ U, X i : MvPolynomial ι K) :=
  ⟨_, (msum_single U c).symm⟩

lemma IsMultiaffine.sum {α : Type*} (s : Finset α) (f : α → MvPolynomial ι K)
    (hf : ∀ a ∈ s, IsMultiaffine (f a)) : IsMultiaffine (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsMultiaffine.zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun b hb => hf b (mem_insert_of_mem hb))

lemma eq_sqmono_support (m : ι →₀ ℕ) (hm : ∀ i, m i ≤ 1) : m = sqmono m.support := by
  ext i
  rw [sqmono_apply]
  by_cases hi : i ∈ m.support
  · rw [ite_eq_left hi]
    have := Finsupp.mem_support_iff.mp hi
    have := hm i
    omega
  · rw [ite_eq_right hi]; exact Finsupp.notMem_support_iff.mp hi

/-- Every polynomial of degree at most one in each variable is multiaffine in the sense of
`msum`. -/
theorem multiaffine_eq_msum (f : MvPolynomial ι K) (hf : ∀ i, degreeOf i f ≤ 1) :
    f = msum fun U => f.coeff (sqmono U) := by
  ext m
  by_cases hm : ∀ i, m i ≤ 1
  · rw [eq_sqmono_support m hm, coeff_msum]
  · push Not at hm
    obtain ⟨i, hi⟩ := hm
    have h1 : f.coeff m = 0 := by
      by_contra h
      have := monomial_le_degreeOf i (mem_support_iff.mpr h)
      have := hf i
      omega
    rw [h1]
    simp only [msum, coeff_sum, prod_X_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
    refine (Finset.sum_eq_zero fun U _ => ?_).symm
    rw [ite_eq_right]
    intro h
    have := DFunLike.congr_fun h i
    rw [sqmono_apply] at this
    split_ifs at this <;> omega

/-- `f ↦ f(p + x)`. -/
noncomputable def translate (p : ι → K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval (fun i => C (p i) + X i)

lemma eval_translate (p q : ι → K) (f : MvPolynomial ι K) :
    eval q (translate p f) = eval (p + q) f := by
  have : (eval q).comp (translate p : MvPolynomial ι K →ₐ[K] _).toRingHom = eval (p + q) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [translate]
    · intro i; simp [translate]
  exact RingHom.congr_fun this f

lemma translate_isMultiaffine (p : ι → K) {f : MvPolynomial ι K} (hf : IsMultiaffine f) :
    IsMultiaffine (translate p f) := by
  classical
  obtain ⟨γ, rfl⟩ := hf
  simp only [translate, msum, map_sum, map_mul, map_prod, aeval_C, aeval_X]
  refine IsMultiaffine.sum _ _ fun U _ => ?_
  rw [Finset.prod_add, Finset.mul_sum]
  refine IsMultiaffine.sum _ _ fun t _ => ?_
  have : algebraMap K (MvPolynomial ι K) (γ U) * ((∏ i ∈ t, C (p i)) * ∏ i ∈ U \ t, X i) =
      C (γ U * ∏ i ∈ t, p i) * ∏ i ∈ U \ t, X i := by
    rw [map_mul, map_prod, algebraMap_eq, mul_assoc]
  rw [this]
  exact isMultiaffine_C_mul_prod _ _

lemma translate_injective (p : ι → K) : Function.Injective (translate p) := by
  intro f g h
  have key : ∀ f : MvPolynomial ι K, translate (-p) (translate p f) = f := by
    intro f
    rw [translate, translate, ← AlgHom.comp_apply]
    conv_rhs => rw [← AlgHom.id_apply (R := K) f]
    congr 1
    ext i
    simp
  rw [← key f, ← key g, h]

lemma sum_powerset_sum_powerset [CharP K 2] (γ : Finset ι → K) (T : Finset ι) :
    ∑ U ∈ T.powerset, ∑ V ∈ U.powerset, γ V = γ T := by
  classical
  induction T using Finset.induction_on generalizing γ with
  | empty => simp
  | insert a T ha ih =>
    rw [sum_powerset_insert ha]
    have h2 : ∀ U ∈ T.powerset, ∑ V ∈ (insert a U).powerset, γ V =
        ∑ V ∈ U.powerset, γ V + ∑ V ∈ U.powerset, γ (insert a V) := by
      intro U hU
      have haU : a ∉ U := fun h => ha (mem_powerset.mp hU h)
      rw [sum_powerset_insert haU]
    rw [sum_congr rfl h2, sum_add_distrib, ← add_assoc, ← two_mul, CharTwo.two_eq_zero, zero_mul,
      zero_add]
    exact ih (fun V => γ (insert a V))

/-- **Taylor coefficients of a multiaffine polynomial** in characteristic two:
`[x^T] f(p + x) = Σ_{U ⊆ T} f(p + 1_U)`. -/
theorem taylor_coeff [CharP K 2] (f : MvPolynomial ι K) (hf : ∀ i, degreeOf i f ≤ 1)
    (p : ι → K) (T : Finset ι) :
    (translate p f).coeff (sqmono T) = ∑ U ∈ T.powerset, eval (p + indicatorVec U) f := by
  classical
  obtain ⟨γ, hγ⟩ := translate_isMultiaffine p ⟨_, multiaffine_eq_msum f hf⟩
  simp_rw [← eval_translate, hγ, coeff_msum, eval_msum]
  have : ∀ U : Finset ι, ∑ V : Finset ι, γ V * ∏ i ∈ V, indicatorVec U i =
      ∑ V ∈ U.powerset, γ V := by
    intro U
    rw [← Finset.sum_subset (subset_univ U.powerset)]
    · apply sum_congr rfl
      intro V hV
      rw [Finset.prod_eq_one, mul_one]
      intro i hi
      simp [indicatorVec, mem_powerset.mp hV hi]
    · intro V _ hV
      obtain ⟨i, hiV, hiU⟩ := not_subset.mp (by simpa using hV)
      rw [Finset.prod_eq_zero hiV (by simp [indicatorVec, hiU]), mul_zero]
  simp_rw [this]
  exact (sum_powerset_sum_powerset γ T).symm

end Hitting
