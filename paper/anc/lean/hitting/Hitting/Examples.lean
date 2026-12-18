import Hitting.Lemma51
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Sanity examples for the definitions (non-vacuity)

* `faithful_zero_of_minors_ne_zero`: if every square minor of `D` (including `det D` and the empty
  minor) is nonzero, the point `0` is faithful through every order.
* The `𝔽₄` example of Section 5: for `D = [[1, 1], [1, ω]]`, `ω ∉ {0, 1}`, the origin is
  faithful through every order, `t₁ t₂ ∈ 𝒱₁(D)` (`t1t2_mem_Vspace`, the displayed combination in Section 5), and `t₁ t₂` vanishes on `𝓗_D(0)` of radius one.  Hence `DetectsAll 1 1` is false
  (`not_detectsAll_one_one`): the order in Theorem B must be at least two for `d = 1`.
* A point that is not faithful: for `D = [[0, 1], [1, 0]]`, `B(0)` is invertible but the generically
  nonzero entry `(B(t)⁻¹)₀₀` vanishes at `0` (`not_faithful_example`).
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {K : Type*} [Field K]

/-- If all square minors of `D` are nonzero then `0` is faithful through every order
(Jacobi's identity). -/
theorem faithful_zero_of_minors_ne_zero [CharP K 2] (D : Matrix ι ι K)
    (hD : ∀ I J : Finset ι, I.card = J.card → minor D I J ≠ 0) (L : ℕ) :
    FaithfulThrough D L 0 := by
  have h0 : D + diagonal 0 = D := by simp
  have hdet : IsUnit D.det := by
    have := hD univ univ rfl
    rw [minor_univ] at this
    exact isUnit_iff_ne_zero.mpr this
  refine ⟨by rw [h0]; exact hdet, fun I J h _ _ => ?_⟩
  rw [h0]
  have hJ := jacobi D hdet I J h
  intro hm
  rw [hm, mul_zero] at hJ
  exact hD Jᶜ Iᶜ (by rw [card_compl, card_compl, h]) hJ.symm

/-- Monotonicity of the hitting property in the order `L`. -/
theorem DetectsAll.mono {d L L' : ℕ} (h : DetectsAll d L) (hLL' : L ≤ L') : DetectsAll d L' := by
  intro K _ _ _ n D K' _ _ _ p hp f hf hf0
  have hp' : FaithfulThrough (D.map (algebraMap K K')) L p :=
    ⟨hp.1, fun I J hIJ hI => hp.2 I J hIJ (hI.trans hLL')⟩
  obtain ⟨q, ⟨T, hT, rfl⟩, hq⟩ := h K n D K' p hp' f hf hf0
  exact ⟨_, ⟨T, hT.trans hLL', rfl⟩, hq⟩

end General

section F4

variable {K : Type*} [Field K] [CharP K 2]

/-- The matrix `D = [[1, 1], [1, ω]]` of Section 5. -/
def DF4 (ω : K) : Matrix (Fin 2) (Fin 2) K := !![1, 1; 1, ω]

lemma minors_DF4_ne_zero (ω : K) (h0 : ω ≠ 0) (h1 : ω ≠ 1) :
    ∀ I J : Finset (Fin 2), I.card = J.card → minor (DF4 ω) I J ≠ 0 := by
  intro I J hIJ
  have hc : I.card ≤ 2 := by simpa using card_le_univ I
  rcases Nat.lt_or_ge I.card 1 with h | h
  · have hI : I = ∅ := card_eq_zero.mp (by omega)
    have hJ : J = ∅ := card_eq_zero.mp (by omega)
    subst hI hJ; simp
  · rcases Nat.lt_or_ge I.card 2 with h' | h'
    · obtain ⟨i, rfl⟩ := card_eq_one.mp (by omega : I.card = 1)
      obtain ⟨j, rfl⟩ := card_eq_one.mp (by omega : J.card = 1)
      rw [minor_singleton]
      fin_cases i <;> fin_cases j <;> simp [DF4, h0]
    · have hI : I = univ := eq_univ_of_card I (by simp; omega)
      have hJ : J = univ := eq_univ_of_card J (by simp; omega)
      rw [hI, hJ, minor_univ, det_fin_two]
      simp only [DF4]
      intro h2
      apply h1
      have h3 : (1 : K) * ω - 1 * 1 = 0 := by simpa using h2
      linear_combination h3

/-- The combination of Section 5: `det B + ω B₁₁ + B₂₂ + (ω + 1) B₁₂ = t₁ t₂`. -/
theorem t1t2_mem_Vspace (ω : K) :
    (X 0 * X 1 : MvPolynomial (Fin 2) K) ∈ Vspace 1 (DF4 ω) := by
  have hid : (X 0 * X 1 : MvPolynomial (Fin 2) K) =
      minor (shifted (DF4 ω)) univ univ + ω • minor (shifted (DF4 ω)) {0} {0} +
        minor (shifted (DF4 ω)) {1} {1} + (ω + 1) • minor (shifted (DF4 ω)) {0} {1} := by
    rw [minor_univ, det_fin_two, minor_singleton, minor_singleton, minor_singleton]
    simp [shifted, DF4, Matrix.add_apply, smul_eq_C_mul]
    have h2 : (2 : MvPolynomial (Fin 2) K) = 0 := CharTwo.two_eq_zero
    linear_combination (-(X 1) - C ω * X 0 - 2 * C ω) * h2
  rw [hid]
  have mem : ∀ I J : Finset (Fin 2), I.card = J.card → Iᶜ.card ≤ 1 →
      minor (shifted (DF4 ω)) I J ∈ Vspace 1 (DF4 ω) :=
    fun I J h hd => Submodule.subset_span ⟨I, J, h, hd, rfl⟩
  refine add_mem (add_mem (add_mem (mem _ _ rfl (by simp)) (Submodule.smul_mem _ _
    (mem _ _ rfl (by decide)))) (mem _ _ rfl (by decide))) (Submodule.smul_mem _ _
    (mem _ _ rfl (by decide)))

/-- `t₁ t₂` vanishes on the hitting set of radius one around `0`. -/
lemma t1t2_vanishes (q : Fin 2 → K) (hq : q ∈ hittingSet (0 : Fin 2 → K) 1) :
    eval q (X 0 * X 1 : MvPolynomial (Fin 2) K) = 0 := by
  obtain ⟨T, hT, rfl⟩ := hq
  simp only [eval_mul, eval_X, zero_add]
  by_cases h0 : (0 : Fin 2) ∈ T
  · have h1 : (1 : Fin 2) ∉ T := by
      intro h1
      have : ({0, 1} : Finset (Fin 2)) ⊆ T := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have := card_le_card this
      simp at this; omega
    simp [h1]
  · simp [h0]

end F4

/-- **Sanity check of Theorem B's statement**: the order `L = 1` does not suffice for `d = 1`
(the `𝔽₄` example of Section 5).  In particular any `L` as in `TheoremB` has
`L(1) ≥ 2`. -/
theorem not_detectsAll_one_one : ¬ DetectsAll 1 1 := by
  classical
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 2
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]; norm_num
  obtain ⟨ω, hω⟩ : (univ \ {0, 1} : Finset K).Nonempty := by
    rw [← card_pos]
    have := card_le_card_sdiff_add_card (s := (univ : Finset K)) (t := {0, 1})
    have h2 : ({0, 1} : Finset K).card ≤ 2 := card_insert_le _ _
    rw [card_univ, hcard] at this
    omega
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hω
  have hfaith : FaithfulThrough ((DF4 ω).map (algebraMap K K)) 1 0 := by
    rw [show (DF4 ω).map (algebraMap K K) = DF4 ω by ext i j; simp]
    exact faithful_zero_of_minors_ne_zero _ (minors_DF4_ne_zero ω hω.1 hω.2) 1
  obtain ⟨q, hq, hval⟩ := h K 2 (DF4 ω) K 0 hfaith (X 0 * X 1) (t1t2_mem_Vspace ω)
    (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  apply hval
  have := t1t2_vanishes q hq
  simpa [aeval_X] using this

/-- Any `L` witnessing `TheoremB` has `L 1 ≥ 2`. -/
theorem TheoremB_L_one_ge_two (L : ℕ → ℕ) (hL : ∀ d, DetectsAll d (L d)) : 2 ≤ L 1 := by
  by_contra h
  push Not at h
  exact not_detectsAll_one_one ((hL 1).mono (by omega))

/-- A point with `B(p)` invertible that is not faithful through order one:
`D = [[0, 1], [1, 0]]`, `p = 0`. -/
theorem not_faithful_example {K : Type*} [Field K] [CharP K 2] :
    ¬ FaithfulThrough (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) 1 0 := by
  intro ⟨hunit, h⟩
  have hD : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) + diagonal 0 = !![0, 1; 1, 0] := by simp
  rw [hD] at hunit h
  have hgen : minor (shiftedInv (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K)) {0} {0} ≠ 0 := by
    rw [minor_shiftedInv_ne_zero_iff _ _ _ rfl]
    rw [show ({0} : Finset (Fin 2))ᶜ = {1} by decide, minor_singleton]
    simp only [shifted, Matrix.add_apply, map_apply, diagonal_apply_eq]
    simp [X_ne_zero]
  have hzero : minor (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K)⁻¹ {0} {0} = 0 := by
    have hJ := jacobi _ hunit {0} {0} rfl
    rw [show ({0} : Finset (Fin 2))ᶜ = {1} by decide] at hJ
    rw [show minor (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) {1} {1} = 0 by
      rw [minor_singleton]; rfl] at hJ
    exact (mul_eq_zero.mp hJ).resolve_left hunit.ne_zero
  exact h {0} {0} rfl (by simp) hgen hzero

end Hitting
