import Hitting.Defs
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.CharP.Algebra

/-!
# Lemma 5.1: existence of a faithful point

* `exists_mem_eval_ne_zero`: a nonzero polynomial of degree `< #S` in every variable has a
  nonzero value on `Sⁿ` (the per-variable exclusion count in Lemma 5.1).
* `minor_shiftedInv_ne_zero_iff`, `minor_inv_ne_zero_iff`: by Jacobi's identity a minor of
  `B(t)⁻¹` (resp. `B(p)⁻¹`) is nonzero iff the complementary determinant of `B(t)` is a nonzero
  polynomial (resp. is nonzero at `p`).
* `lemma_5_1`: if `S ⊆ K` has more than `Σ_{j ≤ L} C(n,j)² + 2` elements, some `p ∈ Sⁿ` avoiding
  `0, 1` in every coordinate is faithful through order `L`.
* `exists_faithful_in_extension`, `faithfulCenterExists`: over a finite field of characteristic two
  such a point exists in a finite extension.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open MvPolynomial Finset Matrix

section Nonvanishing

variable {R : Type*} [CommRing R] [IsDomain R]

lemma degreeOf_eval_finSuccEquiv_le {n : ℕ} (P : MvPolynomial (Fin (n + 1)) R) (r : R)
    (j : Fin n) :
    degreeOf j (Polynomial.eval (C r) (finSuccEquiv R n P)) ≤ degreeOf j.succ P := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (degreeOf_mul_le j _ _).trans ?_
  rw [← map_pow, degreeOf_C, add_zero]
  exact degreeOf_coeff_finSuccEquiv P j k

/-- A nonzero polynomial whose degree in every variable is smaller than `#S` has a nonzero value
at some point of `Sⁿ`. -/
theorem exists_mem_eval_ne_zero :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) R), P ≠ 0 → ∀ S : Finset R,
      (∀ i, P.degreeOf i < S.card) → ∃ x : Fin n → R, (∀ i, x i ∈ S) ∧ eval x P ≠ 0
  | 0, P, hP, S, _ => by
    refine ⟨finZeroElim, fun i => i.elim0, ?_⟩
    rw [P.eq_C_of_isEmpty] at hP ⊢
    rw [eval_C]
    exact fun h => hP (by rw [h, map_zero])
  | n + 1, P, hP, S, hS => by
    classical
    set q := finSuccEquiv R n P with hq_def
    have hq : q ≠ 0 := by
      rw [hq_def]; exact (map_ne_zero_iff _ (finSuccEquiv R n).injective).mpr hP
    have hdeg : q.natDegree < S.card := by rw [hq_def, natDegree_finSuccEquiv]; exact hS 0
    obtain ⟨r, hrS, hr⟩ : ∃ r ∈ S, q.eval (C r) ≠ 0 := by
      by_contra! h
      have hsub : (S.image (C : R → MvPolynomial (Fin n) R)).val ⊆ q.roots := by
        intro z hz
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
        exact (Polynomial.mem_roots hq).mpr (h r hr)
      have := Polynomial.card_le_degree_of_subset_roots hsub
      rw [Finset.card_image_of_injective _ (C_injective _ _)] at this
      omega
    obtain ⟨x', hx'S, hx'⟩ := exists_mem_eval_ne_zero (q.eval (C r)) hr S
      (fun j => (degreeOf_eval_finSuccEquiv_le P r j).trans_lt (hS j.succ))
    refine ⟨Fin.cases r x', fun i => Fin.cases hrS hx'S i, ?_⟩
    have := eval_polynomial_eval_finSuccEquiv (x := x') P (C r)
    rw [eval_C] at this
    rw [← this]
    exact hx'

end Nonvanishing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {K : Type*} [Field K]

/-- By Jacobi's identity, a minor of `B(t)⁻¹` is nonzero as a rational function iff the
complementary determinant of `B(t)` is a nonzero polynomial. -/
theorem minor_shiftedInv_ne_zero_iff [CharP K 2] (D : Matrix ι ι K) (I J : Finset ι)
    (h : I.card = J.card) :
    minor (shiftedInv D) I J ≠ 0 ↔ minor (shifted D) Jᶜ Iᶜ ≠ 0 := by
  set φ := algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hdet : IsUnit ((shifted D).map φ).det := by
    rw [det_map']
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hφ).mpr (det_shifted_ne_zero D))
  have hJ := jacobi ((shifted D).map φ) hdet I J h
  rw [minor_map] at hJ
  unfold shiftedInv
  constructor
  · intro hm hP
    rw [hP, map_zero] at hJ
    exact hm ((mul_eq_zero.mp hJ).resolve_left hdet.ne_zero)
  · intro hP hm
    rw [hm, mul_zero, eq_comm, map_eq_zero_iff _ hφ] at hJ
    exact hP hJ

/-- By Jacobi's identity at `B(p)`, a minor of `B(p)⁻¹` is nonzero iff the complementary
determinant of `B(t)` does not vanish at `p`. -/
theorem minor_inv_ne_zero_iff [CharP K 2] (D : Matrix ι ι K) (p : ι → K)
    (hp : IsUnit (D + diagonal p).det) (I J : Finset ι) (h : I.card = J.card) :
    minor (D + diagonal p)⁻¹ I J ≠ 0 ↔ eval p (minor (shifted D) Jᶜ Iᶜ) ≠ 0 := by
  have hJ := jacobi (D + diagonal p) hp I J h
  rw [eval_minor_shifted, ← hJ]
  constructor
  · intro hm h0; exact hm ((mul_eq_zero.mp h0).resolve_left hp.ne_zero)
  · intro h0 hm; rw [hm, mul_zero] at h0; exact h0 rfl

/-- The number of pairs `(I, J)` with `#I = #J ≤ L` is at most `Σ_{j ≤ L} C(n,j)²`. -/
lemma card_pairs_le (n L : ℕ) :
    (((univ : Finset (Finset (Fin n))) ×ˢ univ).filter
        (fun IJ : Finset (Fin n) × Finset (Fin n) => IJ.1.card = IJ.2.card ∧ IJ.1.card ≤ L)).card ≤
      ∑ j ∈ range (L + 1), n.choose j ^ 2 := by
  classical
  have hsub : ((univ : Finset (Finset (Fin n))) ×ˢ univ).filter
        (fun IJ : Finset (Fin n) × Finset (Fin n) => IJ.1.card = IJ.2.card ∧ IJ.1.card ≤ L) ⊆
      (range (L + 1)).biUnion (fun j => (powersetCard j (univ : Finset (Fin n))) ×ˢ
        (powersetCard j (univ : Finset (Fin n)))) := by
    intro IJ hIJ
    simp only [mem_filter, mem_product, mem_univ, true_and] at hIJ
    simp only [mem_biUnion, mem_range, mem_product, mem_powersetCard, subset_univ, true_and]
    exact ⟨IJ.1.card, by omega, rfl, hIJ.1.symm⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
  apply sum_congr rfl
  intro j _
  rw [card_product, card_powersetCard, card_univ, Fintype.card_fin, sq]

/-- **Lemma 5.1**, existence part.  If `S ⊆ K` has more than
`Σ_{j ≤ L} C(n,j)² + 2` elements (the length of the list of retained determinants plus the two
optional exclusions), then some `p ∈ Sⁿ` with no coordinate equal to `0` or `1` is faithful
through order `L`. -/
theorem lemma_5_1 [CharP K 2] {n : ℕ} (D : Matrix (Fin n) (Fin n) K) (L : ℕ) (S : Finset K)
    (hS : (∑ j ∈ range (L + 1), n.choose j ^ 2) + 2 < S.card) :
    ∃ p : Fin n → K, (∀ i, p i ∈ S ∧ p i ≠ 0 ∧ p i ≠ 1) ∧ FaithfulThrough D L p := by
  classical
  set pairs := ((univ : Finset (Finset (Fin n))) ×ˢ univ).filter
    (fun IJ : Finset (Fin n) × Finset (Fin n) => IJ.1.card = IJ.2.card ∧ IJ.1.card ≤ L)
  set P : Finset (Fin n) × Finset (Fin n) → MvPolynomial (Fin n) K :=
    fun IJ => minor (shifted D) IJ.2ᶜ IJ.1ᶜ
  set 𝓛 := pairs.filter (fun IJ => P IJ ≠ 0)
  set Q := ∏ IJ ∈ 𝓛, P IJ
  have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr fun IJ h => (mem_filter.mp h).2
  set S' := S \ {0, 1}
  have hS' : S.card ≤ S'.card + 2 :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_insert_le _ _) _)
  have hdeg : ∀ i, Q.degreeOf i < S'.card := by
    intro i
    have h1 : Q.degreeOf i ≤ 𝓛.card := by
      refine (degreeOf_prod_le i _ _).trans ?_
      calc ∑ IJ ∈ 𝓛, (P IJ).degreeOf i ≤ ∑ _IJ ∈ 𝓛, 1 := by
            apply sum_le_sum
            intro IJ hIJ
            have hc := (mem_filter.mp (mem_filter.mp hIJ).1).2.1
            refine degreeOf_minor_shifted_le D _ _ ?_ i
            rw [card_compl, card_compl, hc]
        _ = 𝓛.card := by simp
    have h2 : 𝓛.card ≤ pairs.card := card_filter_le _ _
    have h3 : pairs.card ≤ ∑ j ∈ range (L + 1), n.choose j ^ 2 := card_pairs_le n L
    omega
  obtain ⟨p, hpS, hpQ⟩ := exists_mem_eval_ne_zero Q hQ S' hdeg
  have hp_all : ∀ IJ ∈ 𝓛, eval p (P IJ) ≠ 0 := by
    intro IJ hIJ
    rw [eval, map_prod] at hpQ
    exact prod_ne_zero_iff.mp hpQ IJ hIJ
  have hmem : ∀ I J : Finset (Fin n), I.card = J.card → I.card ≤ L →
      minor (shifted D) Jᶜ Iᶜ ≠ 0 → (I, J) ∈ 𝓛 := by
    intro I J h hL hP
    simp only [𝓛, pairs, mem_filter, mem_product, mem_univ, true_and]
    exact ⟨⟨h, hL⟩, hP⟩
  -- the determinant itself
  have hdet : IsUnit (D + diagonal p).det := by
    have h0 := hp_all (∅, ∅) (hmem ∅ ∅ rfl (Nat.zero_le _) (by
      simp only [compl_empty]; rw [minor_univ]; exact det_shifted_ne_zero D))
    simp only [P, compl_empty] at h0
    rw [eval_minor_shifted, minor_univ] at h0
    exact isUnit_iff_ne_zero.mpr h0
  refine ⟨p, fun i => ?_, hdet, fun I J h hL hm => ?_⟩
  · have := hpS i
    simp only [S', mem_sdiff, mem_insert, mem_singleton, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  · have hP := (minor_shiftedInv_ne_zero_iff D I J h).mp hm
    have h1 : eval p (P (I, J)) ≠ 0 := hp_all (I, J) (hmem I J h hL hP)
    simp only [P] at h1
    exact (minor_inv_ne_zero_iff D p hdet I J h).mpr h1

/-- **Lemma 5.1**, field extension part: over any field of characteristic two
(in particular a finite one), a point faithful through order `L` and avoiding `0, 1` exists in a
finite extension. -/
theorem exists_faithful_in_extension (K : Type) [Field K] [CharP K 2] (n : ℕ)
    (D : Matrix (Fin n) (Fin n) K) (L : ℕ) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K')
      (p : Fin n → K'), (∀ i, p i ≠ 0 ∧ p i ≠ 1) ∧
        FaithfulThrough (D.map (algebraMap K K')) L p := by
  classical
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (AlgebraicClosure K)
    ((∑ j ∈ range (L + 1), n.choose j ^ 2) + 3)
  let E := IntermediateField.adjoin K (S : Set (AlgebraicClosure K))
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap K E).injective 2
  let S' : Finset E := S.attach.map ⟨fun x => ⟨x.1, IntermediateField.subset_adjoin K _ x.2⟩,
    fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hS' : S'.card = (∑ j ∈ range (L + 1), n.choose j ^ 2) + 3 := by
    simp [S', hS]
  obtain ⟨p, hp, hfaith⟩ := lemma_5_1 (D.map (algebraMap K E)) L S' (by omega)
  exact ⟨E, inferInstance, inferInstance, inferInstance, p, fun i => (hp i).2, hfaith⟩

/-- The existence conjunct of `TheoremB` holds for every `L`. -/
theorem faithfulCenterExists (L : ℕ) : FaithfulCenterExists L := by
  intro K _ _ _ n D
  obtain ⟨K', h1, h2, h3, p, -, hp⟩ := exists_faithful_in_extension K n D L
  exact ⟨K', h1, h2, h3, p, hp⟩

end Hitting
