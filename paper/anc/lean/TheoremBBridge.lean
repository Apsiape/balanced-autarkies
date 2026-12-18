import Autarkies.TheoremBStatement
import Hitting.Lemma51

/-!
# Compatibility of the two formalizations of Theorem B

This file depends only on the original statements and Hitting's proof of Lemma 5.1.
No detection property is assumed in the proof of equivalence.
-/

namespace LeanCoresBridge

open Finset Matrix MvPolynomial
open Autarkies.TB
open Hitting

variable {K E : Type} [Field K] [Field E] [Algebra K E] {n : ℕ}

private lemma card_enumeration {q : ℕ} {r : Fin q → Fin n} (hr : StrictMono r) :
    (univ.image r).card = q := by
  rw [card_image_of_injective _ hr.injective, card_univ, Fintype.card_fin]

/-- Strictly increasing lists give the canonical enumeration of their image. -/
private lemma minor_of_lists {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    {q : ℕ} {r c : Fin q → Fin n} (hr : StrictMono r) (hc : StrictMono c) :
    minor A (univ.image r) (univ.image c) = (A.submatrix r c).det := by
  suffices ∀ (I J : Finset (Fin n)), I.card = q → J.card = q →
      (∀ i, r i ∈ I) → (∀ i, c i ∈ J) → minor A I J = (A.submatrix r c).det from
    this _ _ (card_enumeration hr) (card_enumeration hc)
      (fun i => mem_image_of_mem _ (mem_univ i)) (fun i => mem_image_of_mem _ (mem_univ i))
  intro I J hi hj hir hjc
  subst q
  rw [minor, dite_eq_left hj, orderEmbOfFin_unique rfl hir hr, orderEmbOfFin_unique hj hjc hc]

/-- The deletion spaces agree for every matrix, including the empty matrix. -/
theorem vspace_eq (D : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    Autarkies.TB.Vspace D d = Hitting.Vspace d D := by
  unfold Autarkies.TB.Vspace Hitting.Vspace
  congr 1
  ext f
  constructor
  · rintro ⟨q, r, c, hr, hc, hd, rfl⟩
    refine ⟨univ.image r, univ.image c, (card_enumeration hr).trans (card_enumeration hc).symm,
      ?_, (minor_of_lists (shifted D) hr hc).symm⟩
    rw [card_compl, Fintype.card_fin, card_enumeration hr]
    omega
  · rintro ⟨I, J, he, hd, rfl⟩
    refine ⟨I.card, I.orderEmbOfFin rfl, J.orderEmbOfFin he.symm,
      (I.orderEmbOfFin rfl).strictMono, (J.orderEmbOfFin he.symm).strictMono, ?_, ?_⟩
    · rw [card_compl, Fintype.card_fin] at hd
      omega
    · rw [minor, dite_eq_left he.symm]
      rfl

/-- Jacobi reduces comparison over two rational function fields to injectivity
of the coefficient map on complementary polynomial minors. -/
private lemma nonzero_after_extension [CharP K 2] (D : Matrix (Fin n) (Fin n) K)
    (I J : Finset (Fin n)) (h : I.card = J.card) :
    minor (shiftedInv (D.map (algebraMap K E))) I J ≠ 0 ↔ minor (shiftedInv D) I J ≠ 0 := by
  let φ := algebraMap K E
  have : CharP E 2 := charP_of_injective_algebraMap φ.injective 2
  have hsh : (shifted D).map (MvPolynomial.map φ) = shifted (D.map φ) := by
    ext i j
    simp only [shifted, Matrix.map_apply, Matrix.add_apply, diagonal_apply, map_add, map_C]
    split_ifs <;> simp
  rw [minor_shiftedInv_ne_zero_iff _ _ _ h, minor_shiftedInv_ne_zero_iff D _ _ h,
    ← hsh, minor_map, map_ne_zero_iff _ (MvPolynomial.map_injective _ φ.injective)]

/-- The definition using rational functions over K agrees with the definition
using rational functions after passing to E. -/
theorem faithful_iff [CharP K 2] (D : Matrix (Fin n) (Fin n) K) (L : ℕ) (p : Fin n → E) :
    Faithful D L p ↔ FaithfulThrough (D.map (algebraMap K E)) L p := by
  unfold Faithful FaithfulThrough
  rw [isUnit_iff_ne_zero]
  refine and_congr Iff.rfl ?_
  constructor
  · intro hf I J he hl hne
    have hbase := (nonzero_after_extension D I J he).mp hne
    rw [minor, dite_eq_left he.symm] at hbase ⊢
    exact hf I.card hl _ _ (I.orderEmbOfFin rfl).strictMono
      (J.orderEmbOfFin he.symm).strictMono hbase
  · intro hf j hj r c hr hc hne
    have he := (card_enumeration hr).trans (card_enumeration hc).symm
    have hbase : minor (shiftedInv D) (univ.image r) (univ.image c) ≠ 0 := by
      rw [minor_of_lists _ hr hc]
      exact hne
    have hval := hf _ _ he ((card_enumeration hr).trans_le hj)
      ((nonzero_after_extension D _ _ he).mpr hbase)
    rw [minor_of_lists _ hr hc] at hval
    exact hval

/-- Every function L satisfying one specification satisfies the other, with
exactly the same radius for each d. -/
theorem fixed_order_iff (d L : ℕ) :
    (FaithfulCenterExists L ∧ DetectsAll d L) ↔
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (n : ℕ) (D : Matrix (Fin n) (Fin n) K),
      (∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Finite E) (p : Fin n → E),
          Faithful D L p) ∧
      ∀ (E : Type) [Field E] [Algebra K E] [Finite E] (p : Fin n → E), Faithful D L p →
        ∀ f ∈ Autarkies.TB.Vspace D d, f ≠ 0 →
          ∃ T : Finset (Fin n), T.card ≤ L ∧ aeval (hitPoint p T) f ≠ 0 := by
  constructor
  · rintro ⟨hex, hdet⟩ K _ _ _ n D
    constructor
    · obtain ⟨E, _, _, _, p, hp⟩ := hex K n D
      exact ⟨E, inferInstance, inferInstance, Module.finite_of_finite K, p,
        (faithful_iff D L p).mpr hp⟩
    · intro E _ _ _ p hp f hf hne
      rw [vspace_eq] at hf
      obtain ⟨q, ⟨T, hT, rfl⟩, hq⟩ :=
        hdet K n D E p ((faithful_iff D L p).mp hp) f hf hne
      exact ⟨T, hT, hq⟩
  · intro h
    constructor
    · intro K _ _ _ n D
      obtain ⟨E, _, _, _, p, hp⟩ := (h K n D).1
      exact ⟨E, inferInstance, inferInstance, Module.Finite.of_finite, p,
        (faithful_iff D L p).mp hp⟩
    · intro K _ _ _ n D E _ _ _ p hp f hf hne
      let : Finite E := Module.finite_of_finite K
      rw [← vspace_eq] at hf
      obtain ⟨T, hT, ht⟩ := (h K n D).2 E p ((faithful_iff D L p).mpr hp) f hf hne
      exact ⟨hitPoint p T, ⟨T, hT, rfl⟩, ht⟩

/-- The two propositions named Theorem B are equivalent. -/
theorem theoremB_iff : Hitting.TheoremB ↔ Autarkies.TheoremB := by
  unfold Hitting.TheoremB Autarkies.TheoremB
  exact exists_congr fun L => and_congr Iff.rfl (forall_congr' fun d => fixed_order_iff d (L d))

/-- The remaining obligation for the conditional autarkies results. -/
theorem detection_iff_theoremB :
    (∃ L : ℕ → ℕ, Computable L ∧ ∀ d, DetectsAll d (L d)) ↔ Autarkies.TheoremB := by
  rw [← theoremB_iff]
  constructor
  · rintro ⟨L, hc, h⟩
    exact ⟨L, hc, fun d => ⟨faithfulCenterExists _, h d⟩⟩
  · rintro ⟨L, hc, h⟩
    exact ⟨L, hc, fun d => (h d).2⟩

#print axioms theoremB_iff
#print axioms detection_iff_theoremB

end LeanCoresBridge
