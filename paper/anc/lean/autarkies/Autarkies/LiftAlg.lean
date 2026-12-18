import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two algebraic identities behind the lift (Section 3.2)

* `row_lift`: for a primary row with tree weight `∏_{a ∈ N} t_a` and non-tree weights
  `∏_{a' ∈ N \ {a}} t_{a'}` (the homogenized weights `(1, t_a^{-1})·∏ t`), the affine factor
  `(∏ t) b + ∑_a (∏_{N \ a} t) λ_a` equals a cube sum over fresh bits `z_a` of the product of
  `t_a z_a + λ_a` and the parity factor `b + |N| + |z|`.  This is equation (B) in Section 3.2.
* `prod_sum_powerset_disjoint`: a product over blocks of sums over subsets of disjoint sets is a
  sum over subsets of their union.
-/

namespace Autarkies

open Finset

section RowLift

variable {R : Type*} [CommRing R] [CharP R 2] {α : Type*} [DecidableEq α]

/-- **The row lift.**  In characteristic two, for every `b`,
`(∏_{a∈N} t_a) b + ∑_{a∈N} (∏_{a'∈N∖a} t_{a'}) λ_a =
  ∑_{Z ⊆ N} ∏_{a∈N} (a ∈ Z ? t_a + λ_a : λ_a) · (b + |N| + |Z|)`. -/
theorem row_lift (t lam : α → R) (N : Finset α) : ∀ b : R,
    (∏ a ∈ N, t a) * b + ∑ a ∈ N, (∏ a' ∈ N.erase a, t a') * lam a =
      ∑ Z ∈ N.powerset, (∏ a ∈ N, if a ∈ Z then t a + lam a else lam a) *
        (b + N.card + Z.card) := by
  have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  induction N using Finset.induction_on with
  | empty => intro b; simp
  | insert a0 N ha0 ih =>
    intro b
    -- left side
    have hL : (∏ a ∈ insert a0 N, t a) * b +
        ∑ a ∈ insert a0 N, (∏ a' ∈ (insert a0 N).erase a, t a') * lam a =
        t a0 * ((∏ a ∈ N, t a) * b + ∑ a ∈ N, (∏ a' ∈ N.erase a, t a') * lam a) +
          (∏ a ∈ N, t a) * lam a0 := by
      rw [prod_insert ha0, sum_insert ha0, erase_insert ha0, mul_add, mul_sum]
      have : ∀ a ∈ N, (∏ a' ∈ (insert a0 N).erase a, t a') * lam a =
          t a0 * ((∏ a' ∈ N.erase a, t a') * lam a) := by
        intro a ha
        have hne : a ≠ a0 := fun h => ha0 (h ▸ ha)
        rw [erase_insert_of_ne (Ne.symm hne), prod_insert (fun h => ha0 (mem_of_mem_erase h))]; ring
      rw [sum_congr rfl this]; ring
    -- right side
    have hR : ∀ c : R, ∑ Z ∈ (insert a0 N).powerset,
        (∏ a ∈ insert a0 N, if a ∈ Z then t a + lam a else lam a) *
          (c + (insert a0 N).card + Z.card) =
        lam a0 * ∑ Z ∈ N.powerset, (∏ a ∈ N, if a ∈ Z then t a + lam a else lam a) *
            ((c + 1) + N.card + Z.card) +
          (t a0 + lam a0) * ∑ Z ∈ N.powerset,
            (∏ a ∈ N, if a ∈ Z then t a + lam a else lam a) * (c + N.card + Z.card) := by
      intro c
      rw [sum_powerset_insert ha0, mul_sum, mul_sum, card_insert_of_notMem ha0]
      congr 1
      · refine sum_congr rfl fun Z hZ => ?_
        have hZ0 : a0 ∉ Z := fun h => ha0 (mem_powerset.1 hZ h)
        rw [prod_insert ha0]; simp only [hZ0, ite_false]; push_cast; ring
      · refine sum_congr rfl fun Z hZ => ?_
        have hZ0 : a0 ∉ Z := fun h => ha0 (mem_powerset.1 hZ h)
        rw [prod_insert ha0, card_insert_of_notMem hZ0]; simp only [mem_insert_self, ite_true]
        have : ∏ a ∈ N, (if a ∈ insert a0 Z then t a + lam a else lam a) =
            ∏ a ∈ N, (if a ∈ Z then t a + lam a else lam a) := by
          refine prod_congr rfl fun a ha => ?_
          have hne : a ≠ a0 := fun h => ha0 (h ▸ ha)
          simp [mem_insert, hne]
        rw [this]; push_cast
        linear_combination (t a0 + lam a0) * (∏ a ∈ N, if a ∈ Z then t a + lam a else lam a) * h2
    rw [hL, hR, ← ih, ← ih]
    linear_combination (-(lam a0 * ((∏ a ∈ N, t a) * b +
      ∑ a ∈ N, (∏ a' ∈ N.erase a, t a') * lam a))) * h2

end RowLift

section Decomp

variable {ι α M : Type*} [DecidableEq α] [CommSemiring M]

/-- A product over blocks `i ∈ P` of sums over the subsets of pairwise disjoint sets `N i` is the
sum over subsets `Z` of their union of the products of the block terms at `Z ∩ N i`. -/
theorem prod_sum_powerset_disjoint [DecidableEq ι] (N : ι → Finset α) (F : ι → Finset α → M) :
    ∀ P : Finset ι, (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (N i) (N j)) →
      ∏ i ∈ P, ∑ Z ∈ (N i).powerset, F i Z =
        ∑ Z ∈ (P.biUnion N).powerset, ∏ i ∈ P, F i (Z ∩ N i) := by
  intro P
  induction P using Finset.induction_on with
  | empty => intro _; simp
  | insert i0 P hi0 ih =>
    intro hdisj
    have hdisjP : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (N i) (N j) := fun i hi j hj h =>
      hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) h
    have hd0 : ∀ i ∈ P, Disjoint (N i0) (N i) := fun i hi =>
      hdisj i0 (mem_insert_self _ _) i (mem_insert_of_mem hi) (fun h => hi0 (h ▸ hi))
    have hdU : Disjoint (N i0) (P.biUnion N) := by
      rw [disjoint_biUnion_right]; exact hd0
    rw [prod_insert hi0, ih hdisjP, biUnion_insert, sum_mul_sum, ← sum_product']
    symm
    refine sum_nbij' (fun Z => (Z ∩ N i0, Z ∩ P.biUnion N)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro Z hZ
      simp only [mem_product, mem_powerset]
      exact ⟨inter_subset_right, inter_subset_right⟩
    · intro p hp
      simp only [mem_product, mem_powerset] at hp
      simp only [mem_powerset]
      exact union_subset_union hp.1 hp.2
    · intro Z hZ
      simp only [mem_powerset] at hZ
      simp only
      rw [← inter_union_distrib_left, inter_eq_left.2 hZ]
    · intro p hp
      simp only [mem_product, mem_powerset] at hp
      have h1 : (p.1 ∪ p.2) ∩ N i0 = p.1 := by
        rw [union_inter_distrib_right, inter_eq_left.2 hp.1,
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hp.2 hdU.symm), union_empty]
      have h2 : (p.1 ∪ p.2) ∩ P.biUnion N = p.2 := by
        rw [union_inter_distrib_right, inter_eq_left.2 hp.2,
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hp.1 hdU), empty_union]
      simp only [h1, h2]
    · intro Z hZ
      rw [prod_insert hi0]
      simp only
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [inter_assoc, inter_eq_right.2 (subset_biUnion_of_mem N hi)]

end Decomp

end Autarkies
