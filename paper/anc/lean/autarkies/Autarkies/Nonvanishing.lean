import Autarkies.LiftMain
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Nonvanishing of the homogenized polynomial

"Set the chosen tree weights to one.  This preserves nonidentity of `P_*` because each monomial
uses one coordinate per primary block."  We prove the corresponding statement for the
homogenized polynomial `G_c`: if the block has a model, then `G_c ≠ 0` for some choice `c` of
one pair per surplus row.  The proof evaluates `G_c` over the field `F(s)` of rational functions,
at a point where blocks whose chosen pair is the tree pair get the weights
`s^{-n}(1, s, …, s)`, and lets `s → 0` inside `F[s]`.
-/

namespace Autarkies

open Finset MvPolynomial

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]
variable {F : Type*} [Field F] [CharP F 2]

namespace Block

variable {R : Rows ι V} (β : Block R)

lemma aeval_blockPoly {A : Type*} [CommRing A] [Algebra F A] (w : ι × Finset V → A) :
    aeval w (blockPoly F β) = ∑ S ∈ β.bits.powerset, ∏ i ∈ β.rows, ∑ e ∈ pairs R i,
      w (i, e) * algebraMap F A (castZ2 F (pairDis R i e (ind S))) := by
  simp [blockPoly, hfac, map_sum, map_prod, aeval_X]

lemma aeval_blockPoly_congr {A : Type*} [CommRing A] [Algebra F A] {w1 w2 : ι × Finset V → A}
    (h : ∀ i ∈ β.rows, ∀ e ∈ pairs R i, w1 (i, e) = w2 (i, e)) :
    aeval w1 (blockPoly F β) = aeval w2 (blockPoly F β) := by
  rw [aeval_blockPoly, aeval_blockPoly]
  exact sum_congr rfl fun S _ => prod_congr rfl fun i hi => sum_congr rfl fun e he => by
    rw [h i hi e he]

/-- `P` is homogeneous of degree one in the weights of every row. -/
lemma aeval_blockPoly_smul {A : Type*} [CommRing A] [Algebra F A] (μ : ι → A)
    (w : ι × Finset V → A) :
    aeval (fun p => μ p.1 * w p) (blockPoly F β) = (∏ i ∈ β.rows, μ i) * aeval w (blockPoly F β) := by
  rw [aeval_blockPoly, aeval_blockPoly, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by ring

/-- **Nonvanishing**: if the block has a model, some choice `c` of one pair per surplus
row gives a nonzero homogenized polynomial `G_c`. -/
theorem exists_Gc_ne_zero (h : β.HasModel) :
    ∃ c : ι → Finset V, (∀ j ∈ β.surp, c j ∈ pairs R j) ∧ β.Gc F c ≠ 0 := by
  classical
  obtain ⟨ch, hch, h1⟩ := exists_good_choice β h
  refine ⟨ch, fun j hj => hch j (β.surp_sub_rows hj), ?_⟩
  let L := FractionRing (Polynomial F)
  let s : L := algebraMap (Polynomial F) L Polynomial.X
  have hs : s ≠ 0 := by
    intro h0
    have := IsFractionRing.injective (Polynomial F) L (h0.trans (map_zero _).symm)
    exact Polynomial.X_ne_zero this
  -- the evaluation point
  let q : Fin β.nw → L := fun a =>
    if ch (β.blk a) = β.tree (β.blk a) then s⁻¹ else if β.pr a = ch (β.blk a) then 0 else 1
  let μ : ι → L := fun i => if i ∈ β.prim ∧ ch i = β.tree i then s⁻¹ ^ (β.Nb i).card else 1
  let w'' : ι × Finset V → Polynomial F := fun p =>
    if p.1 ∈ β.prim ∧ ch p.1 = β.tree p.1 then (if p.2 = β.tree p.1 then 1 else Polynomial.X)
    else if p.2 = ch p.1 then 1 else 0
  have hW : ∀ i ∈ β.rows, ∀ e ∈ pairs R i,
      aeval q (β.hweight F ch (i, e)) = μ i * algebraMap (Polynomial F) L (w'' (i, e)) := by
    intro i hi e he
    by_cases hsu : i ∈ β.surp
    · have hnp : i ∉ β.prim := fun hp => disjoint_left.1 β.disj hp hsu
      simp only [hweight, hsu, ite_true, μ, w'', hnp, false_and, ite_false, one_mul]
      split_ifs <;> simp
    have hip : i ∈ β.prim := by
      rcases mem_union.1 hi with h | h
      · exact h
      · exact absurd h hsu
    simp only [hweight, hsu, ite_false, map_prod]
    by_cases ht : ch i = β.tree i
    · simp only [μ, w'', hip, ht, true_and, ite_true]
      have hqa : ∀ a ∈ β.Nb i, q a = s⁻¹ := fun a ha => by
        simp [q, β.mem_Nb.1 ha, ht]
      by_cases het : e = β.tree i
      · subst het
        rw [prod_congr rfl fun a ha => by
          rw [ite_eq_right_iff.2 (fun h => absurd h (by rw [← β.mem_Nb.1 ha]; exact β.pr_ne a)),
            aeval_X, hqa a ha]]
        simp
      · obtain ⟨a0, ha0, hpa0⟩ := β.exists_idx hip he het
        have ha0N : a0 ∈ β.Nb i := β.mem_Nb.2 ha0
        rw [← prod_erase_mul _ _ ha0N, if_pos hpa0, map_one, mul_one]
        rw [prod_congr rfl fun a ha => by
          rw [ite_eq_right_iff.2 (fun h => absurd (β.pr_injOn i (mem_of_mem_erase ha) ha0N
            (h.trans hpa0.symm)) (ne_of_mem_erase ha)), aeval_X, hqa a (mem_of_mem_erase ha)]]
        rw [if_neg het, prod_const, card_erase_of_mem ha0N]
        have hn : 1 ≤ (β.Nb i).card := card_pos.2 ⟨a0, ha0N⟩
        simp only [s] at *
        rw [show (β.Nb i).card = (β.Nb i).card - 1 + 1 by omega, pow_succ, mul_assoc,
          inv_mul_cancel₀ hs, mul_one]
        simp
    · simp only [μ, w'', hip, ht, false_and, and_false, ite_false, one_mul]
      have hct : ch i ∈ pairs R i := hch i hi
      obtain ⟨a1, ha1, hpa1⟩ := β.exists_idx hip hct ht
      have ha1N : a1 ∈ β.Nb i := β.mem_Nb.2 ha1
      have hqa : ∀ a ∈ β.Nb i, q a = if β.pr a = ch i then 0 else 1 := fun a ha => by
        simp [q, β.mem_Nb.1 ha, ht]
      by_cases hec : e = ch i
      · rw [if_pos hec, map_one]
        refine prod_eq_one fun a ha => ?_
        by_cases hpa : β.pr a = e
        · simp [hpa]
        · simp only [hpa, ite_false, aeval_X, hqa a ha]
          rw [← hec]; simp [hpa]
      · rw [if_neg hec, map_zero]
        refine prod_eq_zero ha1N ?_
        have : β.pr a1 ≠ e := fun h => hec (h.symm.trans hpa1)
        rw [if_neg this, aeval_X, hqa a1 ha1N, if_pos hpa1]
  intro h0
  have hq : aeval q (β.Gc F ch) = 0 := by rw [h0, map_zero]
  rw [Gc, aeval_bind₁, aeval_blockPoly_congr β
    (w2 := fun p => μ p.1 * algebraMap (Polynomial F) L (w'' p))
    (fun i hi e he => hW i hi e he), aeval_blockPoly_smul] at hq
  have hμ : ∏ i ∈ β.rows, μ i ≠ 0 := by
    refine prod_ne_zero_iff.2 fun i _ => ?_
    simp only [μ]
    split_ifs
    · exact pow_ne_zero _ (inv_ne_zero hs)
    · exact one_ne_zero
  have hw : aeval (fun p => algebraMap (Polynomial F) L (w'' p)) (blockPoly F β) ≠ 0 := by
    have e1 : aeval (fun p => algebraMap (Polynomial F) L (w'' p)) (blockPoly F β) =
        algebraMap (Polynomial F) L (aeval w'' (blockPoly F β)) :=
      (comp_aeval_apply w'' (IsScalarTower.toAlgHom F (Polynomial F) L) _).symm
    rw [e1]
    intro hz
    have hz' := IsFractionRing.injective (Polynomial F) L (hz.trans (map_zero _).symm)
    have h0' := congrArg (Polynomial.aeval (0 : F)) hz'
    rw [comp_aeval_apply, map_zero] at h0'
    rw [aeval_blockPoly_congr β (w2 := fun p => if p.2 = ch p.1 then (1 : F) else 0)
      (fun i hi e he => by
        simp only [w'']
        split_ifs with h1 h2 h3 h3 h2 <;> simp_all)] at h0'
    change eval (fun p : ι × Finset V => if p.2 = ch p.1 then (1 : F) else 0)
      (blockPoly F β) = 0 at h0'
    rw [eval_choice F β ch hch, h1, map_one] at h0'
    exact one_ne_zero h0'
  exact mul_ne_zero hμ hw hq

end Block

end Autarkies
