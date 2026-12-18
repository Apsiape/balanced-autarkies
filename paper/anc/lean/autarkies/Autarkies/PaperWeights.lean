import Autarkies.BlockTest

/-!
# An alternative choice of weights

The reciprocal variant evaluates `P_0` (tree weights one) at the non-tree weights `u_j = (p_j + 𝟙_{T'})^{-1}`,
with `p` avoiding `0` and `1`.  Our test evaluates `P` at the homogenized weights `W_c(q)`,
`q = p + 𝟙_T`.  When all coordinates of `q` are nonzero the two values differ by the nonzero
factor `∏_j q_j` (`hweightAt_eq_scaled`), so the two tests accept exactly the same blocks.
-/

namespace Autarkies

open Finset MvPolynomial

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

namespace Block

variable {R : Rows ι V} (β : Block R)

/-- The reciprocal weights: weight one on the chosen surplus pairs and on the
tree pairs, `u_a = q_a^{-1}` on the non-tree pair `a`. -/
noncomputable def paperWeights {E : Type*} [Field E] (c : ι → Finset V) (q : Fin β.nw → E) :
    ι × Finset V → E := fun p =>
  if p.1 ∈ β.surp then (if p.2 = c p.1 then 1 else 0)
  else if p.2 = β.tree p.1 then 1
  else ∏ a ∈ β.Nb p.1, (if β.pr a = p.2 then (q a)⁻¹ else 1)

/-- At points with nonzero coordinates, the homogenized test value is `∏_j q_j` times the value
of `P_0` at `u = q^{-1}`. -/
theorem hweightAt_eq_scaled {E : Type*} [Field E] [Algebra (ZMod 2) E] (c : ι → Finset V)
    (q : Fin β.nw → E) (hq : ∀ a, q a ≠ 0) :
    aeval (β.hweightAt c q) (blockPoly (ZMod 2) β) =
      (∏ a, q a) * aeval (β.paperWeights c q) (blockPoly (ZMod 2) β) := by
  let μ : ι → E := fun i => if i ∈ β.prim then ∏ a ∈ β.Nb i, q a else 1
  have hw : ∀ i ∈ β.rows, ∀ e ∈ pairs R i,
      β.hweightAt c q (i, e) = μ i * β.paperWeights c q (i, e) := by
    intro i hi e he
    simp only [hweightAt, hweight, paperWeights, μ]
    by_cases hsu : i ∈ β.surp
    · have hnp : i ∉ β.prim := fun hp => disjoint_left.1 β.disj hp hsu
      simp only [hsu, ite_true, hnp, ite_false, one_mul]
      split_ifs <;> simp
    · have hip : i ∈ β.prim := by
        rcases mem_union.1 hi with h | h
        · exact h
        · exact absurd h hsu
      simp only [hsu, ite_false, hip, ite_true, map_prod]
      by_cases het : e = β.tree i
      · subst het
        rw [if_pos rfl, mul_one]
        refine prod_congr rfl fun a ha => ?_
        rw [if_neg (by rw [← β.mem_Nb.1 ha]; exact β.pr_ne a), aeval_X]
      · rw [if_neg het]
        obtain ⟨a0, ha0, hpa0⟩ := β.exists_idx hip he het
        have ha0N : a0 ∈ β.Nb i := β.mem_Nb.2 ha0
        rw [← prod_erase_mul _ _ ha0N, ← prod_erase_mul _ _ ha0N, ← prod_erase_mul _ _ ha0N]
        rw [if_pos hpa0, if_pos hpa0, map_one, mul_one]
        have h1 : ∏ a ∈ (β.Nb i).erase a0,
            aeval q (if β.pr a = e then (1 : MvPolynomial (Fin β.nw) (ZMod 2)) else X a) =
            ∏ a ∈ (β.Nb i).erase a0, q a := prod_congr rfl fun a ha => by
          rw [if_neg (fun h => ne_of_mem_erase ha (β.pr_injOn i (mem_of_mem_erase ha) ha0N
            (h.trans hpa0.symm))), aeval_X]
        have h2 : ∏ a ∈ (β.Nb i).erase a0, (if β.pr a = e then (q a)⁻¹ else 1) = 1 :=
          prod_eq_one fun a ha => by
            rw [if_neg (fun h => ne_of_mem_erase ha (β.pr_injOn i (mem_of_mem_erase ha) ha0N
              (h.trans hpa0.symm)))]
        rw [h1, h2, one_mul, mul_assoc, mul_inv_cancel₀ (hq a0), mul_one]
  rw [aeval_blockPoly_congr β (w2 := fun p => μ p.1 * β.paperWeights c q p)
    (fun i hi e he => hw i hi e he), aeval_blockPoly_smul]
  congr 1
  rw [Block.rows, prod_union β.disj]
  have hs : ∏ i ∈ β.surp, μ i = 1 := prod_eq_one fun i hi => by
    have : i ∉ β.prim := fun hp => disjoint_left.1 β.disj hp hi
    simp [μ, this]
  rw [hs, mul_one, prod_congr rfl (fun i hi => (by simp [μ, hi] : μ i = ∏ a ∈ β.Nb i, q a)),
    ← prod_biUnion (fun i hi j hj hij => β.Nb_disjoint i hi j hj hij), β.biUnion_Nb]

end Block

end Autarkies
