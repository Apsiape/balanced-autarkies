import Hitting.Lemma53Final
import Hitting.Lemma52Eq1

/-!
# Section 5 assembled

`section5_summary`: if a nonzero `f ∈ 𝒱_d(D)` vanishes on the hitting set `𝓗_D(p)` of radius `L`
around a point `p` faithful through order `L`, then there is a set `H` of more than `L` labels
such that, with `M = B(p)⁻¹[H,H]` and `Z = (M + diag w)⁻¹` over `K(w)`:
* `1 ∈ 𝒱_d(M)` (Section 5.1);
* equation (1) holds for all disjoint `I, J ⊆ H` with `#I ≤ L` and `i ∈ H ∖ (I ∪ J)`
  (Section 5.2);
* for every `b` with `Σ_{j ≤ d} C(b,j)² < 2^b` and every `b`-set `S ⊆ H`, equation (2) has a
  solution `K` supported on `S × S` (Lemma 5.3).
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {K : Type*} [Field K]

/-- Lemma 5.3 starting from `1 ∈ 𝒱_d(M)`. -/
theorem lemma_5_3_of_one_mem [CharP K 2] {H : Type*} [Fintype H] [DecidableEq H] [LinearOrder H]
    (M : Matrix H H K) (d b : ℕ) (hb : ∑ j ∈ range (d + 1), b.choose j ^ 2 < 2 ^ b)
    (h1 : (1 : MvPolynomial H K) ∈ Vspace d M) (S : Finset H) (hS : S.card = b) :
    ∃ i ∈ S, ∃ Km : Matrix H H (FractionRing (MvPolynomial H K)),
      (∀ x y, Km x y ≠ 0 → x ∈ S ∧ y ∈ S) ∧ Km i i = 1 ∧
      (∀ j, (Zw M * Km) j j = 0) ∧ (∀ j, (Km * Zw M) j j = 0) ∧
      (∀ l, (Zw M * Km * Zw M) l l = 0) :=
  lemma_5_3 M S d b hb hS (top_monomial_mem_Vspace M d h1 S)

/-- **Section 5 summary**. -/
theorem section5_summary [CharP K 2] (D : Matrix ι ι K) (p : ι → K) (d L : ℕ)
    (hfaith : FaithfulThrough D L p) (f : MvPolynomial ι K) (hf : f ∈ Vspace d D)
    (hf0 : f ≠ 0) (hvan : ∀ q ∈ hittingSet p L, eval q f = 0) :
    ∃ H : Finset ι, L < H.card ∧
      (1 : MvPolynomial H K) ∈ Vspace d (Mmat D p H) ∧
      (∀ (I J : Finset H), Disjoint I J → I.card ≤ L → ∀ i : H, i ∉ I → i ∉ J →
        ((Zmat D p H).submatrix (Subtype.val : ↥(insert i I) → H)
          (Subtype.val : ↥(insert i J) → H)).rank =
        1 + ((Zmat D p H).submatrix (Subtype.val : I → H) (Subtype.val : J → H)).rank) ∧
      (∀ b : ℕ, ∑ j ∈ range (d + 1), b.choose j ^ 2 < 2 ^ b → ∀ S : Finset H, S.card = b →
        ∃ i ∈ S, ∃ Km : Matrix H H (FractionRing (MvPolynomial H K)),
          (∀ x y, Km x y ≠ 0 → x ∈ S ∧ y ∈ S) ∧ Km i i = 1 ∧
          (∀ j, (Zmat D p H * Km) j j = 0) ∧ (∀ j, (Km * Zmat D p H) j j = 0) ∧
          (∀ l, (Zmat D p H * Km * Zmat D p H) l l = 0)) := by
  obtain ⟨H, hHL, h1⟩ := one_mem_Vspace_of_failed_test D p hfaith.1 d L f hf hf0 hvan
  refine ⟨H, hHL, h1, fun I J hdisj hI i hiI hiJ => eq_1 D p L H hfaith I J hdisj hI i hiI hiJ,
    fun b hb S hS => lemma_5_3_of_one_mem (Mmat D p H) d b hb h1 S hS⟩

end Hitting
