import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic

/-!
# An auxiliary identity (Jacobi). Jacobi's complementary-minor identity in characteristic two

An alternative derivation via the inverse starts with `M = B T` and
`X = T M^{-1}` (rows of `T` indexed by pair vectors, column `i` of `T` carrying the weights of
primary row `i`). The following identity holds.

  `(∏_{i ∈ E} T_{a_i i}) det M[J^c, E^c] / det M = det M^{-1}[E, J] ∏_{i∈E} T_{a_i i}
     = det X[{a_i : i ∈ E}, J]`                                                      (Jacobi)

where `|E| = |J|`, `a_i` is a coordinate of block `i`.  The first equality is Jacobi's
complementary-minor identity, the second uses that row `a_i` of `T` is supported at column `i`;
characteristic two removes the signs.  Both are proved here over any field of characteristic
two, with minors taken in increasing order of rows and columns.

This is a separate identity. The paper uses the direct row lift in equation (B).
-/

namespace Autarkies.IdB

open Matrix Finset

variable {K : Type*} [Field K] [CharP K 2] {n : ℕ}

/-- In characteristic two, permuting rows and columns does not change the determinant. -/
lemma det_submatrix_equiv_charTwo {m : Type*} [Fintype m] [DecidableEq m] (α β : m ≃ Fin n)
    (M : Matrix (Fin n) (Fin n) K) : (M.submatrix α β).det = M.det := by
  set σ : Equiv.Perm (Fin n) := α.symm.trans β
  have h : M.submatrix α β = (M.submatrix id σ).submatrix α α := by
    ext x y; simp [σ]
  rw [h, det_submatrix_equiv_self, det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simp [hs]
  · simp [hs, CharTwo.neg_eq]

/-- Listing `S` and then its complement, both in increasing order. -/
noncomputable def splitEquiv (S : Finset (Fin n)) {q : ℕ} (hS : S.card = q) :
    Fin q ⊕ Fin (n - q) ≃ Fin n := by
  have hc : Sᶜ.card = n - q := by rw [card_compl, Fintype.card_fin, hS]
  have hq : q ≤ n := hS ▸ (card_le_univ S).trans (by simp)
  refine Equiv.ofBijective (Sum.elim (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin hc)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp; omega⟩
  rintro (x | x) (y | y) h
  · simpa using h
  · have h1 := S.orderEmbOfFin_mem hS x
    have h2 := Sᶜ.orderEmbOfFin_mem hc y
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [h] at h1; exact absurd h1 (mem_compl.1 h2)
  · have h1 := Sᶜ.orderEmbOfFin_mem hc x
    have h2 := S.orderEmbOfFin_mem hS y
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [h] at h1; exact absurd h2 (mem_compl.1 h1)
  · simpa using h

lemma splitEquiv_inl (S : Finset (Fin n)) {q : ℕ} (hS : S.card = q) (k : Fin q) :
    splitEquiv S hS (Sum.inl k) = S.orderEmbOfFin hS k := rfl

lemma splitEquiv_inr (S : Finset (Fin n)) {q : ℕ} (hS : S.card = q) (k : Fin (n - q)) :
    splitEquiv S hS (Sum.inr k) =
      Sᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hS]) k := rfl

/-- **Jacobi's complementary-minor identity** in characteristic two (first equality of (Jacobi)): `det M · det M^{-1}[E, J] = det M[J^c, E^c]` for `|E| = |J|`. -/
theorem jacobi_charTwo (M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M.det)
    (E J : Finset (Fin n)) {q : ℕ} (hE : E.card = q) (hJ : J.card = q) :
    M.det * (M⁻¹.submatrix (E.orderEmbOfFin hE) (J.orderEmbOfFin hJ)).det =
      (M.submatrix (Jᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hJ]))
        (Eᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hE]))).det := by
  set α := splitEquiv J hJ
  set β := splitEquiv E hE
  set M' := M.submatrix α β
  set N' := M⁻¹.submatrix β α
  have hMN : M' * N' = 1 := by
    rw [← submatrix_mul _ _ _ _ _ β.bijective, mul_nonsing_inv _ hM, submatrix_one_equiv]
  have hblk := hMN
  rw [← fromBlocks_toBlocks M', ← fromBlocks_toBlocks N', fromBlocks_multiply,
    ← fromBlocks_one] at hblk
  obtain ⟨h11, -, h21, -⟩ := fromBlocks_inj.1 hblk
  have key : M' * fromBlocks N'.toBlocks₁₁ 0 N'.toBlocks₂₁ 1 =
      fromBlocks 1 M'.toBlocks₁₂ 0 M'.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks M']
    rw [fromBlocks_multiply, h11, h21]
    simp
  have hdet := congrArg det key
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁] at hdet
  simp only [det_one, mul_one, one_mul] at hdet
  rw [det_submatrix_equiv_charTwo] at hdet
  exact hdet

/-- **Identity (Jacobi)**.  Let `M = B T` be invertible, where row `a` of `T` is
supported at the single column `blk a` (the primary row whose weight it carries).  Let
`|E| = |J| = q`, and let `a_k` be coordinates with `blk (a_k) = e_k`, the `k`-th element of `E`.
Then, with `X = T M^{-1}`,
`(∏_k T_{a_k e_k}) det M[J^c, E^c] / det M = det X[{a_k}, J]`. -/
theorem identity_B {P : Type*} [Fintype P] [DecidableEq P]
    (B : Matrix (Fin n) P K) (T : Matrix P (Fin n) K) (blk : P → Fin n)
    (hT : ∀ a i, i ≠ blk a → T a i = 0) (hM : IsUnit (B * T).det)
    (E J : Finset (Fin n)) {q : ℕ} (hE : E.card = q) (hJ : J.card = q)
    (a : Fin q → P) (ha : ∀ k, blk (a k) = E.orderEmbOfFin hE k) :
    (∏ k, T (a k) (E.orderEmbOfFin hE k)) *
        ((B * T).submatrix (Jᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hJ]))
          (Eᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hE]))).det / (B * T).det =
      ((T * (B * T)⁻¹).submatrix a (J.orderEmbOfFin hJ)).det := by
  set M := B * T
  have hsub : (T * M⁻¹).submatrix a (J.orderEmbOfFin hJ) =
      diagonal (fun k => T (a k) (E.orderEmbOfFin hE k)) *
        M⁻¹.submatrix (E.orderEmbOfFin hE) (J.orderEmbOfFin hJ) := by
    ext k l
    rw [diagonal_mul]
    simp only [submatrix_apply, mul_apply]
    rw [Finset.sum_eq_single (E.orderEmbOfFin hE k)]
    · intro i _ hi
      rw [hT (a k) i (by rw [ha k]; exact hi), zero_mul]
    · intro h; exact absurd (mem_univ _) h
  rw [hsub, det_mul, det_diagonal, ← jacobi_charTwo M hM E J hE hJ]
  have hne : M.det ≠ 0 := hM.ne_zero
  field_simp

/-- Non-vacuity: the hypotheses of identity (Jacobi) are met by `B = T = 1` over `F_2`. -/
example : (∏ k : Fin 1, (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0
      (({0} : Finset (Fin 2)).orderEmbOfFin rfl k)) *
      (((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) * 1).submatrix
        (({0} : Finset (Fin 2))ᶜ.orderEmbOfFin rfl) (({0} : Finset (Fin 2))ᶜ.orderEmbOfFin rfl)).det
        / ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) * 1).det =
      (((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) * ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) * 1)⁻¹).submatrix
        (fun _ : Fin 1 => (0 : Fin 2)) (({0} : Finset (Fin 2)).orderEmbOfFin rfl)).det :=
  identity_B 1 1 id (fun a i h => by simp [one_apply]; exact fun h' => h h'.symm) (by simp)
    {0} {0} rfl rfl (fun _ => 0) (fun k => (orderEmbOfFin_singleton (0 : Fin 2) k).symm)

end Autarkies.IdB
