import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Rank and minors

The rank of a matrix over a field is the largest order of a nonzero minor.  We prove the two
halves (`le_rank_of_det_ne_zero`, `exists_det_ne_zero_of_rank`), deduce that two matrices with
the same vanishing pattern of minors have equal rank (`rank_eq_of_det_eq_zero_iff`, used for
Lemma 5.2, "it suffices to compare vanishing of all square subminors"), and the rank
formula for a Schur complement at a nonzero `1 × 1` pivot (used for equation (1)).
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Hitting

open Matrix

variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- A nonzero `k × k` minor forces rank at least `k`. -/
theorem le_rank_of_det_ne_zero (A : Matrix m n F) {k : ℕ} (f : Fin k → m) (g : Fin k → n)
    (h : (A.submatrix f g).det ≠ 0) : k ≤ A.rank := by
  have := rank_submatrix_le A f g
  rwa [rank_of_det_ne_zero h, Fintype.card_fin] at this

/-- A matrix of rank `r` has a nonzero `r × r` minor. -/
theorem exists_det_ne_zero_of_rank (A : Matrix m n F) :
    ∃ (f : Fin A.rank → m) (g : Fin A.rank → n), (A.submatrix f g).det ≠ 0 := by
  classical
  -- independent columns
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' F A.col
  have hκfin : Finite κ := hli.finite
  letI : Fintype κ := Fintype.ofFinite κ
  have hcardκ : Fintype.card κ = A.rank := by
    rw [rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  set A₁ : Matrix m κ F := A.submatrix id a
  have hA₁col : A₁.col = A.col ∘ a := by ext j i; rfl
  have hA₁rank : A₁.rank = Fintype.card κ := by
    rw [← rank_transpose]
    apply LinearIndependent.rank_matrix
    rw [row_transpose, hA₁col]
    exact hli
  -- independent rows of `A₁`
  obtain ⟨κ', b, -, hspan', hli'⟩ := exists_linearIndependent' F A₁.row
  have hκ'fin : Finite κ' := hli'.finite
  letI : Fintype κ' := Fintype.ofFinite κ'
  have hcardκ' : Fintype.card κ' = Fintype.card κ := by
    rw [← hA₁rank, rank_eq_finrank_span_row, ← hspan', finrank_span_eq_card hli']
  set A₂ : Matrix κ' κ F := A₁.submatrix b id
  have hli2 : LinearIndependent F A₂.row := hli'
  let eR : Fin A.rank ≃ κ' := (Fintype.equivFinOfCardEq (hcardκ'.trans hcardκ)).symm
  let eC : Fin A.rank ≃ κ := (Fintype.equivFinOfCardEq hcardκ).symm
  refine ⟨fun i => b (eR i), fun i => a (eC i), ?_⟩
  have hrow : LinearIndependent F (A.submatrix (fun i => b (eR i)) (fun i => a (eC i))).row := by
    have h3 : (A.submatrix (fun i => b (eR i)) (fun i => a (eC i))).row =
        (LinearEquiv.funCongrLeft F F eC) ∘ (A₂.row ∘ eR) := by
      ext i j; rfl
    rw [h3]
    exact (hli2.comp eR eR.injective).map' _ (LinearEquiv.ker _)
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hrow)).ne_zero

/-- Two matrices of the same shape (possibly over different fields) whose square minors vanish
simultaneously have the same rank. -/
theorem rank_eq_of_det_eq_zero_iff {F' : Type*} [Field F'] (A : Matrix m n F)
    (A' : Matrix m n F')
    (h : ∀ k (f : Fin k → m) (g : Fin k → n), (A.submatrix f g).det = 0 ↔
      (A'.submatrix f g).det = 0) : A.rank = A'.rank := by
  apply le_antisymm
  · obtain ⟨f, g, hfg⟩ := exists_det_ne_zero_of_rank A
    exact le_rank_of_det_ne_zero A' f g (fun h0 => hfg ((h _ f g).mpr h0))
  · obtain ⟨f, g, hfg⟩ := exists_det_ne_zero_of_rank A'
    exact le_rank_of_det_ne_zero A f g (fun h0 => hfg ((h _ f g).mp h0))

/-- Subadditivity of rank. -/
theorem rank_add_le' {m' n' : Type*} [Fintype n'] [DecidableEq n'] (A B : Matrix m' n' F) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [rank, rank, rank, mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- The rank of a block diagonal matrix is the sum of the ranks of its blocks. -/
theorem rank_fromBlocks_zero (A : Matrix m n F) (D : Matrix p q F) :
    (fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  apply le_antisymm
  · have hsplit : fromBlocks A 0 0 D = fromBlocks A 0 0 0 + fromBlocks 0 0 0 D := by
      simp [fromBlocks_add]
    rw [hsplit]
    refine (rank_add_le' _ _).trans (Nat.add_le_add ?_ ?_)
    · have : fromBlocks A (0 : Matrix m q F) (0 : Matrix p n F) (0 : Matrix p q F) =
          (Matrix.of fun (i : m ⊕ p) (j : m) => if i = Sum.inl j then (1 : F) else 0) * A *
            (Matrix.of fun (i : n) (j : n ⊕ q) => if j = Sum.inl i then (1 : F) else 0) := by
        ext (i | i) (j | j) <;> simp [mul_apply]
      rw [this]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    · have : fromBlocks (0 : Matrix m n F) (0 : Matrix m q F) (0 : Matrix p n F) D =
          (Matrix.of fun (i : m ⊕ p) (j : p) => if i = Sum.inr j then (1 : F) else 0) * D *
            (Matrix.of fun (i : q) (j : n ⊕ q) => if j = Sum.inr i then (1 : F) else 0) := by
        ext (i | i) (j | j) <;> simp [mul_apply]
      rw [this]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · obtain ⟨f₁, g₁, h₁⟩ := exists_det_ne_zero_of_rank A
    obtain ⟨f₂, g₂, h₂⟩ := exists_det_ne_zero_of_rank D
    let e := (finSumFinEquiv (m := A.rank) (n := D.rank)).symm
    refine le_rank_of_det_ne_zero _ (fun i => Sum.map f₁ f₂ (e i)) (fun i => Sum.map g₁ g₂ (e i)) ?_
    have : (fromBlocks A 0 0 D).submatrix (fun i => Sum.map f₁ f₂ (e i))
        (fun i => Sum.map g₁ g₂ (e i)) =
        (fromBlocks (A.submatrix f₁ g₁) 0 0 (D.submatrix f₂ g₂)).submatrix e e := by
      ext i j
      simp only [submatrix_apply]
      rcases e i with a | a <;> rcases e j with b | b <;> simp
    rw [this, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]
    exact mul_ne_zero h₁ h₂

/-- **Rank at an invertible pivot block** (Schur complement):
`rank [[A, B], [C, D]] = rank A + rank (D - C A⁻¹ B)`. -/
theorem rank_fromBlocks_of_invertible₁₁ (A : Matrix p p F) [Invertible A] (B : Matrix p n F)
    (C : Matrix m p F) (D : Matrix m n F) :
    (fromBlocks A B C D).rank = Fintype.card p + (D - C * ⅟A * B).rank := by
  rw [fromBlocks_eq_of_invertible₁₁, rank_mul_eq_left_of_isUnit_det, rank_mul_eq_right_of_isUnit_det,
    rank_fromBlocks_zero, rank_of_isUnit A (isUnit_of_invertible A)]
  · rw [det_fromBlocks_zero₁₂, det_one, det_one, mul_one]; exact isUnit_one
  · rw [det_fromBlocks_zero₂₁, det_one, det_one, mul_one]; exact isUnit_one

end Hitting
