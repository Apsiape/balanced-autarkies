import Hitting.AppendixA
import Hitting.BlockMinor

/-!
# Appendix A: direct sums and the lower bound `4d`

`Dd d` is the block-diagonal matrix with `d` copies of the four-label example `DA` on
`Fin (4 d)` (block of `i` is `i / 4`).  The point `0` preserves every generically nonzero
minor of `(Dd + diag t)⁻¹` (`faithful_Dd`), the product `Fd` of the `d` block queries lies in
`𝒱_d(Dd)` (`Fd_mem`), vanishes on the hitting set of radius `4d - 1` (`Fd_vanishes`) and is
nonzero (`Fd_ne_zero`).  Hence `DetectsAll d (4d - 1)` is false for `d ≥ 1`
(`not_detectsAll_four_mul`), and any `L` in Theorem B has `L(d) ≥ 4d`
(`TheoremB_L_ge_four_mul`): Theorem A.1, "a guarantee at every faithful point requires order at
least `4d`".
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset GF16

section General

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [LinearOrder κ] {R : Type*} [CommRing R] [CharP R 2]

/-- Minors are compatible with relabelling along an injective map. -/
lemma minor_reindex (A : Matrix ι ι R) (f : κ → ι) (hf : Function.Injective f)
    (B : Matrix κ κ R) (hB : ∀ k l, B k l = A (f k) (f l)) (I J : Finset κ) :
    minor B I J = minor A (I.map ⟨f, hf⟩) (J.map ⟨f, hf⟩) := by
  by_cases h : I.card = J.card
  · have hmap : ∀ (K : Finset κ) (n : ℕ) (hK : K.card = n),
        univ.map ⟨fun r => f (K.orderEmbOfFin hK r), hf.comp (K.orderEmbOfFin hK).injective⟩ =
          K.map ⟨f, hf⟩ := by
      intro K n hK
      ext x
      simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨_, K.orderEmbOfFin_mem hK r, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨r, hr⟩ : y ∈ Set.range (K.orderEmbOfFin hK) := by
          rw [range_orderEmbOfFin]; exact hy
        exact ⟨r, by rw [hr]⟩
    have e1 : minor B I J = (B.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h.symm)).det := by
      unfold minor; rw [dite_eq_left h.symm]
    rw [e1, ← hmap I _ rfl, ← hmap J _ h.symm, ← det_submatrix_eq_minor]
    congr 1
    ext r s
    exact hB _ _
  · rw [minor_of_card_ne B h, minor_of_card_ne A (by rwa [card_map, card_map])]

variable {K : Type*} [Field K] [CharP K 2]

/-- Faithfulness of the origin from a criterion on minors of `B(t)` and of `D`. -/
theorem faithful_zero_of_minor_shifted (D : Matrix ι ι K) (hdet : D.det ≠ 0)
    (h : ∀ R C : Finset ι, R.card = C.card → minor (shifted D) R C ≠ 0 → minor D R C ≠ 0)
    (L : ℕ) : FaithfulThrough D L 0 := by
  have h0 : D + diagonal 0 = D := by simp
  refine ⟨by rw [h0]; exact isUnit_iff_ne_zero.mpr hdet, fun I J hIJ _ hm => ?_⟩
  rw [h0]
  rw [minor_shiftedInv_ne_zero_iff D I J hIJ] at hm
  have hc : Jᶜ.card = Iᶜ.card := by rw [card_compl, card_compl, hIJ]
  have hne := h Jᶜ Iᶜ hc hm
  intro hz
  have hJ := jacobi D (isUnit_iff_ne_zero.mpr hdet) I J hIJ
  rw [hz, mul_zero] at hJ
  exact hne hJ.symm

end General

section Blocks

variable (d : ℕ)

/-- The block of a label. -/
def blkOf (i : Fin (4 * d)) : Fin d := ⟨i.val / 4, by have := i.2; omega⟩

/-- The position of a label inside its block. -/
def posOf (i : Fin (4 * d)) : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The labels of block `b`. -/
def embB (b : Fin d) (k : Fin 4) : Fin (4 * d) := ⟨4 * b.val + k.val, by omega⟩

variable {d}

lemma blkOf_embB (b : Fin d) (k : Fin 4) : blkOf d (embB d b k) = b := by
  ext; simp only [blkOf, embB]; omega

lemma posOf_embB (b : Fin d) (k : Fin 4) : posOf d (embB d b k) = k := by
  ext; simp only [posOf, embB]; omega

lemma embB_injective (b : Fin d) : Function.Injective (embB d b) := by
  intro k l h
  simp only [embB, Fin.mk.injEq] at h
  ext; omega

lemma embB_blk_pos (i : Fin (4 * d)) : embB d (blkOf d i) (posOf d i) = i := by
  ext; simp only [embB, blkOf, posOf]; omega

/-- The embedding of block `b`. -/
def embE (b : Fin d) : Fin 4 ↪ Fin (4 * d) := ⟨embB d b, embB_injective b⟩

/-- Pullback of a label set to block `b`. -/
def pullB (b : Fin d) (T : Finset (Fin (4 * d))) : Finset (Fin 4) :=
  univ.filter fun k => embB d b k ∈ T

lemma filter_blk_eq (b : Fin d) (T : Finset (Fin (4 * d))) :
    T.filter (blkOf d · = b) = (pullB b T).map (embE b) := by
  ext i
  simp only [mem_filter, mem_map, pullB, mem_univ, true_and, embE,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hi, rfl⟩
    exact ⟨posOf d i, by rw [embB_blk_pos]; exact hi, embB_blk_pos i⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨hk, blkOf_embB b k⟩

lemma card_filter_blk (b : Fin d) (T : Finset (Fin (4 * d))) :
    (T.filter (blkOf d · = b)).card = (pullB b T).card := by
  rw [filter_blk_eq, card_map]

variable (d)

/-- The block-diagonal matrix with `d` copies of `DA`. -/
def Dd : Matrix (Fin (4 * d)) (Fin (4 * d)) GF16 :=
  Matrix.of fun i j => if blkOf d i = blkOf d j then DA (posOf d i) (posOf d j) else 0

variable {d}

lemma Dd_embB (b : Fin d) (k l : Fin 4) : Dd d (embB d b k) (embB d b l) = DA k l := by
  simp [Dd, blkOf_embB, posOf_embB]

lemma Dd_blk (i j : Fin (4 * d)) (h : Dd d i j ≠ 0) : blkOf d i = blkOf d j := by
  by_contra hne
  exact h (by simp [Dd, hne])

lemma shifted_Dd_blk (i j : Fin (4 * d)) (h : shifted (Dd d) i j ≠ 0) :
    blkOf d i = blkOf d j := by
  by_contra hne
  have hij : i ≠ j := fun h' => hne (h' ▸ rfl)
  apply h
  simp [shifted, Dd, hne, hij]

lemma minor_Dd_eq (R C : Finset (Fin (4 * d)))
    (hc : ∀ b, (R.filter (blkOf d · = b)).card = (C.filter (blkOf d · = b)).card) :
    minor (Dd d) R C = ∏ b, minor DA (pullB b R) (pullB b C) := by
  rw [minor_blocks (Dd d) (blkOf d) Dd_blk univ R C (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) (fun b _ => hc b)]
  apply prod_congr rfl
  intro b _
  rw [filter_blk_eq, filter_blk_eq]
  exact (minor_reindex (Dd d) (embB d b) (embB_injective b) DA
    (fun k l => (Dd_embB b k l).symm) _ _).symm

lemma minor_Dd_ne_zero (R C : Finset (Fin (4 * d)))
    (hc : ∀ b, (R.filter (blkOf d · = b)).card = (C.filter (blkOf d · = b)).card) :
    minor (Dd d) R C ≠ 0 := by
  rw [minor_Dd_eq R C hc, prod_ne_zero_iff]
  intro b _
  apply minors_DA_ne_zero
  rw [← card_filter_blk, ← card_filter_blk]
  exact hc b

/-- The origin is faithful through every order for `Dd`. -/
theorem faithful_Dd (L : ℕ) : FaithfulThrough (Dd d) L 0 := by
  apply faithful_zero_of_minor_shifted
  · rw [← minor_univ]
    exact minor_Dd_ne_zero _ _ fun b => rfl
  · intro R C _ hm
    apply minor_Dd_ne_zero
    intro b
    by_contra hne
    apply hm
    exact minor_eq_zero_of_filter_card_ne (shifted (Dd d)) (blkOf d · = b)
      (fun i j h => by rw [shifted_Dd_blk i j h]) _ R C rfl hne

end Blocks

end Hitting
