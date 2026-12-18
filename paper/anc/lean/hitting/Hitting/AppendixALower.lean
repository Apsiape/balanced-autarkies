import Hitting.AppendixADirect

/-!
# Appendix A: the lower bound `4d`, the query side

The product `Fd = ∏_b f_b` of the `d` block queries lies in `𝒱_d(Dd)`: each term of the expanded
product is a product of block minors with at most one row and one column deleted per block, which
is a complementary minor of `B(t)` with at most `d` deletions (`Fd_mem`, via `minor_blocks`).
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset GF16

/-- Row sets of the generators used in `fA`. -/
def rowsA : Option (Fin 4 × Fin 4) → Finset (Fin 4)
  | none => univ
  | some ij => {ij.1}ᶜ

/-- Column sets of the generators used in `fA`. -/
def colsA : Option (Fin 4 × Fin 4) → Finset (Fin 4)
  | none => univ
  | some ij => {ij.2}ᶜ

/-- Coefficients of the generators used in `fA`. -/
def coefA : Option (Fin 4 × Fin 4) → GF16
  | none => cA
  | some ij => CA ij.1 ij.2

lemma fA_eq_sum : fA = ∑ g : Option (Fin 4 × Fin 4),
    C (coefA g) * minor (shifted DA) (rowsA g) (colsA g) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]; rfl

lemma card_rowsA (g : Option (Fin 4 × Fin 4)) :
    (rowsA g).card = (colsA g).card ∧ 3 ≤ (rowsA g).card := by
  cases g with
  | none => simp [rowsA, colsA]
  | some ij => simp [rowsA, colsA, card_compl]

variable {d : ℕ}

lemma rename_minor_shifted (b : Fin d) (R C : Finset (Fin 4)) :
    rename (embB d b) (minor (shifted DA) R C) =
      minor (shifted (Dd d)) (R.map (embE b)) (C.map (embE b)) := by
  rw [show rename (embB d b) (minor (shifted DA) R C) =
      minor ((shifted DA).map (rename (embB d b))) R C from
    (minor_map (rename (embB d b)).toRingHom (shifted DA) R C).symm]
  apply minor_reindex (shifted (Dd d)) (embB d b) (embB_injective b)
  intro k l
  simp only [shifted, Matrix.map_apply, Matrix.add_apply, diagonal_apply, map_add, rename_C,
    Dd_embB, (embB_injective b).eq_iff]
  split_ifs <;> simp [rename_X]

/-- The union of the block row sets chosen by `G`. -/
def RowsG (G : Fin d → Option (Fin 4 × Fin 4)) : Finset (Fin (4 * d)) :=
  univ.biUnion fun b => (rowsA (G b)).map (embE b)

/-- The union of the block column sets chosen by `G`. -/
def ColsG (G : Fin d → Option (Fin 4 × Fin 4)) : Finset (Fin (4 * d)) :=
  univ.biUnion fun b => (colsA (G b)).map (embE b)

lemma filter_biUnion_blk (F : Fin d → Finset (Fin 4)) (b : Fin d) :
    (univ.biUnion fun b' => (F b').map (embE b')).filter (blkOf d · = b) = (F b).map (embE b) := by
  ext i
  simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_map, embE,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨b', k, hk, rfl⟩, hb⟩
    rw [blkOf_embB] at hb
    subst hb
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨b, k, hk, rfl⟩, blkOf_embB b k⟩

lemma card_biUnion_blk (F : Fin d → Finset (Fin 4)) :
    (univ.biUnion fun b' => (F b').map (embE b')).card = ∑ b, (F b).card := by
  rw [card_eq_sum_card_fiberwise (f := blkOf d) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro b _
  rw [filter_biUnion_blk, card_map]

lemma prod_minor_eq (G : Fin d → Option (Fin 4 × Fin 4)) :
    ∏ b, minor (shifted (Dd d)) ((rowsA (G b)).map (embE b)) ((colsA (G b)).map (embE b)) =
      minor (shifted (Dd d)) (RowsG G) (ColsG G) := by
  rw [minor_blocks (shifted (Dd d)) (blkOf d) shifted_Dd_blk univ (RowsG G) (ColsG G)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun b _ => ?_)]
  · apply prod_congr rfl
    intro b _
    rw [RowsG, ColsG, filter_biUnion_blk, filter_biUnion_blk]
  · rw [RowsG, ColsG, filter_biUnion_blk, filter_biUnion_blk, card_map, card_map]
    exact (card_rowsA (G b)).1

lemma minor_RowsG_mem (G : Fin d → Option (Fin 4 × Fin 4)) :
    minor (shifted (Dd d)) (RowsG G) (ColsG G) ∈ Vspace d (Dd d) := by
  apply Submodule.subset_span
  have h1 : (RowsG G).card = ∑ b, (rowsA (G b)).card := card_biUnion_blk _
  have h2 : (ColsG G).card = ∑ b, (colsA (G b)).card := card_biUnion_blk _
  have h3 : 3 * d ≤ ∑ b, (rowsA (G b)).card := by
    calc 3 * d = ∑ _b : Fin d, 3 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun b _ => (card_rowsA (G b)).2
  refine ⟨RowsG G, ColsG G, ?_, ?_, rfl⟩
  · rw [h1, h2]; exact sum_congr rfl fun b _ => (card_rowsA (G b)).1
  · rw [card_compl, Fintype.card_fin]
    omega

/-- The product of the block queries. -/
noncomputable def Fd (d : ℕ) : MvPolynomial (Fin (4 * d)) GF16 :=
  ∏ b : Fin d, rename (embB d b) fA

/-- `Fd ∈ 𝒱_d(Dd)`. -/
theorem Fd_mem : Fd d ∈ Vspace d (Dd d) := by
  unfold Fd
  simp_rw [fA_eq_sum, map_sum, map_mul, rename_C, rename_minor_shifted]
  rw [prod_univ_sum]
  apply sum_mem
  intro G _
  rw [prod_mul_distrib, ← map_prod, prod_minor_eq, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (minor_RowsG_mem G)

lemma eval_Fd (T : Finset (Fin (4 * d))) :
    eval (fun i => if i ∈ T then (1 : GF16) else 0) (Fd d) = ∏ b, fAval (pullB b T) := by
  unfold Fd
  rw [map_prod]
  apply prod_congr rfl
  intro b _
  rw [eval_rename, ← eval_fA]
  congr 2
  funext k
  simp [pullB]

/-- `Fd` vanishes on the hitting set of radius `4d - 1` around the origin. -/
theorem Fd_vanishes (hd : 1 ≤ d) (q : Fin (4 * d) → GF16)
    (hq : q ∈ hittingSet (0 : Fin (4 * d) → GF16) (4 * d - 1)) : eval q (Fd d) = 0 := by
  obtain ⟨T, hT, rfl⟩ := hq
  rw [zero_add, eval_Fd]
  obtain ⟨b, hb⟩ : ∃ b : Fin d, (pullB b T).card ≤ 3 := by
    by_contra hcon
    push Not at hcon
    have hsum : T.card = ∑ b, (pullB b T).card := by
      rw [card_eq_sum_card_fiberwise (f := blkOf d) (t := univ) (fun _ _ => mem_univ _)]
      exact sum_congr rfl fun b _ => card_filter_blk b T
    have : 4 * d ≤ ∑ b, (pullB b T).card := by
      calc 4 * d = ∑ _b : Fin d, 4 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun b _ => hcon b
    omega
  exact prod_eq_zero (mem_univ b) (fAval_small _ hb)

theorem Fd_ne_zero : Fd d ≠ 0 := by
  intro h
  have := eval_Fd (d := d) univ
  rw [h, map_zero] at this
  have hu : ∀ b : Fin d, pullB b (univ : Finset (Fin (4 * d))) = univ := by
    intro b; ext k; simp [pullB]
  simp only [hu, fAval_univ, prod_const, card_univ, Fintype.card_fin] at this
  exact pow_ne_zero _ (by decide : g 10 ≠ 0) this.symm

/-- **Lower bound `4d`** (Theorem A.1): for `d ≥ 1`, derivatives
through order `4d - 1` do not suffice at every faithful point. -/
theorem not_detectsAll_four_mul (d : ℕ) (hd : 1 ≤ d) : ¬ DetectsAll d (4 * d - 1) := by
  intro h
  have hD : (Dd d).map (algebraMap GF16 GF16) = Dd d := by ext i j; rfl
  have hfaith : FaithfulThrough ((Dd d).map (algebraMap GF16 GF16)) (4 * d - 1) 0 := by
    rw [hD]; exact faithful_Dd _
  obtain ⟨q, hq, hval⟩ := h GF16 (4 * d) (Dd d) GF16 0 hfaith (Fd d) Fd_mem Fd_ne_zero
  exact hval (Fd_vanishes hd q hq)

/-- Any `L` witnessing the hitting property of Theorem B has `L(d) ≥ 4d` for `d ≥ 1`. -/
theorem TheoremB_L_ge_four_mul (L : ℕ → ℕ) (hL : ∀ d, DetectsAll d (L d)) (d : ℕ)
    (hd : 1 ≤ d) : 4 * d ≤ L d := by
  by_contra h
  push Not at h
  exact not_detectsAll_four_mul d hd ((hL d).mono (by omega))

end Hitting

namespace Hitting

/-- **Theorem A.1, sufficiency part**, stated only: in characteristic two,
for `d = 1`, derivatives through order four suffice at every point preserving the nonzero inverse
minors of orders one and two. -/
def TheoremA1Sufficiency : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (n : ℕ) (D : Matrix (Fin n) (Fin n) K)
    (K' : Type) [Field K'] [Algebra K K'] [FiniteDimensional K K'] (p : Fin n → K'),
    FaithfulThrough (D.map (algebraMap K K')) 2 p →
      ∀ f ∈ Vspace 1 D, f ≠ 0 → ∃ q ∈ hittingSet p 4, MvPolynomial.aeval q f ≠ 0

/-- **Theorem A.1, necessity parts**: order three does not suffice for
`d = 1`, and order `4d - 1` does not suffice for any `d ≥ 1`; in both examples the point preserves
every generically nonzero inverse minor (`faithful_Dd`, faithful through every order). -/
theorem theoremA1_necessity : ¬ DetectsAll 1 3 ∧ ∀ d, 1 ≤ d → ¬ DetectsAll d (4 * d - 1) :=
  ⟨not_detectsAll_one_three, not_detectsAll_four_mul⟩

end Hitting
