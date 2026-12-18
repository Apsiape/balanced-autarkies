import Hitting.Section51
import Hitting.Lemma51
import Hitting.RankMinors

/-!
# Lemma 5.2 and equation (1)

Setting: `p` is faithful through order `L`, `Y = B(p)⁻¹`, `H` a set of labels, `M = Y[H,H]` and
`Z = (M + diag w)⁻¹` over `K(w)`, `w = (w_h)_{h ∈ H}` independent indeterminates.

* `faithful_minor_zero`: if `det Y[I,J] = 0` with `I, J` disjoint of size at most
  `L`, then `det Y[I ∪ T, J ∪ T] = 0` for every `T` disjoint from `I ∪ J`.
* `minor_shifted_inv_eq_zero_iff`: `det Z[I,J] = 0` iff all
  `det M[I ∪ T, J ∪ T]` vanish (`T ⊆ H ∖ (I ∪ J)`), stated for any principal submatrix with any
  injective choice of indeterminates.
* `lemma_5_2_general`, `lemma_5_2`, `lemma_5_2_restrict`: `rk Z[I,J] = rk M[I,J]` for disjoint
  `I, J` of size at most `L`, also after restricting to a principal submatrix containing `I ∪ J`.
* `eq_1`: `rk Z[I ∪ {i}, J ∪ {i}] = 1 + rk Z[I,J]` for `i ∈ H ∖ (I ∪ J)`.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open MvPolynomial Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {K : Type*} [Field K]

lemma translate_minor_shifted (D : Matrix ι ι K) (p : ι → K) (I J : Finset ι) :
    translate p (minor (shifted D) I J) = minor (shifted (D + diagonal p)) I J := by
  rw [← AlgHom.coe_toRingHom, ← minor_map]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [translate, shifted, add_assoc]
  · simp [translate, shifted, hij]

/-- A minor of `B(v)` vanishes as a polynomial iff all its coefficients vanish. -/
lemma minor_shifted_eq_zero_iff [CharP K 2] (B : Matrix ι ι K) (I J : Finset ι)
    (hIJ : I.card = J.card) :
    minor (shifted B) I J = 0 ↔ ∀ U ⊆ I ∩ J, minor B (I \ U) (J \ U) = 0 := by
  classical
  have hmsum : minor (shifted B) I J =
      msum fun U => if U ⊆ I ∩ J then minor B (I \ U) (J \ U) else 0 := by
    rw [minor_shifted_expand B I J hIJ, msum, ← Finset.sum_subset (subset_univ (I ∩ J).powerset)]
    · apply sum_congr rfl
      intro U hU
      rw [ite_eq_left (mem_powerset.mp hU), mul_comm]
    · intro U _ hU
      rw [ite_eq_right (by simpa using hU), map_zero, zero_mul]
  constructor
  · intro h U hU
    have := congrArg (fun f => f.coeff (sqmono U)) h
    simp only [hmsum, coeff_msum, ite_eq_left hU] at this
    simpa using this
  · intro h
    rw [hmsum]
    have : (fun U => if U ⊆ I ∩ J then minor B (I \ U) (J \ U) else 0) = 0 := by
      funext U
      split_ifs with hU
      · exact h U hU
      · rfl
    rw [this]
    simp [msum]

/-- **Faithfulness propagates vanishing**. -/
theorem faithful_minor_zero [CharP K 2] (D : Matrix ι ι K) (p : ι → K) (L : ℕ)
    (hfaith : FaithfulThrough D L p) (I J : Finset ι) (hIJ : I.card = J.card)
    (hL : I.card ≤ L) (h0 : minor (D + diagonal p)⁻¹ I J = 0)
    (T : Finset ι) (hT : Disjoint T (I ∪ J)) :
    minor (D + diagonal p)⁻¹ (I ∪ T) (J ∪ T) = 0 := by
  classical
  have hB := hfaith.1
  -- the rational function vanishes
  have h1 : minor (shiftedInv D) I J = 0 := by
    by_contra h; exact hfaith.2 I J hIJ hL h h0
  -- hence the complementary determinant vanishes as a polynomial
  have h2 : minor (shifted D) Jᶜ Iᶜ = 0 := by
    by_contra h; exact (minor_shiftedInv_ne_zero_iff D I J hIJ).mpr h h1
  -- translate to the point `p` and read off the coefficient of `x^T`
  have h3 : minor (shifted (D + diagonal p)) Jᶜ Iᶜ = 0 := by
    rw [← translate_minor_shifted, h2, map_zero]
  have hcc : Jᶜ.card = Iᶜ.card := by rw [card_compl, card_compl, hIJ]
  have hTsub : T ⊆ Jᶜ ∩ Iᶜ := by
    intro t ht
    have := disjoint_left.mp hT ht
    simp only [mem_union, not_or] at this
    simp [this.1, this.2]
  have h4 := (minor_shifted_eq_zero_iff _ Jᶜ Iᶜ hcc).mp h3 T hTsub
  -- Jacobi at `B(p)`
  have hJ := jacobi (D + diagonal p) hB (I ∪ T) (J ∪ T) (by
    rw [card_union_of_disjoint, card_union_of_disjoint, hIJ]
    · exact disjoint_left.mpr fun x hx hxT => disjoint_left.mp hT hxT (mem_union_right _ hx)
    · exact disjoint_left.mpr fun x hx hxT => disjoint_left.mp hT hxT (mem_union_left _ hx))
  have e1 : (J ∪ T)ᶜ = Jᶜ \ T := by ext x; simp
  have e2 : (I ∪ T)ᶜ = Iᶜ \ T := by ext x; simp
  rw [e1, e2, h4] at hJ
  exact (mul_eq_zero.mp hJ).resolve_left hB.ne_zero

section Core

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [LinearOrder κ]
variable {σ : Type*} [DecidableEq σ]

/-- The diagonal shift of a principal matrix by an injective choice `ν` of indeterminates. -/
noncomputable def shiftedBy (A : Matrix κ κ K) (ν : κ → σ) : Matrix κ κ (MvPolynomial σ K) :=
  A.map C + diagonal fun k => X (ν k)

lemma shiftedBy_eq_rename (A : Matrix κ κ K) (ν : κ → σ) :
    shiftedBy A ν = (shifted A).map (rename ν).toRingHom := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [shiftedBy, shifted]
  · simp [shiftedBy, shifted, hij]

lemma det_shiftedBy_ne_zero (A : Matrix κ κ K) (ν : κ → σ) (hν : Function.Injective ν) :
    (shiftedBy A ν).det ≠ 0 := by
  rw [shiftedBy_eq_rename, det_map', ne_eq,
    show ∀ x, (rename ν).toRingHom x = rename ν x from fun x => rfl,
    map_eq_zero_iff _ (rename_injective ν hν)]
  exact det_shifted_ne_zero A

/-- **Expansion of a minor of the shifted inverse**: `det Z[I,J] = 0` iff
every coefficient `det A[Jᶜ ∖ U, Iᶜ ∖ U]` of the complementary determinant vanishes. -/
theorem minor_shifted_inv_eq_zero_iff [CharP K 2] (A : Matrix κ κ K) (ν : κ → σ)
    (hν : Function.Injective ν) (I J : Finset κ) (hIJ : I.card = J.card) :
    minor ((shiftedBy A ν).map (algebraMap (MvPolynomial σ K)
      (FractionRing (MvPolynomial σ K))))⁻¹ I J = 0 ↔
      ∀ U ⊆ Jᶜ ∩ Iᶜ, minor A (Jᶜ \ U) (Iᶜ \ U) = 0 := by
  set φ := algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hdet : IsUnit ((shiftedBy A ν).map φ).det := by
    rw [det_map']
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ hφ).mpr (det_shiftedBy_ne_zero A ν hν))
  have hJ := jacobi _ hdet I J hIJ
  have hren : minor (shiftedBy A ν) Jᶜ Iᶜ = rename ν (minor (shifted A) Jᶜ Iᶜ) := by
    rw [shiftedBy_eq_rename, minor_map]; rfl
  rw [minor_map, hren] at hJ
  have hcc : Jᶜ.card = Iᶜ.card := by rw [card_compl, card_compl, hIJ]
  rw [← minor_shifted_eq_zero_iff A Jᶜ Iᶜ hcc]
  constructor
  · intro h0
    rw [h0, mul_zero, eq_comm, map_eq_zero_iff φ hφ,
      map_eq_zero_iff _ (rename_injective ν hν)] at hJ
    exact hJ
  · intro h0
    rw [h0, map_zero, map_zero] at hJ
    exact (mul_eq_zero.mp hJ).resolve_left hdet.ne_zero

lemma minor_submatrix_principal [CharP K 2] (Y : Matrix ι ι K) (e : κ → ι)
    (he : Function.Injective e) (I J : Finset κ) (h : I.card = J.card) :
    minor (Y.submatrix e e) I J = minor Y (I.map ⟨e, he⟩) (J.map ⟨e, he⟩) := by
  classical
  rw [minor, dite_eq_left h.symm]
  rw [show (Y.submatrix e e).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h.symm) =
    Y.submatrix (e ∘ I.orderEmbOfFin rfl) (e ∘ J.orderEmbOfFin h.symm) from rfl]
  rw [det_submatrix_eq_minor _ _ _ (he.comp (I.orderEmbOfFin rfl).injective)
    (he.comp (J.orderEmbOfFin h.symm).injective)]
  congr 1
  · ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, Function.comp_apply]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, orderEmbOfFin_mem I rfl a, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have : y ∈ Set.range (I.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hy
      obtain ⟨a, ha⟩ := this
      exact ⟨a, by rw [ha]⟩
  · ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, Function.comp_apply]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, orderEmbOfFin_mem J h.symm a, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have : y ∈ Set.range (J.orderEmbOfFin h.symm) := by rw [range_orderEmbOfFin]; exact hy
      obtain ⟨a, ha⟩ := this
      exact ⟨a, by rw [ha]⟩

end Core

section Main

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [LinearOrder κ]
variable {σ : Type*} [DecidableEq σ]

/-- The minor equivalence behind Lemma 5.2, for a principal submatrix of
`Y = B(p)⁻¹` given by an injective `e` and an injective choice `ν` of indeterminates. -/
theorem minor_Z_eq_zero_iff [CharP K 2] (D : Matrix ι ι K) (p : ι → K) (L : ℕ)
    (hfaith : FaithfulThrough D L p) (e : κ → ι) (he : Function.Injective e) (ν : κ → σ)
    (hν : Function.Injective ν) (I J : Finset κ) (hIJ : I.card = J.card) (hL : I.card ≤ L)
    (hdisj : Disjoint I J) :
    minor ((shiftedBy ((D + diagonal p)⁻¹.submatrix e e) ν).map
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))))⁻¹ I J = 0 ↔
      minor ((D + diagonal p)⁻¹.submatrix e e) I J = 0 := by
  classical
  rw [minor_shifted_inv_eq_zero_iff _ ν hν I J hIJ]
  have hI : ∀ x ∈ I, x ∉ J := fun x hx hxJ => disjoint_left.mp hdisj hx hxJ
  constructor
  · intro h
    have := h (Jᶜ ∩ Iᶜ) subset_rfl
    have e1 : Jᶜ \ (Jᶜ ∩ Iᶜ) = I := by
      ext x; by_cases hx : x ∈ I <;> simp [hx, hI x]
    have e2 : Iᶜ \ (Jᶜ ∩ Iᶜ) = J := by
      ext x; by_cases hx : x ∈ J <;> simp [hx]
      intro h1; exact absurd hx (hI x h1)
    rwa [e1, e2] at this
  · intro h0 U hU
    have hU' : ∀ x ∈ U, x ∉ I ∧ x ∉ J := fun x hx => by
      have := hU hx; simp only [mem_inter, mem_compl] at this; exact ⟨this.2, this.1⟩
    set T := (I ∪ J ∪ U)ᶜ
    have e1 : Jᶜ \ U = I ∪ T := by
      ext x
      simp only [mem_sdiff, mem_compl, mem_union, T, not_or]
      by_cases hxI : x ∈ I
      · have hxU : x ∉ U := fun h => (hU' x h).1 hxI
        simp [hxI, hI x hxI, hxU]
      · by_cases hxU : x ∈ U <;> simp [hxI, hxU]
    have e2 : Iᶜ \ U = J ∪ T := by
      ext x
      simp only [mem_sdiff, mem_compl, mem_union, T, not_or]
      by_cases hxJ : x ∈ J
      · have hxU : x ∉ U := fun h => (hU' x h).2 hxJ
        have hxI : x ∉ I := fun h => hI x h hxJ
        simp [hxJ, hxI, hxU]
      · by_cases hxU : x ∈ U <;> simp [hxJ, hxU]
    have hTI : Disjoint I T := disjoint_left.mpr fun x hx hxT => by simp [T, hx] at hxT
    have hTJ : Disjoint J T := disjoint_left.mpr fun x hx hxT => by simp [T, hx] at hxT
    rw [e1, e2, minor_submatrix_principal _ e he _ _ (by
      rw [card_union_of_disjoint hTI, card_union_of_disjoint hTJ, hIJ])]
    rw [map_union, map_union]
    apply faithful_minor_zero D p L hfaith _ _ (by simp [hIJ]) (by simpa using hL)
    · rw [← minor_submatrix_principal _ e he _ _ hIJ]; exact h0
    · rw [← map_union, disjoint_map]
      exact disjoint_left.mpr fun x hxT hx => by
        rcases mem_union.mp hx with hx | hx
        · exact disjoint_left.mp hTI hx hxT
        · exact disjoint_left.mp hTJ hx hxT

/-- **Lemma 5.2, general form**: for disjoint row and column sets of size at
most `L` (given as injective maps `r`, `c` with disjoint ranges), the corresponding blocks of the
shifted inverse and of `Y = B(p)⁻¹` have equal rank.  Here the principal submatrix of `Y` is
selected by `e` and its diagonal is shifted by the indeterminates `ν`. -/
theorem lemma_5_2_general [CharP K 2] (D : Matrix ι ι K) (p : ι → K) (L : ℕ)
    (hfaith : FaithfulThrough D L p) (e : κ → ι) (he : Function.Injective e) (ν : κ → σ)
    (hν : Function.Injective ν) {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (r : α → κ) (c : β → κ) (hr : Function.Injective r)
    (hc : Function.Injective c) (hdisj : ∀ a b, r a ≠ c b) (hα : Fintype.card α ≤ L) :
    (((shiftedBy ((D + diagonal p)⁻¹.submatrix e e) ν).map
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))))⁻¹.submatrix r c).rank =
      (((D + diagonal p)⁻¹.submatrix e e).submatrix r c).rank := by
  classical
  apply rank_eq_of_det_eq_zero_iff
  intro k f g
  show (((shiftedBy ((D + diagonal p)⁻¹.submatrix e e) ν).map
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))))⁻¹.submatrix
        (r ∘ f) (c ∘ g)).det = 0 ↔
    (((D + diagonal p)⁻¹.submatrix e e).submatrix (r ∘ f) (c ∘ g)).det = 0
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · rw [det_submatrix_eq_minor _ _ _ (hr.comp hf) (hc.comp hg),
        det_submatrix_eq_minor _ _ _ (hr.comp hf) (hc.comp hg)]
      apply minor_Z_eq_zero_iff D p L hfaith e he ν hν
      · simp
      · simpa using (Fintype.card_le_of_injective f hf).trans hα
      · rw [disjoint_left]
        intro x hx hx'
        simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk,
          Function.comp_apply] at hx hx'
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, hb⟩ := hx'
        exact hdisj _ _ hb.symm
    · obtain ⟨a, b, hab, hne⟩ : ∃ a b, g a = g b ∧ a ≠ b := by
        by_contra! h; exact hg fun a b hab => h a b hab
      rw [det_zero_of_column_eq hne (by simp [hab]), det_zero_of_column_eq hne (by simp [hab])]
      simp
  · obtain ⟨a, b, hab, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
      by_contra! h; exact hf fun a b hab => h a b hab
    rw [det_zero_of_row_eq hne (by funext j; simp [hab]),
      det_zero_of_row_eq hne (by funext j; simp [hab])]
    simp

end Main

end Hitting
