import Hitting.TheoremBStatement
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.EquivFin

/-!
# Minors in characteristic two

Basic facts about minors used throughout: in characteristic two a minor does not depend on the
order in which rows and columns are listed, a determinant with some unit columns reduces to a
smaller determinant, and Jacobi's complementary minor identity
`det A * det (A⁻¹[I,J]) = det A[Jᶜ, Iᶜ]`.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix Finset

section CharTwo

variable {R : Type*} [CommRing R] [CharP R 2]

lemma sign_cast_charTwo {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : Equiv.Perm κ) :
    ((Equiv.Perm.sign σ : ℤˣ) : R) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · simp
  · simp [CharTwo.neg_one_eq_one]

/-- In characteristic two, reindexing rows and columns by two different equivalences does not
change the determinant. -/
lemma det_submatrix_equiv_equiv {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (N : Matrix κ' κ' R) (α β : κ ≃ κ') : (N.submatrix α β).det = N.det := by
  have h : N.submatrix α β = (N.submatrix id (α.symm.trans β)).submatrix α α := by
    ext i j; simp
  rw [h, det_submatrix_equiv_self, det_permute', sign_cast_charTwo, one_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- In characteristic two the minor on `I, J` can be computed with any enumeration of the rows
and columns. -/
lemma minor_eq_det {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix ι ι R) (I J : Finset ι)
    (e : κ ≃ I) (f : κ ≃ J) :
    minor A I J = (A.submatrix (fun k => (e k : ι)) (fun k => (f k : ι))).det := by
  have hc : J.card = I.card := by
    rw [← Fintype.card_coe J, ← Fintype.card_coe I]; exact Fintype.card_congr (f.symm.trans e)
  simp only [minor, hc, dite_true]
  set α : κ ≃ Fin I.card := e.trans (I.orderIsoOfFin rfl).toEquiv.symm
  set β : κ ≃ Fin I.card := f.trans (J.orderIsoOfFin hc).toEquiv.symm
  have h : A.submatrix (fun k => (e k : ι)) (fun k => (f k : ι)) =
      (A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hc)).submatrix α β := by
    ext i j
    simp only [submatrix_apply, α, β, Equiv.trans_apply]
    rw [← coe_orderIsoOfFin_apply, ← coe_orderIsoOfFin_apply]
    simp
  rw [h, det_submatrix_equiv_equiv]

/-- A determinant with injective row and column maps is the minor on their images. -/
lemma det_submatrix_eq_minor {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix ι ι R)
    (f g : κ → ι) (hf : Function.Injective f) (hg : Function.Injective g) :
    (A.submatrix f g).det = minor A (univ.map ⟨f, hf⟩) (univ.map ⟨g, hg⟩) := by
  classical
  let e : κ ≃ (univ.map ⟨f, hf⟩ : Finset ι) :=
    { toFun := fun k => ⟨f k, by simp⟩
      invFun := fun x => (Equiv.ofInjective f hf).symm ⟨x.1, by
        obtain ⟨k, -, hk⟩ := Finset.mem_map.mp x.2; exact ⟨k, hk⟩⟩
      left_inv := fun k => by simp [Equiv.ofInjective_symm_apply]
      right_inv := fun x => by
        ext; simp only
        exact congrArg Subtype.val ((Equiv.ofInjective f hf).apply_symm_apply _) }
  let e' : κ ≃ (univ.map ⟨g, hg⟩ : Finset ι) :=
    { toFun := fun k => ⟨g k, by simp⟩
      invFun := fun x => (Equiv.ofInjective g hg).symm ⟨x.1, by
        obtain ⟨k, -, hk⟩ := Finset.mem_map.mp x.2; exact ⟨k, hk⟩⟩
      left_inv := fun k => by simp [Equiv.ofInjective_symm_apply]
      right_inv := fun x => by
        ext; simp only
        exact congrArg Subtype.val ((Equiv.ofInjective g hg).apply_symm_apply _) }
  rw [minor_eq_det A _ _ e e']
  rfl

/-- In characteristic two, a determinant some of whose columns are unit vectors (column
`σc (inl g)` is the unit vector at row `σr (inl g)`) equals the determinant of the complementary
submatrix. -/
lemma det_eq_of_unit_cols {κ γ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] [Fintype ρ] [DecidableEq ρ] (N : Matrix κ κ R) (σr σc : γ ⊕ ρ ≃ κ)
    (hN : ∀ g i, N i (σc (Sum.inl g)) = if i = σr (Sum.inl g) then 1 else 0) :
    N.det = (N.submatrix (fun r => σr (Sum.inr r)) (fun r => σc (Sum.inr r))).det := by
  rw [← det_submatrix_equiv_equiv N σr σc]
  have h11 : (N.submatrix σr σc).toBlocks₁₁ = 1 := by
    ext a b
    simp only [toBlocks₁₁, of_apply, submatrix_apply, hN, one_apply]
    simp [σr.injective.eq_iff]
  have h21 : (N.submatrix σr σc).toBlocks₂₁ = 0 := by
    ext a b
    simp only [toBlocks₂₁, of_apply, submatrix_apply, hN, Matrix.zero_apply]
    simp [σr.injective.eq_iff]
  rw [← fromBlocks_toBlocks (N.submatrix σr σc), h11, h21, det_fromBlocks_zero₂₁, det_one,
    one_mul]
  rfl

/-- **Jacobi's complementary minor identity** in characteristic two:
`det A · det (A⁻¹[I,J]) = det A[Jᶜ, Iᶜ]` for invertible `A` and `#I = #J`. -/
theorem jacobi (A : Matrix ι ι R) (hA : IsUnit A.det) (I J : Finset ι) (h : I.card = J.card) :
    A.det * minor A⁻¹ I J = minor A Jᶜ Iᶜ := by
  classical
  have hc : Fintype.card {j // j ∉ J} = Fintype.card {i // i ∉ I} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, h]
  have hc' : Fintype.card {j // j ∈ J} = Fintype.card {i // i ∈ I} := by
    rw [Fintype.card_coe, Fintype.card_coe, h]
  let τ : {j // j ∉ J} ≃ {i // i ∉ I} := Fintype.equivOfCardEq hc
  let ε : {j // j ∈ J} ≃ {i // i ∈ I} := Fintype.equivOfCardEq hc'
  let Y := A⁻¹
  let P : Matrix ι ι R := Matrix.of fun x j =>
    if hj : j ∈ J then Y x j else if x = (τ ⟨j, hj⟩ : ι) then 1 else 0
  -- `det P = det Y[I,J]`
  have hP : P.det = minor Y I J := by
    let σc : {j // j ∉ J} ⊕ {j // j ∈ J} ≃ ι :=
      (Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ J))
    let σr : {j // j ∉ J} ⊕ {j // j ∈ J} ≃ ι :=
      (Equiv.sumCongr τ ε).trans ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ I)))
    rw [det_eq_of_unit_cols P σr σc]
    · rw [minor_eq_det Y I J ε (Equiv.refl _)]
      congr 1
      ext a b
      simp only [submatrix_apply, P, of_apply]
      simp [σr, σc, b.2]
    · intro g i
      simp [P, of_apply, σr, σc, g.2]
  -- `det (A * P) = det A[Jᶜ, Iᶜ]`
  have hAP : (A * P).det = minor A Jᶜ Iᶜ := by
    have hY : A * Y = 1 := mul_nonsing_inv A hA
    have hcol : ∀ x j, (A * P) x j = if hj : j ∈ J then (1 : Matrix ι ι R) x j
        else A x (τ ⟨j, hj⟩ : ι) := by
      intro x j
      by_cases hj : j ∈ J
      · simp only [hj, dite_true, ← hY, mul_apply, P, of_apply]
      · simp only [hj, dite_false, mul_apply, P, of_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp
    let σ : {j // j ∈ J} ⊕ {j // j ∉ J} ≃ ι := Equiv.sumCompl (· ∈ J)
    rw [det_eq_of_unit_cols (A * P) σ σ]
    · let e : {j // j ∉ J} ≃ (Jᶜ : Finset ι) := Equiv.subtypeEquivRight (fun x => by simp)
      let f : {j // j ∉ J} ≃ (Iᶜ : Finset ι) :=
        τ.trans (Equiv.subtypeEquivRight (fun x => by simp))
      rw [minor_eq_det A Jᶜ Iᶜ e f]
      congr 1
      ext a b
      simp only [submatrix_apply, σ, Equiv.sumCompl_apply_inr, hcol, b.2, dite_false]
      rfl
    · intro g i
      simp only [σ, Equiv.sumCompl_apply_inl, hcol, g.2, dite_true, one_apply]
      by_cases hi : i = g <;> simp [hi]
  rw [← hP, ← det_mul, hAP]

/-- A minor only depends on the entries in its rows and columns. -/
lemma minor_congr {R' : Type*} [CommRing R'] (M M' : Matrix ι ι R') (I J : Finset ι)
    (h : ∀ i ∈ I, ∀ j ∈ J, M i j = M' i j) : minor M I J = minor M' I J := by
  unfold minor
  split_ifs with hc
  · congr 1
    ext a b
    exact h _ (orderEmbOfFin_mem _ _ _) _ (orderEmbOfFin_mem _ _ _)
  · rfl

/-- Changing one diagonal entry `x ∈ I ∩ J` by `c` changes the minor on `I, J` by `c` times the
minor with `x` removed from both sides. -/
lemma minor_add_single (M : Matrix ι ι R) (I J : Finset ι) (hIJ : I.card = J.card) {x : ι}
    (hxI : x ∈ I) (hxJ : x ∈ J) (c : R) :
    minor (M + Matrix.single x x c) I J = minor M I J + c * minor M (I.erase x) (J.erase x) := by
  classical
  set m := (I.erase x).card with hm
  have hmJ : (J.erase x).card = m := by
    rw [card_erase_of_mem hxJ, ← hIJ, hm, card_erase_of_mem hxI]
  let eI := (I.erase x).orderEmbOfFin (rfl : _ = m)
  let eJ := (J.erase x).orderEmbOfFin hmJ
  let r : Fin (m + 1) → ι := Fin.cons x eI
  let s : Fin (m + 1) → ι := Fin.cons x eJ
  have heI : ∀ a, eI a ≠ x := fun a h => by
    have := (I.erase x).orderEmbOfFin_mem (rfl : _ = m) a
    rw [show (I.erase x).orderEmbOfFin (rfl : _ = m) a = eI a from rfl, h] at this
    simp at this
  have heJ : ∀ a, eJ a ≠ x := fun a h => by
    have := (J.erase x).orderEmbOfFin_mem hmJ a
    rw [show (J.erase x).orderEmbOfFin hmJ a = eJ a from rfl, h] at this
    simp at this
  have hr : Function.Injective r := by
    intro a b hab
    induction a using Fin.cases <;> induction b using Fin.cases
    · rfl
    · exact absurd hab.symm (by simpa [r] using heI _)
    · exact absurd hab (by simpa [r] using heI _)
    · simpa [r] using hab
  have hs : Function.Injective s := by
    intro a b hab
    induction a using Fin.cases <;> induction b using Fin.cases
    · rfl
    · exact absurd hab.symm (by simpa [s] using heJ _)
    · exact absurd hab (by simpa [s] using heJ _)
    · simpa [s] using hab
  have hrI : univ.map ⟨r, hr⟩ = I := by
    ext y
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, rfl⟩
      induction a using Fin.cases
      · simpa [r] using hxI
      · simp only [r, Fin.cons_succ]
        exact mem_of_mem_erase ((I.erase x).orderEmbOfFin_mem rfl _)
    · intro hy
      by_cases hyx : y = x
      · exact ⟨0, by simp [r, hyx]⟩
      · have hy' : y ∈ Set.range eI := by
          rw [range_orderEmbOfFin]; simp [hy, hyx]
        obtain ⟨a, ha⟩ := hy'
        exact ⟨a.succ, by simp [r, ha]⟩
  have hsJ : univ.map ⟨s, hs⟩ = J := by
    ext y
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, rfl⟩
      induction a using Fin.cases
      · simpa [s] using hxJ
      · simp only [s, Fin.cons_succ]
        exact mem_of_mem_erase ((J.erase x).orderEmbOfFin_mem hmJ _)
    · intro hy
      by_cases hyx : y = x
      · exact ⟨0, by simp [s, hyx]⟩
      · have hy' : y ∈ Set.range eJ := by
          rw [range_orderEmbOfFin]; simp [hy, hyx]
        obtain ⟨a, ha⟩ := hy'
        exact ⟨a.succ, by simp [s, ha]⟩
  have key : ∀ N : Matrix ι ι R, minor N I J = (N.submatrix r s).det := by
    intro N; rw [det_submatrix_eq_minor N r s hr hs, hrI, hsJ]
  have hsmall : minor M (I.erase x) (J.erase x) = (M.submatrix eI eJ).det := by
    rw [minor, dite_eq_left hmJ]
  rw [key, key, hsmall, det_succ_row_zero, det_succ_row_zero, Fin.sum_univ_succ,
    Fin.sum_univ_succ]
  have hrow : ∀ a : Fin m, ∀ j : ι, (M + Matrix.single x x c) (r a.succ) j = M (r a.succ) j := by
    intro a j
    simp only [r, Fin.cons_succ, Matrix.add_apply, Matrix.single_apply, add_eq_left]
    rw [ite_eq_right]; rintro ⟨h, -⟩; exact heI a h.symm
  have hsub : ∀ j : Fin (m + 1), ((M + Matrix.single x x c).submatrix r s).submatrix Fin.succ
      j.succAbove = (M.submatrix r s).submatrix Fin.succ j.succAbove := by
    intro j; ext a b; simp only [submatrix_apply]; exact hrow a _
  simp only [hsub]
  have h0 : ∀ j : Fin m, (M + Matrix.single x x c) (r 0) (s j.succ) = M (r 0) (s j.succ) := by
    intro j; simp [r, s, (heJ j).symm]
  simp only [submatrix_apply, h0]
  have h00 : (M + Matrix.single x x c) (r 0) (s 0) = M (r 0) (s 0) + c := by
    simp [r, s]
  rw [h00]
  have hss : (M.submatrix r s).submatrix Fin.succ (Fin.succAbove 0) = M.submatrix eI eJ := by
    ext a b; simp [r, s]
  rw [hss]
  simp only [Fin.val_zero, pow_zero, one_mul]
  ring

/-- **Expansion of a minor of a diagonal shift** (characteristic two):
`det (A + diag w)[I,J] = Σ_{U ⊆ I ∩ J} w^U det A[I∖U, J∖U]`. -/
theorem minor_add_diagonal (A : Matrix ι ι R) (w : ι → R) (I J : Finset ι)
    (hIJ : I.card = J.card) :
    minor (A + Matrix.diagonal w) I J =
      ∑ U ∈ (I ∩ J).powerset, (∏ i ∈ U, w i) * minor A (I \ U) (J \ U) := by
  classical
  -- induction on the set of switched-on diagonal entries
  suffices h : ∀ V : Finset ι, minor (A + Matrix.diagonal (fun i => if i ∈ V then w i else 0)) I J
      = ∑ U ∈ (I ∩ J ∩ V).powerset, (∏ i ∈ U, w i) * minor A (I \ U) (J \ U) by
    have := h univ
    simp only [mem_univ, ite_true, inter_univ] at this
    exact this
  intro V
  induction V using Finset.induction_on generalizing I J with
  | empty =>
    simp only [Finset.notMem_empty, ite_false, inter_empty, powerset_empty, sum_singleton,
      prod_empty, one_mul, sdiff_empty]
    congr 1
    ext i j
    simp [Matrix.diagonal_apply]
  | @insert x V hxV ih =>
    have hdiag : A + Matrix.diagonal (fun i => if i ∈ insert x V then w i else 0) =
        (A + Matrix.diagonal (fun i => if i ∈ V then w i else 0)) + Matrix.single x x (w x) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.single_apply, Finset.mem_insert]
      by_cases hij : i = j
      · subst hij
        by_cases hix : i = x
        · subst hix; simp [hxV]
        · simp [hix, Ne.symm hix]
      · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right (fun h => hij (h.1.symm.trans h.2))]
        simp
    rw [hdiag]
    by_cases hx : x ∈ I ∧ x ∈ J
    · rw [minor_add_single _ I J hIJ hx.1 hx.2, ih I J hIJ,
        ih (I.erase x) (J.erase x) (by rw [card_erase_of_mem hx.1, card_erase_of_mem hx.2, hIJ])]
      have hset : I ∩ J ∩ insert x V = insert x (I ∩ J ∩ V) := by
        ext y; by_cases hy : y = x
        · subst hy; simp [hx.1, hx.2]
        · simp [hy]
      have hset' : I.erase x ∩ J.erase x ∩ V = I ∩ J ∩ V := by
        ext y; by_cases hy : y = x
        · subst hy; simp [hxV]
        · simp [hy]
      have hxn : x ∉ I ∩ J ∩ V := by simp [hxV]
      rw [hset, hset', powerset_insert, sum_union, sum_image, mul_sum]
      · congr 1
        apply sum_congr rfl
        intro U hU
        have hxU : x ∉ U := fun h => hxn (mem_powerset.mp hU h)
        rw [prod_insert hxU]
        have e1 : I.erase x \ U = I \ insert x U := by
          ext y; simp only [mem_sdiff, mem_erase, mem_insert]; tauto
        have e2 : J.erase x \ U = J \ insert x U := by
          ext y; simp only [mem_sdiff, mem_erase, mem_insert]; tauto
        rw [e1, e2]; ring
      · intro U hU U' hU' h
        have hxU : x ∉ U := fun h => hxn (mem_powerset.mp hU h)
        have hxU' : x ∉ U' := fun h => hxn (mem_powerset.mp hU' h)
        rw [← erase_insert hxU, ← erase_insert hxU']
        exact congrArg (fun T => T.erase x) h
      · rw [disjoint_iff_ne]
        rintro U hU _ hU' rfl
        obtain ⟨T, -, rfl⟩ := mem_image.mp hU'
        exact hxn (mem_powerset.mp hU (mem_insert_self x T))
    · have hset : I ∩ J ∩ insert x V = I ∩ J ∩ V := by
        ext y
        by_cases hy : y = x
        · subst hy
          simp only [mem_inter, mem_insert, true_or, and_true, hxV, and_false, iff_false]
          exact hx
        · simp [hy]
      rw [hset, minor_congr _ (A + Matrix.diagonal (fun i => if i ∈ V then w i else 0)) I J,
        ih I J hIJ]
      intro i hi j hj
      have : ¬ (x = i ∧ x = j) := by rintro ⟨rfl, rfl⟩; exact hx ⟨hi, hj⟩
      simp [this]

end CharTwo

end Hitting
