import Hitting.Lemma52

/-!
# Lemma 5.2, second part: `Z_ii ≠ 0` and equation (1)

`inv_submatrix_erase` (Schur complement), the matrices `M = B(p)⁻¹[H,H]` (`Mmat`) and
`Z = (M + diag w)⁻¹` (`Zmat`), `lemma_5_2`, `lemma_5_2_restrict`, `Zmat_diag_ne_zero` and `eq_1`.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open MvPolynomial Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {K : Type*} [Field K]

/-- The inverse of a principal submatrix is the Schur complement of the inverse
(used for the rank-increase equation). -/
lemma inv_submatrix_erase {F : Type*} [Field F] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : Matrix κ κ F) (hN : IsUnit N.det) (i : κ) (hZ : N⁻¹ i i ≠ 0)
    (a b : ((univ : Finset κ).erase i)) :
    (N.submatrix (Subtype.val : ((univ : Finset κ).erase i) → κ) Subtype.val)⁻¹ a b =
      N⁻¹ a b - N⁻¹ a i * (N⁻¹ i i)⁻¹ * N⁻¹ i b := by
  set Z := N⁻¹
  have hNZ : N * Z = 1 := mul_nonsing_inv N hN
  set S : Matrix ((univ : Finset κ).erase i) ((univ : Finset κ).erase i) F :=
    Matrix.of fun a b => Z a b - Z a i * (Z i i)⁻¹ * Z i b
  suffices h : (N.submatrix Subtype.val Subtype.val) * S = 1 by
    rw [inv_eq_right_inv h]; rfl
  ext a b
  have hai : (a : κ) ≠ i := (mem_erase.mp a.2).1
  have h1 : ∀ x y : κ, ∑ c, N x c * Z c y = (1 : Matrix κ κ F) x y := fun x y => by
    rw [← hNZ, mul_apply]
  simp only [mul_apply, submatrix_apply, S, of_apply]
  rw [Finset.sum_coe_sort ((univ : Finset κ).erase i)
    (fun c => N a c * (Z c b - Z c i * (Z i i)⁻¹ * Z i b))]
  have e1 := h1 a b
  have e2 := h1 a i
  rw [← Finset.sum_erase_add _ _ (mem_univ i)] at e1 e2
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [show ∑ x ∈ univ.erase i, N a x * (Z x i * (Z i i)⁻¹ * Z i b) =
      (∑ x ∈ univ.erase i, N a x * Z x i) * ((Z i i)⁻¹ * Z i b) by
    rw [Finset.sum_mul]; congr 1; ext x; ring]
  have e3 : ∑ x ∈ univ.erase i, N a x * Z x b = (1 : Matrix κ κ F) a b - N a i * Z i b := by
    rw [← e1]; ring
  have e4 : ∑ x ∈ univ.erase i, N a x * Z x i = - (N a i * Z i i) := by
    have : (1 : Matrix κ κ F) (a : κ) i = 0 := one_apply_ne hai
    rw [this] at e2
    linear_combination e2
  rw [e3, e4]
  have : (1 : Matrix _ _ F) a b = (1 : Matrix κ κ F) (a : κ) (b : κ) := by
    simp only [one_apply, Subtype.ext_iff]
  rw [this]
  field_simp
  ring

section Specific

variable [CharP K 2] (D : Matrix ι ι K) (p : ι → K) (L : ℕ) (H : Finset ι)

/-- `M = B(p)⁻¹[H,H]`. -/
noncomputable def Mmat : Matrix H H K := (D + diagonal p)⁻¹.submatrix Subtype.val Subtype.val

/-- `Z = (M + diag w)⁻¹` over `K(w)`, `w = (w_h)_{h ∈ H}`. -/
noncomputable def Zmat : Matrix H H (FractionRing (MvPolynomial H K)) :=
  ((shifted (Mmat D p H)).map (algebraMap _ _))⁻¹

lemma shiftedBy_id (A : Matrix H H K) : shiftedBy A id = shifted A := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [shiftedBy, shifted]
  · simp [shiftedBy, shifted, hij]

/-- **Lemma 5.2** (first sentence): for disjoint `I, J ⊆ H` with `#I ≤ L`,
`rk Z[I,J] = rk M[I,J]`.  (The paper also assumes `#J ≤ L`; it is not needed since every square
subminor has order at most `#I`.) -/
theorem lemma_5_2 (hfaith : FaithfulThrough D L p) (I J : Finset H) (hdisj : Disjoint I J)
    (hI : I.card ≤ L) :
    ((Zmat D p H).submatrix (Subtype.val : I → H) (Subtype.val : J → H)).rank =
      ((Mmat D p H).submatrix (Subtype.val : I → H) (Subtype.val : J → H)).rank := by
  have := lemma_5_2_general D p L hfaith (Subtype.val : H → ι) Subtype.val_injective
    (id : H → H) Function.injective_id (Subtype.val : I → H) (Subtype.val : J → H)
    Subtype.val_injective Subtype.val_injective
    (fun a b h => disjoint_left.mp hdisj a.2 (h ▸ b.2)) (by simpa using hI)
  rw [← Mmat, shiftedBy_id] at this
  exact this

/-- **Lemma 5.2, restricted form** (second sentence): the equality persists
after restricting `M + diag w` to a principal submatrix on `G ⊇ I ∪ J` and inverting. -/
theorem lemma_5_2_restrict (hfaith : FaithfulThrough D L p) (G : Finset H) (I J : Finset H)
    (hIG : I ⊆ G) (hJG : J ⊆ G) (hdisj : Disjoint I J) (hI : I.card ≤ L) :
    ((((shifted (Mmat D p H)).submatrix (Subtype.val : G → H) Subtype.val).map
      (algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K))))⁻¹.submatrix
        (fun a : I => (⟨a.1, hIG a.2⟩ : G)) (fun b : J => (⟨b.1, hJG b.2⟩ : G))).rank =
      ((Mmat D p H).submatrix (Subtype.val : I → H) (Subtype.val : J → H)).rank := by
  have := lemma_5_2_general D p L hfaith (fun g : G => (g.1 : ι))
    (Subtype.val_injective.comp Subtype.val_injective) (Subtype.val : G → H)
    Subtype.val_injective (fun a : I => (⟨a.1, hIG a.2⟩ : G)) (fun b : J => (⟨b.1, hJG b.2⟩ : G))
    (fun a b h => by simpa using congrArg Subtype.val h)
    (fun a b h => by simpa using congrArg Subtype.val h)
    (fun a b h => disjoint_left.mp hdisj a.2 (by
      have := congrArg Subtype.val h; simp only at this; rw [this]; exact b.2))
    (by simpa using hI)
  have hs : shiftedBy ((D + diagonal p)⁻¹.submatrix (fun g : G => (g.1 : ι))
      (fun g : G => (g.1 : ι))) (Subtype.val : G → H) =
      (shifted (Mmat D p H)).submatrix (Subtype.val : G → H) Subtype.val := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [shiftedBy, shifted, Mmat]
    · have : (a : H) ≠ b := fun h => hab (Subtype.ext h)
      simp [shiftedBy, shifted, Mmat, hab, this]
  rw [hs] at this
  exact this

/-- The diagonal entries of `Z` are nonzero. -/
lemma Zmat_diag_ne_zero (i : H) : Zmat D p H i i ≠ 0 := by
  intro h0
  have h1 : minor (Zmat D p H) {i} {i} = 0 := by rw [minor_singleton]; exact h0
  unfold Zmat at h1
  rw [← shiftedBy_id] at h1
  have h2 := (minor_shifted_inv_eq_zero_iff (Mmat D p H) id Function.injective_id {i} {i} rfl).mp
    h1 ({i}ᶜ ∩ {i}ᶜ) subset_rfl
  simp at h2

/-- **Equation (1)**: for disjoint `I, J ⊆ H` of size at most `L` and a label
`i ∈ H ∖ (I ∪ J)`, `rk Z[I ∪ {i}, J ∪ {i}] = 1 + rk Z[I,J]`.  Only faithfulness through order `L`
is used (via Lemma 5.2 on `H` and on `H ∖ {i}`). -/
theorem eq_1 (hfaith : FaithfulThrough D L p) (I J : Finset H) (hdisj : Disjoint I J)
    (hI : I.card ≤ L) (i : H) (hiI : i ∉ I) (hiJ : i ∉ J) :
    ((Zmat D p H).submatrix (Subtype.val : ↥(insert i I) → H)
      (Subtype.val : ↥(insert i J) → H)).rank =
      1 + ((Zmat D p H).submatrix (Subtype.val : I → H) (Subtype.val : J → H)).rank := by
  classical
  set Z := Zmat D p H
  set φw := algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K))
  set N := (shifted (Mmat D p H)).map φw
  have hN : IsUnit N.det := by
    rw [det_map']
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φw (IsFractionRing.injective _ _)).mpr
      (det_shifted_ne_zero _))
  have hZN : Z = N⁻¹ := rfl
  have hZii := Zmat_diag_ne_zero D p H i
  -- reindex rows and columns as `Unit ⊕ I`, `Unit ⊕ J`
  let er : Unit ⊕ I ≃ (insert i I : Finset H) := Equiv.ofBijective
    (Sum.elim (fun _ => ⟨i, mem_insert_self i I⟩) (fun a => ⟨a.1, mem_insert_of_mem a.2⟩)) (by
      constructor
      · rintro (u | a) (v | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
        · rfl
        · exact absurd (h ▸ b.2) hiI
        · exact absurd (h ▸ a.2) hiI
        · rw [Subtype.ext h]
      · rintro ⟨x, hx⟩
        rcases mem_insert.mp hx with rfl | hx
        · exact ⟨Sum.inl (), rfl⟩
        · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩)
  let ec : Unit ⊕ J ≃ (insert i J : Finset H) := Equiv.ofBijective
    (Sum.elim (fun _ => ⟨i, mem_insert_self i J⟩) (fun a => ⟨a.1, mem_insert_of_mem a.2⟩)) (by
      constructor
      · rintro (u | a) (v | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
        · rfl
        · exact absurd (h ▸ b.2) hiJ
        · exact absurd (h ▸ a.2) hiJ
        · rw [Subtype.ext h]
      · rintro ⟨x, hx⟩
        rcases mem_insert.mp hx with rfl | hx
        · exact ⟨Sum.inl (), rfl⟩
        · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩)
  rw [← rank_submatrix _ er ec]
  set a : Matrix Unit Unit _ := Matrix.of fun _ _ => Z i i
  have ha : IsUnit a.det := by rw [det_unique]; exact isUnit_iff_ne_zero.mpr hZii
  let _ := invertibleOfIsUnitDet a ha
  have hblock : (Z.submatrix (Subtype.val : ↥(insert i I) → H)
      (Subtype.val : ↥(insert i J) → H)).submatrix er ec =
      fromBlocks a (Matrix.of fun _ (b : J) => Z i b) (Matrix.of fun (x : I) _ => Z x i)
        (Z.submatrix (Subtype.val : I → H) (Subtype.val : J → H)) := by
    ext (u | x) (v | y) <;> rfl
  rw [hblock, rank_fromBlocks_of_invertible₁₁, Fintype.card_unit]
  congr 1
  -- the Schur complement is the inverse of the principal submatrix on `H ∖ {i}`
  set G := (univ : Finset H).erase i
  have hIG : I ⊆ G := fun x hx => mem_erase.mpr ⟨fun h => hiI (h ▸ hx), mem_univ x⟩
  have hJG : J ⊆ G := fun x hx => mem_erase.mpr ⟨fun h => hiJ (h ▸ hx), mem_univ x⟩
  have hschur : (Z.submatrix (Subtype.val : I → H) (Subtype.val : J → H)) -
      (Matrix.of fun (x : I) (_ : Unit) => Z x i) * ⅟a * (Matrix.of fun (_ : Unit) (b : J) => Z i b)
      = (((shifted (Mmat D p H)).submatrix (Subtype.val : G → H) Subtype.val).map φw)⁻¹.submatrix
        (fun x : I => (⟨x.1, hIG x.2⟩ : G)) (fun y : J => (⟨y.1, hJG y.2⟩ : G)) := by
    ext x y
    have hinv := inv_submatrix_erase N hN i hZii ⟨x.1, hIG x.2⟩ ⟨y.1, hJG y.2⟩
    rw [show N.submatrix (Subtype.val : G → H) Subtype.val =
      ((shifted (Mmat D p H)).submatrix (Subtype.val : G → H) Subtype.val).map φw from rfl] at hinv
    simp only [submatrix_apply, Matrix.sub_apply, invOf_eq_nonsing_inv]
    rw [hinv, inv_subsingleton]
    simp [Matrix.mul_apply, a, Ring.inverse_eq_inv', hZN, mul_assoc]
  rw [hschur, lemma_5_2_restrict D p L H hfaith G I J hIG hJG hdisj hI,
    lemma_5_2 D p L H hfaith I J hdisj hI]

end Specific

end Hitting
