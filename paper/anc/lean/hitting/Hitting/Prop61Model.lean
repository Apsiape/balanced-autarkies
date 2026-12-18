import Hitting.Prop61Statement
import Hitting.FinitePersist
import Hitting.Ramsey

/-!
# Proposition 6.1: the finite models

The proof of Proposition 6.1 considers finite lists of requirements.  We index them by
`a = (F, Π) : Idx`, a finite set `F` of rational labels and a finite set `Π` of polynomial tests
(`Test`: an arity `r` and an integer polynomial on an `r × r` subarray).  `ModelAt b a Z pos Km`
says that `Z : ℚ → ℚ → K` (over some field `K`) satisfies the requirements of Proposition 6.1 that
only mention labels in `F` and tests in `Π`:

* `rank`: equation (1) for `I, J, i ⊆ F`;
* `supp`, `diag`, `eqs`: the local constraints (2) for `b`-sets `S ⊆ F` at labels `j ∈ F`, with the
  common position `pos`;
* `persist`: persistence for subarrays on `F' ⊆ F`, in the coefficient form of
  `aeval_updMat_eq_zero_iff`;
* `indisc`: order indiscernibility for the tests in `Π` on tuples from `F`.

This file builds such a model from a matrix `Z = (M + diag w)⁻¹` that satisfies (1) and (2) and a
set `Y` of labels homogeneous for the colourings (`model_of_homog`): the labels of `F` are sent
increasingly into `Y`.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset

/-- A polynomial test: an arity `r` and an integer polynomial in `r × r` entries. -/
abbrev Test := Σ r : ℕ, MvPolynomial (Fin r × Fin r) ℤ

/-- Indices of finite lists of requirements: finitely many labels and finitely many tests. -/
abbrev Idx := Finset ℚ × Finset Test

/-- The requirements indexed by `a` hold for `Z` with position `pos` and local solutions `Km`. -/
structure ModelAt (b : ℕ) (a : Idx) {K : Type*} [Field K] (Z : Matrix ℚ ℚ K) (pos : Fin b)
    (Km : Finset ℚ → Matrix ℚ ℚ K) : Prop where
  rank : ∀ I ⊆ a.1, ∀ J ⊆ a.1, Disjoint I J → ∀ i ∈ a.1, i ∉ I → i ∉ J →
    (Z.submatrix (Subtype.val : ↥(insert i I) → ℚ) (Subtype.val : ↥(insert i J) → ℚ)).rank =
      1 + (Z.submatrix (Subtype.val : ↥I → ℚ) (Subtype.val : ↥J → ℚ)).rank
  supp : ∀ S x y, Km S x y ≠ 0 → x ∈ S ∧ y ∈ S
  diag : ∀ S ⊆ a.1, ∀ hS : S.card = b,
    Km S (S.orderEmbOfFin hS pos) (S.orderEmbOfFin hS pos) = 1
  eqs : ∀ S ⊆ a.1, S.card = b → ∀ j ∈ a.1,
    ∑ x ∈ S, Z j x * Km S x j = 0 ∧ ∑ x ∈ S, Km S j x * Z x j = 0 ∧
      ∑ x ∈ S, ∑ y ∈ S, Z j x * Km S x y * Z y j = 0
  persist : ∀ F ⊆ a.1, ∀ (T : Finset ↥F) (P : MvPolynomial (↥F × ↥F) ℤ),
    aeval (fun xy : ↥F × ↥F => Z xy.1 xy.2) P = 0 →
      ∀ m, aeval (fun xy : ↥F × ↥F => Z xy.1 xy.2) (updCoeff T P m) = 0
  indisc : ∀ t ∈ a.2, ∀ x x' : Fin t.1 ↪o ℚ, (∀ k, x k ∈ a.1) → (∀ k, x' k ∈ a.1) →
    (aeval (fun xy : Fin t.1 × Fin t.1 => Z (x xy.1) (x xy.2)) t.2 = 0 ↔
      aeval (fun xy : Fin t.1 × Fin t.1 => Z (x' xy.1) (x' xy.2)) t.2 = 0)

section Helpers

/-- Increasing placement of a finite set of rationals into a large enough finite set. -/
lemma exists_strictMonoOn_into {β : Type*} [LinearOrder β] [Nonempty β] (F : Finset ℚ)
    (Y : Finset β) (h : F.card ≤ Y.card) :
    ∃ e : ℚ → β, StrictMonoOn e F ∧ ∀ x ∈ F, e x ∈ Y := by
  classical
  let φ : Fin F.card ↪o β := (Fin.castLEOrderEmb h).trans (Y.orderEmbOfFin rfl)
  refine ⟨fun x => if hx : x ∈ F then φ ((F.orderIsoOfFin rfl).symm ⟨x, hx⟩)
    else Classical.arbitrary β, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [mem_coe] at hx hy
    simp only [hx, hy, dite_true]
    apply φ.strictMono
    exact (F.orderIsoOfFin rfl).symm.strictMono (show (⟨x, hx⟩ : F) < ⟨y, hy⟩ from hxy)
  · intro x hx
    simp only [hx, dite_true, φ, RelEmbedding.coe_trans, Function.comp_apply]
    exact Y.orderEmbOfFin_mem rfl _

/-- Ranks of submatrices only depend on the sets of rows and columns. -/
lemma rank_submatrix_eq_of_range {κ κ' R : Type*} [Field R] {m m' n n' : Type*} [Fintype m]
    [Fintype m'] [Fintype n] [Fintype n'] (A : Matrix κ κ' R) (f : m → κ) (f' : m' → κ)
    (g : n → κ') (g' : n' → κ') (hf : Function.Injective f) (hf' : Function.Injective f')
    (hg : Function.Injective g) (hg' : Function.Injective g') (hrf : Set.range f = Set.range f')
    (hrg : Set.range g = Set.range g') : (A.submatrix f g).rank = (A.submatrix f' g').rank := by
  let τ : m ≃ m' := (Equiv.ofInjective f hf).trans
    ((Equiv.subtypeEquivProp hrf).trans (Equiv.ofInjective f' hf').symm)
  let ρ : n ≃ n' := (Equiv.ofInjective g hg).trans
    ((Equiv.subtypeEquivProp hrg).trans (Equiv.ofInjective g' hg').symm)
  have hτ : ∀ x, f' (τ x) = f x := fun x => by
    simp only [τ, Equiv.trans_apply, Equiv.apply_ofInjective_symm]
    rfl
  have hρ : ∀ x, g' (ρ x) = g x := fun x => by
    simp only [ρ, Equiv.trans_apply, Equiv.apply_ofInjective_symm]
    rfl
  have : A.submatrix f g = (A.submatrix f' g').submatrix τ ρ := by
    ext x y; simp [hτ, hρ]
  rw [this, rank_submatrix]

lemma orderEmbOfFin_image {β : Type*} [LinearOrder β] [DecidableEq β] (e : ℚ → β) (S : Finset ℚ)
    (he : StrictMonoOn e S) {k : ℕ} (hS : S.card = k) (hS' : (S.image e).card = k) (i : Fin k) :
    (S.image e).orderEmbOfFin hS' i = e (S.orderEmbOfFin hS i) := by
  have := orderEmbOfFin_unique hS' (f := fun i => e (S.orderEmbOfFin hS i))
    (fun i => mem_image_of_mem e (S.orderEmbOfFin_mem hS i))
    (fun i j hij => he (S.orderEmbOfFin_mem hS i) (S.orderEmbOfFin_mem hS j)
      ((S.orderEmbOfFin hS).strictMono hij))
  exact (congrFun this i).symm

variable {H R : Type*} [Fintype H] [DecidableEq H] [CommSemiring R]

lemma mul_apply_diag_supp (P Q : Matrix H H R) (A : Finset H)
    (hQ : ∀ x y, Q x y ≠ 0 → x ∈ A ∧ y ∈ A) (l : H) :
    (P * Q) l l = ∑ x ∈ A, P l x * Q x l := by
  rw [mul_apply]
  symm
  apply sum_subset (subset_univ A)
  intro x _ hx
  have : Q x l = 0 := by
    by_contra h; exact hx (hQ x l h).1
  rw [this, mul_zero]

lemma mul_apply_diag_supp' (P Q : Matrix H H R) (A : Finset H)
    (hQ : ∀ x y, Q x y ≠ 0 → x ∈ A ∧ y ∈ A) (l : H) :
    (Q * P) l l = ∑ x ∈ A, Q l x * P x l := by
  rw [mul_apply]
  symm
  apply sum_subset (subset_univ A)
  intro x _ hx
  have : Q l x = 0 := by
    by_contra h; exact hx (hQ l x h).2
  rw [this, zero_mul]

lemma mul_mul_apply_diag_supp (P Q R' : Matrix H H R) (A : Finset H)
    (hQ : ∀ x y, Q x y ≠ 0 → x ∈ A ∧ y ∈ A) (l : H) :
    (P * Q * R') l l = ∑ x ∈ A, ∑ y ∈ A, P l x * Q x y * R' y l := by
  rw [mul_apply]
  simp_rw [mul_apply, sum_mul]
  rw [sum_comm]
  symm
  calc ∑ x ∈ A, ∑ y ∈ A, P l x * Q x y * R' y l
      = ∑ x ∈ A, ∑ y, P l x * Q x y * R' y l := by
        apply sum_congr rfl
        intro x _
        apply sum_subset (subset_univ A)
        intro y _ hy
        have : Q x y = 0 := by
          by_contra h; exact hy (hQ x y h).2
        rw [this, mul_zero, zero_mul]
    _ = ∑ x, ∑ y, P l x * Q x y * R' y l := by
        apply sum_subset (subset_univ A)
        intro x _ hx
        apply sum_eq_zero
        intro y _
        have : Q x y = 0 := by
          by_contra h; exact hx (hQ x y h).1
        rw [this, mul_zero, zero_mul]

end Helpers

section Build

variable {H : Type} [Fintype H] [DecidableEq H] [LinearOrder H] [Nonempty H] {K : Type} [Field K]

local notation "Fw" => FractionRing (MvPolynomial H K)

/-- **A finite model from a homogeneous label set**: place the labels of `F`
increasingly into a set `Y` that is homogeneous for the position colouring and the test
colourings. -/
theorem model_of_homog (b : ℕ) (a : Idx) (M : Matrix H H K)
    (iS : Finset H → H) (KS : Finset H → Matrix H H Fw)
    (hKS : ∀ S : Finset H, S.card = b → iS S ∈ S ∧ (∀ x y, KS S x y ≠ 0 → x ∈ S ∧ y ∈ S) ∧
      KS S (iS S) (iS S) = 1 ∧ (∀ j, (Zw M * KS S) j j = 0) ∧ (∀ j, (KS S * Zw M) j j = 0) ∧
      (∀ l, (Zw M * KS S * Zw M) l l = 0))
    (heq1 : ∀ I J : Finset H, Disjoint I J → I.card ≤ a.1.card → ∀ i, i ∉ I → i ∉ J →
      ((Zw M).submatrix (Subtype.val : ↥(insert i I) → H)
        (Subtype.val : ↥(insert i J) → H)).rank =
        1 + ((Zw M).submatrix (Subtype.val : ↥I → H) (Subtype.val : ↥J → H)).rank)
    (Y : Finset H) (hY : a.1.card ≤ Y.card) (p₀ : Fin b)
    (hpos : ∀ S ⊆ Y, ∀ hS : S.card = b, iS S = S.orderEmbOfFin hS p₀)
    (htest : ∀ t ∈ a.2, ∀ A ⊆ Y, ∀ A' ⊆ Y, ∀ (hA : A.card = t.1) (hA' : A'.card = t.1),
      (aeval (fun xy : Fin t.1 × Fin t.1 =>
          Zw M (A.orderEmbOfFin hA xy.1) (A.orderEmbOfFin hA xy.2)) t.2 = 0 ↔
        aeval (fun xy : Fin t.1 × Fin t.1 =>
          Zw M (A'.orderEmbOfFin hA' xy.1) (A'.orderEmbOfFin hA' xy.2)) t.2 = 0)) :
    ∃ (Z : Matrix ℚ ℚ Fw) (Km : Finset ℚ → Matrix ℚ ℚ Fw), ModelAt b a Z p₀ Km := by
  classical
  obtain ⟨e, he, heY⟩ := exists_strictMonoOn_into a.1 Y hY
  have hinj : Set.InjOn e a.1 := he.injOn
  let Z : Matrix ℚ ℚ Fw := Matrix.of fun q r => Zw M (e q) (e r)
  let Km : Finset ℚ → Matrix ℚ ℚ Fw := fun S => Matrix.of fun x y =>
    if S ⊆ a.1 ∧ S.card = b ∧ x ∈ S ∧ y ∈ S then KS (S.image e) (e x) (e y) else 0
  have hcard : ∀ S ⊆ a.1, (S.image e).card = S.card := fun S hS =>
    card_image_of_injOn (hinj.mono (coe_subset.mpr hS))
  have hmemimg : ∀ S ⊆ a.1, ∀ x ∈ a.1, e x ∈ S.image e → x ∈ S := by
    intro S hS x hx hxe
    obtain ⟨x', hx', hxx'⟩ := mem_image.mp hxe
    rwa [← hinj (hS hx') hx hxx']
  have hKm : ∀ S ⊆ a.1, S.card = b → ∀ x ∈ a.1, ∀ y ∈ a.1,
      Km S x y = KS (S.image e) (e x) (e y) := by
    intro S hS hSb x hx y hy
    by_cases hxy : x ∈ S ∧ y ∈ S
    · simp [Km, hS, hSb, hxy]
    · have h0 : Km S x y = 0 := by
        simp only [Km, of_apply]
        rw [ite_eq_right]
        intro h; exact absurd ⟨h.2.2.1, h.2.2.2⟩ hxy
      rw [h0]
      symm
      by_contra hne
      have := ((hKS (S.image e) ((hcard S hS).trans hSb)).2.1 _ _ hne)
      exact hxy ⟨hmemimg S hS x hx this.1, hmemimg S hS y hy this.2⟩
  have hinjS : ∀ S ⊆ a.1, Function.Injective (fun x : ↥S => e x) := by
    intro S hS x y hxy
    exact Subtype.ext (hinj (hS x.2) (hS y.2) hxy)
  have hrange : ∀ S ⊆ a.1, Set.range (fun x : ↥S => e x) =
      Set.range (Subtype.val : ↥(S.image e) → H) := by
    intro S _
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨⟨e x, mem_image_of_mem e hx⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
  have hrank : ∀ I ⊆ a.1, ∀ J ⊆ a.1,
      (Z.submatrix (Subtype.val : ↥I → ℚ) (Subtype.val : ↥J → ℚ)).rank =
        ((Zw M).submatrix (Subtype.val : ↥(I.image e) → H)
          (Subtype.val : ↥(J.image e) → H)).rank := by
    intro I hI J hJ
    exact rank_submatrix_eq_of_range (Zw M) _ _ _ _ (hinjS I hI) Subtype.val_injective
      (hinjS J hJ) Subtype.val_injective (hrange I hI) (hrange J hJ)
  refine ⟨Z, Km, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- rank
    intro I hI J hJ hIJ i hi hiI hiJ
    have hiI' : insert i I ⊆ a.1 := insert_subset hi hI
    have hiJ' : insert i J ⊆ a.1 := insert_subset hi hJ
    rw [hrank _ hiI' _ hiJ', hrank I hI J hJ, image_insert, image_insert]
    apply heq1
    · rw [disjoint_left]
      intro y hyI hyJ
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hyI
      exact disjoint_left.mp hIJ hx (hmemimg J hJ x (hI hx) hyJ)
    · exact (card_image_le).trans (card_le_card hI)
    · exact fun h => hiI (hmemimg I hI i hi h)
    · exact fun h => hiJ (hmemimg J hJ i hi h)
  · -- supp
    intro S x y h
    simp only [Km, of_apply] at h
    split_ifs at h with hc
    · exact ⟨hc.2.2.1, hc.2.2.2⟩
    · exact absurd rfl h
  · -- diag
    intro S hS hSb
    have hS' : (S.image e).card = b := (hcard S hS).trans hSb
    have hmem := S.orderEmbOfFin_mem hSb p₀
    rw [hKm S hS hSb _ (hS hmem) _ (hS hmem), ← orderEmbOfFin_image e S
      (he.mono (coe_subset.mpr hS)) hSb hS', ← hpos (S.image e)
      (fun y hy => by obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact heY x (hS hx)) hS']
    exact (hKS _ hS').2.2.1
  · -- eqs
    intro S hS hSb j hj
    have hS' : (S.image e).card = b := (hcard S hS).trans hSb
    obtain ⟨-, hsupp, -, hZK, hKZ, hZKZ⟩ := hKS (S.image e) hS'
    have hinjS' : ∀ x ∈ S, ∀ y ∈ S, e x = e y → x = y :=
      fun x hx y hy hxy => hinj (hS hx) (hS hy) hxy
    refine ⟨?_, ?_, ?_⟩
    · calc ∑ x ∈ S, Z j x * Km S x j
          = ∑ x ∈ S, Zw M (e j) (e x) * KS (S.image e) (e x) (e j) :=
            sum_congr rfl fun x hx => by rw [hKm S hS hSb x (hS hx) j hj]; rfl
        _ = ∑ y ∈ S.image e, Zw M (e j) y * KS (S.image e) y (e j) :=
            (sum_image (f := fun y => Zw M (e j) y * KS (S.image e) y (e j)) hinjS').symm
        _ = 0 := by rw [← mul_apply_diag_supp _ _ _ hsupp]; exact hZK _
    · calc ∑ x ∈ S, Km S j x * Z x j
          = ∑ x ∈ S, KS (S.image e) (e j) (e x) * Zw M (e x) (e j) :=
            sum_congr rfl fun x hx => by rw [hKm S hS hSb j hj x (hS hx)]; rfl
        _ = ∑ y ∈ S.image e, KS (S.image e) (e j) y * Zw M y (e j) :=
            (sum_image (f := fun y => KS (S.image e) (e j) y * Zw M y (e j)) hinjS').symm
        _ = 0 := by rw [← mul_apply_diag_supp' _ _ _ hsupp]; exact hKZ _
    · calc ∑ x ∈ S, ∑ y ∈ S, Z j x * Km S x y * Z y j
          = ∑ x ∈ S, ∑ y ∈ S, Zw M (e j) (e x) * KS (S.image e) (e x) (e y) *
              Zw M (e y) (e j) :=
            sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
              rw [hKm S hS hSb x (hS hx) y (hS hy)]; rfl
        _ = ∑ x ∈ S.image e, ∑ y ∈ S.image e, Zw M (e j) x * KS (S.image e) x y *
              Zw M y (e j) := by
            rw [sum_image (f := fun x => ∑ y ∈ S.image e, Zw M (e j) x * KS (S.image e) x y *
              Zw M y (e j)) hinjS']
            exact sum_congr rfl fun x _ => (sum_image (f := fun y => Zw M (e j) (e x) *
              KS (S.image e) (e x) y * Zw M y (e j)) hinjS').symm
        _ = 0 := by rw [← mul_mul_apply_diag_supp _ _ _ _ hsupp]; exact hZKZ _
  · -- persist
    intro F' _ T P hP m
    have h := persistence_sub_coeff M (fun x : ↥F' => e x.1) T P
      (by rw [aeval_int_eq_eval₂] at hP ⊢; exact hP) m
    rw [aeval_int_eq_eval₂] at h ⊢
    exact h
  · -- indisc
    intro t ht x x' hx hx'
    have hsm : ∀ y : Fin t.1 ↪o ℚ, (∀ k, y k ∈ a.1) → StrictMono (fun k => e (y k)) :=
      fun y hy i j hij => he (hy i) (hy j) (y.strictMono hij)
    have himg : ∀ y : Fin t.1 ↪o ℚ, (∀ k, y k ∈ a.1) →
        (univ.image fun k => e (y k)).card = t.1 := by
      intro y hy
      rw [card_image_of_injective _ (hsm y hy).injective, card_univ, Fintype.card_fin]
    have hsub : ∀ y : Fin t.1 ↪o ℚ, (∀ k, y k ∈ a.1) → (univ.image fun k => e (y k)) ⊆ Y := by
      intro y hy z hz
      obtain ⟨k, -, rfl⟩ := mem_image.mp hz
      exact heY _ (hy k)
    have hemb : ∀ y : Fin t.1 ↪o ℚ, ∀ hy : (∀ k, y k ∈ a.1),
        (fun k => e (y k)) = ⇑((univ.image fun k => e (y k)).orderEmbOfFin (himg y hy)) :=
      fun y hy => orderEmbOfFin_unique (himg y hy)
        (fun k => mem_image_of_mem _ (mem_univ k)) (hsm y hy)
    have := htest t ht _ (hsub x hx) _ (hsub x' hx') (himg x hx) (himg x' hx')
    rw [← hemb x hx, ← hemb x' hx', aeval_int_eq_eval₂, aeval_int_eq_eval₂] at this
    rw [aeval_int_eq_eval₂, aeval_int_eq_eval₂]
    exact this

end Build

end Hitting
