import Autarkies.CubeSum
import Autarkies.TheoremBStatement
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Complementary minors of `D + diag t` as cube sums

For `B(t) = D + diag(t)` (indexed by a finite type `N`) and sets `Φ, J ⊆ N` we consider the
*atom* `A(Φ, J) = ∑_{S ⊇ J} ∏_{k ∈ Φ} ∑_{w ∈ S} B_{wk}`: the cube sum of the columns of `B`
indexed by `Φ`, with the bits of `J` pinned to one.  When `|Φ| + |J| = |N|` this is (in
characteristic two) the complementary minor of `B(t)` with rows `J` and columns `N \ Φ`
deleted.  We prove:

* `atom_eq_zero_of_lt`: `A(Φ, J) = 0` when `|Φ| + |J| < |N|` (fewer factors than free bits);
* `tAbsorb`: multiplying a minor by diagonal variables `t_k` with `k` a deleted row and a
  deleted column stays in the span of minors with at most as many deletions;
* `atom_eq_det`: for `N = Fin n`, square atoms are determinants of submatrices of `B(t)`, so
  `atomSpan D d ⊆ 𝒱_d(D)` (`atomSpan_le_Vspace`).
-/

namespace Autarkies

open Finset MvPolynomial

section General

variable {N K : Type*} [Fintype N] [DecidableEq N] [CommRing K] [CharP K 2]

/-- `B(t) = D + diag(t)` over an arbitrary finite index type. -/
noncomputable def Bm (D : Matrix N N K) : Matrix N N (MvPolynomial N K) :=
  D.map C + Matrix.diagonal X

lemma Bm_apply (D : Matrix N N K) (w e : N) :
    Bm D w e = C (D w e) + if w = e then X e else 0 := by
  by_cases h : w = e
  · subst h; simp [Bm]
  · simp [Bm, h]

/-- The atom `A(Φ, J) = ∑_{S ⊇ J} ∏_{k ∈ Φ} ∑_{w ∈ S} B_{wk}`. -/
noncomputable def atom (D : Matrix N N K) (Φ J : Finset N) : MvPolynomial N K :=
  ∑ S ∈ univ.filter (fun S : Finset N => J ⊆ S), ∏ k ∈ Φ, ∑ w ∈ S, Bm D w k

/-- Coefficient table presenting an atom as a cube sum of affine factors. -/
noncomputable def atomCoeff (D : Matrix N N K) (Φ : Finset N) :
    N → Option N → MvPolynomial N K :=
  fun k o => if k ∈ Φ then o.elim 0 (fun w => Bm D w k) else o.elim 1 (fun _ => 0)

lemma atom_eq_cube (D : Matrix N N K) (Φ J : Finset N) :
    atom D Φ J = ∑ S ∈ univ.filter (fun S : Finset N => J ⊆ S),
      ∏ k, affVal (atomCoeff D Φ) k S := by
  unfold atom
  refine sum_congr rfl fun S _ => ?_
  rw [← prod_filter_mul_prod_filter_not univ (· ∈ Φ)]
  have h1 : ∏ k ∈ univ.filter (· ∈ Φ), affVal (atomCoeff D Φ) k S =
      ∏ k ∈ Φ, ∑ w ∈ S, Bm D w k := by
    rw [filter_mem_eq_inter, univ_inter]
    refine prod_congr rfl fun k hk => ?_
    simp [affVal, atomCoeff, hk]
  have h2 : ∏ k ∈ univ.filter (· ∉ Φ), affVal (atomCoeff D Φ) k S = 1 :=
    prod_eq_one fun k hk => by simp [affVal, atomCoeff, (mem_filter.1 hk).2]
  rw [h1, h2, mul_one]

/-- The atom as a sum over assignments (the cube-sum lemma with pinned bits). -/
lemma atom_eq_assign (D : Matrix N N K) (Φ J : Finset N) :
    atom D Φ J = ∑ f ∈ univ.filter (fun f : N → Option N => J ∪ supplied f = univ),
      ∏ k, atomCoeff D Φ k (f k) := by
  rw [atom_eq_cube, cubeSum_pinned]

/-- A nonzero term of the assignment expansion of an atom: factors outside `Φ` take their
constant, factors in `Φ` supply bits. -/
lemma atomCoeff_prod_ne_zero {D : Matrix N N K} {Φ : Finset N} {f : N → Option N}
    (h : ∏ k, atomCoeff D Φ k (f k) ≠ 0) :
    (∀ k, k ∉ Φ → f k = none) ∧ (∀ k ∈ Φ, (f k).isSome) := by
  constructor
  · intro k hk
    by_contra hne
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
    exact h (prod_eq_zero (mem_univ k) (by simp [atomCoeff, hk, hw]))
  · intro k hk
    by_contra hne
    simp only [Option.not_isSome_iff_eq_none] at hne
    exact h (prod_eq_zero (mem_univ k) (by simp [atomCoeff, hk, hne]))

lemma supplied_subset_image {Φ : Finset N} {f : N → Option N} (hf : ∀ k, k ∉ Φ → f k = none) :
    supplied f ⊆ Φ.biUnion fun k => (f k).toFinset := by
  intro w hw
  obtain ⟨k, hk⟩ := (mem_filter.1 hw).2
  have hkΦ : k ∈ Φ := by by_contra h; rw [hf k h] at hk; simp at hk
  exact mem_biUnion.2 ⟨k, hkΦ, by simp [hk]⟩

/-- Fewer factors than free bits: the atom vanishes. -/
theorem atom_eq_zero_of_lt (D : Matrix N N K) {Φ J : Finset N}
    (h : Φ.card + J.card < Fintype.card N) : atom D Φ J = 0 := by
  rw [atom_eq_assign]
  refine sum_eq_zero fun f hf => ?_
  by_contra hne
  obtain ⟨h1, _⟩ := atomCoeff_prod_ne_zero hne
  have hJ := (mem_filter.1 hf).2
  have hc : Fintype.card N ≤ J.card + (supplied f).card := by
    rw [← card_univ, ← hJ]; exact card_union_le _ _
  have hs := (card_le_card (supplied_subset_image h1)).trans card_biUnion_le
  have hs2 : ∑ k ∈ Φ, ((f k).toFinset).card ≤ ∑ _k ∈ Φ, 1 :=
    sum_le_sum fun k _ => by cases f k <;> simp
  simp at hs2
  omega

/-- The span of square atoms with at most `d` pinned bits. -/
noncomputable def atomSpan (D : Matrix N N K) (d : ℕ) : Submodule K (MvPolynomial N K) :=
  Submodule.span K {f | ∃ Φ J : Finset N, Φ.card + J.card = Fintype.card N ∧ J.card ≤ d ∧
    f = atom D Φ J}

lemma atom_mem_atomSpan (D : Matrix N N K) {d : ℕ} {Φ J : Finset N}
    (h : Φ.card + J.card ≤ Fintype.card N) (hd : J.card ≤ d) : atom D Φ J ∈ atomSpan D d := by
  rcases lt_or_eq_of_le h with h | h
  · rw [atom_eq_zero_of_lt D h]; exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨Φ, J, h, hd, rfl⟩

lemma sum_supersets_ite {R : Type*} [AddCommMonoid R] (T : Finset N) (w : N)
    (g : Finset N → R) :
    ∑ S ∈ univ.filter (fun S : Finset N => T ⊆ S), (if w ∈ S then g S else 0) =
      ∑ S ∈ univ.filter (fun S : Finset N => insert w T ⊆ S), g S := by
  rw [← sum_filter, filter_filter]
  congr 1; ext S; simp [insert_subset_iff, and_comm]

/-- Laplace expansion of an atom along an added column `k`:
`A(Φ ∪ {k}, T) = ∑_w B_{wk} A(Φ, T ∪ {w})`. -/
lemma atom_insert_col (D : Matrix N N K) {Φ : Finset N} (T : Finset N) {k : N} (hk : k ∉ Φ) :
    atom D (insert k Φ) T = ∑ w, Bm D w k * atom D Φ (insert w T) := by
  unfold atom
  have h1 : ∀ S : Finset N, ∏ k' ∈ insert k Φ, ∑ w ∈ S, Bm D w k' =
      ∑ w, if w ∈ S then Bm D w k * ∏ k' ∈ Φ, ∑ w ∈ S, Bm D w k' else 0 := by
    intro S
    rw [prod_insert hk, sum_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_supersets_ite, mul_sum]

/-- One step of absorption: for `k ∈ J \ Φ`,
`t_k A(Φ, J) = A(Φ ∪ {k}, J \ {k}) - ∑_w D_{wk} A(Φ, (J \ {k}) ∪ {w})`. -/
lemma X_mul_atom (D : Matrix N N K) {Φ J : Finset N} {k : N} (hkJ : k ∈ J) (hkΦ : k ∉ Φ) :
    X k * atom D Φ J = atom D (insert k Φ) (J.erase k) -
      ∑ w, C (D w k) * atom D Φ (insert w (J.erase k)) := by
  rw [atom_insert_col D _ hkΦ, eq_sub_iff_add_eq]
  simp_rw [Bm_apply, add_mul, sum_add_distrib]
  rw [add_comm]
  congr 1
  simp_rw [ite_mul, zero_mul]
  rw [sum_ite_eq' univ k]; simp [insert_erase hkJ]

/-- **Absorption of diagonal variables.**  If `Z ⊆ J \ Φ` (each `t_k` with `k` a deleted row and a
deleted column), then `(∏_{k ∈ Z} t_k) · A(Φ, J)` lies in the span of square atoms with at most
`|J|` pinned bits. -/
theorem tAbsorb (D : Matrix N N K) (d : ℕ) :
    ∀ Z : Finset N, ∀ Φ J : Finset N, Φ.card + J.card ≤ Fintype.card N → J.card ≤ d →
      Z ⊆ J \ Φ → (∏ k ∈ Z, (X k : MvPolynomial N K)) * atom D Φ J ∈ atomSpan D d := by
  intro Z
  induction Z using Finset.induction_on with
  | empty => intro Φ J h hd _; simpa using atom_mem_atomSpan D h hd
  | insert k Z hkZ ih =>
    intro Φ J h hd hZ
    have hk : k ∈ J \ Φ := hZ (mem_insert_self _ _)
    obtain ⟨hkJ, hkΦ⟩ := mem_sdiff.1 hk
    have e1 : (∏ k' ∈ insert k Z, (X k' : MvPolynomial N K)) * atom D Φ J =
        (∏ k' ∈ Z, (X k' : MvPolynomial N K)) * (X k * atom D Φ J) := by
      rw [prod_insert hkZ]; ring
    rw [e1, X_mul_atom D hkJ hkΦ, mul_sub, mul_sum]
    have hZ' : Z ⊆ J \ Φ := (subset_insert _ _).trans hZ
    have hcardJ : (J.erase k).card + 1 = J.card := card_erase_add_one hkJ
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun w _ => ?_)
    · refine ih _ _ ?_ ?_ ?_
      · rw [card_insert_of_notMem hkΦ]; omega
      · omega
      · intro z hz
        have := hZ' hz
        refine mem_sdiff.2 ⟨mem_erase.2 ⟨fun h => hkZ (h ▸ hz), (mem_sdiff.1 this).1⟩, ?_⟩
        rw [mem_insert, not_or]; exact ⟨fun h => hkZ (h ▸ hz), (mem_sdiff.1 this).2⟩
    · have e2 : (∏ k' ∈ Z, (X k' : MvPolynomial N K)) *
          (C (D w k) * atom D Φ (insert w (J.erase k))) =
          D w k • ((∏ k' ∈ Z, (X k' : MvPolynomial N K)) * atom D Φ (insert w (J.erase k))) := by
        rw [smul_eq_C_mul]; ring
      rw [e2]
      have hc := card_insert_le w (J.erase k)
      refine Submodule.smul_mem _ _ (ih _ _ (by omega) (by omega) ?_)
      intro z hz
      have := hZ' hz
      exact mem_sdiff.2 ⟨mem_insert_of_mem (mem_erase.2 ⟨fun h => hkZ (h ▸ hz),
        (mem_sdiff.1 this).1⟩), (mem_sdiff.1 this).2⟩

end General

section FinN

variable {K : Type*} [Field K] [CharP K 2] {n : ℕ}

omit [CharP K 2] in
lemma Bm_eq_Bmat (D : Matrix (Fin n) (Fin n) K) : Bm D = TB.Bmat D := rfl

lemma sign_smul_charTwo {q : ℕ} (σ : Equiv.Perm (Fin q)) (x : MvPolynomial (Fin n) K) :
    Equiv.Perm.sign σ • x = x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
  · rw [h, Units.neg_smul, one_smul, CharTwo.neg_eq]

/-- **Square atoms are complementary minors.**  If `|Φ| = q = |N \ J|`, the atom `A(Φ, J)` is the
determinant of the submatrix of `B(t)` with rows `N \ J` and columns `Φ` (both kept in
increasing order). -/
theorem atom_eq_det (D : Matrix (Fin n) (Fin n) K) {Φ J : Finset (Fin n)} {q : ℕ}
    (hΦ : Φ.card = q) (hJ : Jᶜ.card = q) :
    atom D Φ J = ((TB.Bmat D).submatrix (Jᶜ.orderEmbOfFin hJ) (Φ.orderEmbOfFin hΦ)).det := by
  let eΦ := Φ.orderIsoOfFin hΦ
  let eJ := Jᶜ.orderIsoOfFin hJ
  have hcΦ : ∀ a, (Φ.orderEmbOfFin hΦ a : Fin n) = (eΦ a : Fin n) := fun a => rfl
  have hcJ : ∀ a, (Jᶜ.orderEmbOfFin hJ a : Fin n) = (eJ a : Fin n) := fun a => rfl
  rw [Matrix.det_apply, atom_eq_assign]
  simp_rw [sign_smul_charTwo]
  -- the assignment attached to a permutation
  let fσ : Equiv.Perm (Fin q) → Fin n → Option (Fin n) := fun σ k =>
    if hk : k ∈ Φ then some (eJ (σ (eΦ.symm ⟨k, hk⟩)) : Fin n) else none
  have hprod : ∀ σ : Equiv.Perm (Fin q),
      ∏ a, (TB.Bmat D).submatrix (Jᶜ.orderEmbOfFin hJ) (Φ.orderEmbOfFin hΦ) (σ a) a =
        ∏ k, atomCoeff D Φ k (fσ σ k) := by
    intro σ
    rw [← prod_subset (subset_univ Φ) (fun k _ hk => by simp [atomCoeff, fσ, hk]),
      ← prod_coe_sort Φ]
    rw [← (eΦ.toEquiv).prod_comp]
    refine prod_congr rfl fun a _ => ?_
    have h1 : fσ σ (eΦ a) = some (eJ (σ a) : Fin n) := by
      simp only [fσ, (eΦ a).2, dite_true, Subtype.coe_eta, OrderIso.symm_apply_apply]
    rw [OrderIso.coe_toEquiv, h1, Matrix.submatrix_apply, hcΦ, hcJ]
    simp only [atomCoeff, (eΦ a).2, ite_true, Option.elim, Bm_eq_Bmat]
  symm
  refine sum_bij_ne_zero (fun σ _ _ => fσ σ) ?_ ?_ ?_ (fun σ _ _ => hprod σ)
  · -- the assignment supplies every bit outside `J`
    intro σ _ _
    refine mem_filter.2 ⟨mem_univ _, eq_univ_of_forall fun w => ?_⟩
    by_cases hw : w ∈ J
    · exact mem_union_left _ hw
    · refine mem_union_right _ (mem_supplied.2 ?_)
      have hwc : w ∈ Jᶜ := mem_compl.2 hw
      set b := eJ.symm ⟨w, hwc⟩
      set a := σ.symm b
      refine ⟨(eΦ a : Fin n), ?_⟩
      simp only [fσ, (eΦ a).2, dite_true]
      simp [a, b]
  · intro σ _ _ τ _ _ h
    refine Equiv.ext fun a => ?_
    have := congrFun h (eΦ a)
    simp only [fσ, (eΦ a).2, dite_true, Option.some.injEq, Subtype.coe_eta,
      OrderIso.symm_apply_apply] at this
    exact eJ.injective (Subtype.ext this)
  · intro f hf hne
    obtain ⟨hnone, hsome⟩ := atomCoeff_prod_ne_zero hne
    have hcov := (mem_filter.1 hf).2
    let val : Fin n → Fin n := fun k => (f k).getD k
    have hfk : ∀ k ∈ Φ, f k = some (val k) := fun k hk => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hsome k hk); simp [val, hw]
    -- the supplied bits are exactly `Jᶜ`
    have hsup : supplied f ⊆ Φ.image val := by
      intro w hw
      obtain ⟨k, hk⟩ := mem_supplied.1 hw
      have hkΦ : k ∈ Φ := by by_contra h; rw [hnone k h] at hk; simp at hk
      rw [hfk k hkΦ] at hk
      exact mem_image.2 ⟨k, hkΦ, Option.some.inj hk⟩
    have hJsub : Jᶜ ⊆ supplied f := by
      intro w hw
      have : w ∈ J ∪ supplied f := hcov ▸ mem_univ w
      rcases mem_union.1 this with h | h
      · exact absurd h (mem_compl.1 hw)
      · exact h
    have himg : Φ.image val = Jᶜ := by
      symm
      refine eq_of_subset_of_card_le (hJsub.trans hsup) ?_
      rw [hJ, ← hΦ]; exact card_image_le
    have hinj : Set.InjOn val Φ := by
      apply card_image_iff.1; rw [himg, hJ, hΦ]
    have hvalJ : ∀ k ∈ Φ, val k ∈ Jᶜ := fun k hk => himg ▸ mem_image_of_mem val hk
    let g : Fin q → Fin q := fun a => eJ.symm ⟨val (eΦ a), hvalJ _ (eΦ a).2⟩
    have hg : Function.Injective g := by
      intro a b hab
      have := congrArg (fun x => (eJ x : Fin n)) hab
      simp only [g, OrderIso.apply_symm_apply] at this
      exact eΦ.injective (Subtype.ext (hinj (eΦ a).2 (eΦ b).2 this))
    let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
    have hfσ : fσ σ = f := by
      funext k
      by_cases hk : k ∈ Φ
      · simp only [fσ, hk, dite_true, σ, Equiv.ofBijective_apply, g, OrderIso.apply_symm_apply,
          hfk k hk]
      · simp only [fσ, hk, dite_false, hnone k hk]
    refine ⟨σ, mem_univ _, ?_, hfσ⟩
    rw [hprod σ, hfσ]; exact hne

/-- The span of square atoms with at most `d` pinned bits lies in `𝒱_d(D)`. -/
theorem atomSpan_le_Vspace (D : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    atomSpan D d ≤ TB.Vspace D d := by
  refine Submodule.span_le.2 ?_
  rintro f ⟨Φ, J, hsq, hd, rfl⟩
  have hJ : Jᶜ.card = Φ.card := by rw [card_compl, Fintype.card_fin] at *; omega
  rw [atom_eq_det D rfl hJ]
  refine Submodule.subset_span ⟨Φ.card, _, _, (Jᶜ.orderEmbOfFin hJ).strictMono,
    (Φ.orderEmbOfFin rfl).strictMono, ?_, rfl⟩
  rw [Fintype.card_fin] at hsq; omega

end FinN

end Autarkies
