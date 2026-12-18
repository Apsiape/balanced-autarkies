import Hitting.Defs

/-!
# Laplace expansion along constant rows, as a span statement (characteristic two)

If some rows of a square matrix have entries in a coefficient ring `A`, expanding along them shows
that the determinant is an `A`-linear combination of the complementary (generalized) minors.
We only need this span form, which avoids the bookkeeping of the exact Laplace or Cauchy-Binet
formulas.  It is the "expanding minors ... by Cauchy-Binet" step in Section 5.1.

The main application is `det_bordered_mem_Vspace`: a determinant
`det [[C, P], [Q, M + diag v]]` with a constant border of size `k ≤ d` lies in `𝒱_d(M)`.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix Finset

section LaplaceSpan

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] [CharP R 2]
variable {γ ρ : Type*} [Fintype γ] [DecidableEq γ] [Fintype ρ] [DecidableEq ρ]

/-- Expansion along the constant rows `inl g`. -/
theorem det_mem_span_of_const_rows (N : Matrix (γ ⊕ ρ) (γ ⊕ ρ) R) (c : γ → γ ⊕ ρ → A)
    (hN : ∀ g j, N (Sum.inl g) j = algebraMap A R (c g j)) :
    N.det ∈ Submodule.span A
      (Set.range fun g' : ρ → γ ⊕ ρ => (N.submatrix Sum.inr g').det) := by
  classical
  let A' : γ ⊕ ρ → Finset (γ ⊕ ρ) := fun a => Sum.elim (fun _ => univ) (fun r => {Sum.inr r}) a
  let gg : γ ⊕ ρ → γ ⊕ ρ → (γ ⊕ ρ → R) := fun a j =>
    Sum.elim (fun g => algebraMap A R (c g j) • Pi.single j 1) (fun r => N (Sum.inr r)) a
  have hrows : (fun a => ∑ j ∈ A' a, gg a j) = (N : (γ ⊕ ρ) → (γ ⊕ ρ → R)) := by
    funext a
    cases a with
    | inl g =>
      funext j'
      simp only [A', gg, Sum.elim_inl, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true, hN]
    | inr r => simp [A', gg]
  have hdet : N.det = ∑ f ∈ Fintype.piFinset A', detRowAlternating (fun a => gg a (f a)) := by
    have := (detRowAlternating : (γ ⊕ ρ → R) [⋀^(γ ⊕ ρ)]→ₗ[R] R).map_sum_finset gg A'
    rw [hrows] at this
    exact this
  rw [hdet]
  refine Submodule.sum_mem _ fun f hf => ?_
  have hfr : ∀ r, f (Sum.inr r) = Sum.inr r := fun r => by
    simpa [A'] using (Fintype.mem_piFinset.mp hf) (Sum.inr r)
  let s : γ ⊕ ρ → R := Sum.elim (fun g => algebraMap A R (c g (f (Sum.inl g)))) (fun _ => 1)
  let Nf : Matrix (γ ⊕ ρ) (γ ⊕ ρ) R :=
    fun a => Sum.elim (fun g => Pi.single (f (Sum.inl g)) 1) (fun r => N (Sum.inr r)) a
  have hsm : (fun a => gg a (f a)) = fun a => s a • Nf a := by
    funext a
    cases a with
    | inl g => simp [gg, s, Nf]
    | inr r => simp [gg, s, Nf]
  rw [hsm]
  have hms := (detRowAlternating : (γ ⊕ ρ → R) [⋀^(γ ⊕ ρ)]→ₗ[R] R).map_smul_univ s
    (fun a => Nf a)
  rw [hms]
  have hprod : ∏ a, s a = algebraMap A R (∏ g, c g (f (Sum.inl g))) := by
    simp [s, Fintype.prod_sum_type, map_prod]
  rw [hprod, algebraMap_smul]
  apply Submodule.smul_mem
  change Nf.det ∈ _
  by_cases hinj : Function.Injective (fun g => f (Sum.inl g))
  · set φ : γ → γ ⊕ ρ := fun g => f (Sum.inl g)
    have hcard : Fintype.card ρ = Fintype.card {x // x ∉ Set.range φ} := by
      rw [Fintype.card_subtype_compl, Fintype.card_sum, Set.card_range_of_injective hinj]
      omega
    let e1 : γ ≃ Set.range φ := Equiv.ofInjective φ hinj
    let e2 : ρ ≃ {x // x ∉ Set.range φ} := Fintype.equivOfCardEq hcard
    let σr : γ ⊕ ρ ≃ γ ⊕ ρ := (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ Set.range φ))
    have hblock := det_eq_of_unit_cols Nfᵀ σr (Equiv.refl _) (by
      intro g i
      show Nf (Sum.inl g) i = if i = σr (Sum.inl g) then 1 else 0
      simp [Nf, σr, e1, φ, Pi.single_apply])
    rw [← det_transpose, hblock, ← det_transpose]
    exact Submodule.subset_span ⟨fun r => σr (Sum.inr r), rfl⟩
  · obtain ⟨g1, g2, h12, hne⟩ : ∃ g1 g2, f (Sum.inl g1) = f (Sum.inl g2) ∧ g1 ≠ g2 := by
      by_contra! h
      exact hinj fun a b hab => h a b hab
    rw [det_zero_of_row_eq (fun h => hne (Sum.inl_injective h)) (by simp [Nf, h12])]
    exact zero_mem _

/-- Expansion along constant columns indexed through an equivalence `σ : γ ⊕ ρ ≃ α`. -/
theorem det_mem_span_of_const_cols {α : Type*} [Fintype α] [DecidableEq α]
    (N : Matrix α α R) (σ : γ ⊕ ρ ≃ α) (c : γ → α → A)
    (hN : ∀ i g, N i (σ (Sum.inl g)) = algebraMap A R (c g i)) :
    N.det ∈ Submodule.span A
      (Set.range fun f' : ρ → α => (N.submatrix f' (fun r => σ (Sum.inr r))).det) := by
  classical
  have h1 : N.det = ((N.submatrix σ σ)ᵀ).det := by rw [det_transpose, det_submatrix_equiv_self]
  rw [h1]
  have h2 := det_mem_span_of_const_rows (N.submatrix σ σ)ᵀ (fun g j => c g (σ j)) (by
    intro g j; simp [hN])
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨g', rfl⟩
  refine ⟨fun r => σ (g' r), ?_⟩
  show (N.submatrix _ _).det = ((N.submatrix σ σ)ᵀ.submatrix Sum.inr g').det
  rw [← det_transpose]
  rfl

end LaplaceSpan

variable {S : Type*} [Fintype S] [DecidableEq S] [LinearOrder S] {F : Type*} [Field F]

/-- A generalized minor of `B(v) = M + diag v` with at most `d` rows missing lies in `𝒱_d(M)`. -/
theorem det_submatrix_mem_Vspace [CharP F 2] (d : ℕ) (M : Matrix S S F) {ρ : Type*} [Fintype ρ]
    [DecidableEq ρ] (f g : ρ → S) (hρ : Fintype.card S ≤ Fintype.card ρ + d) :
    ((shifted M).submatrix f g).det ∈ Vspace d M := by
  classical
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · rw [det_submatrix_eq_minor _ f g hf hg]
      refine Submodule.subset_span ⟨_, _, by simp, ?_, rfl⟩
      rw [card_compl, card_map, card_univ]
      omega
    · obtain ⟨a, b, hab, hne⟩ : ∃ a b, g a = g b ∧ a ≠ b := by
        by_contra! h
        exact hg fun a b hab => h a b hab
      rw [det_zero_of_column_eq hne (by simp [hab])]
      exact zero_mem _
  · obtain ⟨a, b, hab, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
      by_contra! h
      exact hf fun a b hab => h a b hab
    rw [det_zero_of_row_eq hne (by funext j; simp [hab])]
    exact zero_mem _

/-- **Bordered determinants lie in `𝒱_d(M)`**: if `C, P, Q` are constant blocks with a border of
size `#κ ≤ d`, then `det [[C, P], [Q, M + diag v]] ∈ 𝒱_d(M)`. -/
theorem det_bordered_mem_Vspace [CharP F 2] (d : ℕ) (M : Matrix S S F) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hκ : Fintype.card κ ≤ d) (Cm : Matrix κ κ F) (P : Matrix κ S F)
    (Q : Matrix S κ F) :
    (fromBlocks (Cm.map MvPolynomial.C) (P.map MvPolynomial.C) (Q.map MvPolynomial.C)
      (shifted M)).det ∈ Vspace d M := by
  classical
  set G := fromBlocks (Cm.map MvPolynomial.C) (P.map MvPolynomial.C) (Q.map MvPolynomial.C)
    (shifted M)
  have h1 := det_mem_span_of_const_rows (A := F) G (fun a j => Sum.elim (Cm a) (P a) j) (by
    intro a j; cases j <;> simp [G])
  refine (Submodule.span_le.mpr ?_) h1
  rintro _ ⟨g', rfl⟩
  show (G.submatrix Sum.inr g').det ∈ _
  -- the columns of `G.submatrix inr g'` coming from the left block are constant
  let p : S → Prop := fun s => (g' s).isLeft
  have hleft : ∀ s : {s // p s}, ∃ a, g' s = Sum.inl a := fun s => Sum.isLeft_iff.mp s.2
  have hright : ∀ s : {s // ¬ p s}, ∃ t, g' s = Sum.inr t := fun s =>
    Sum.isRight_iff.mp (by simpa [p] using s.2)
  by_cases hbig : Fintype.card κ < Fintype.card {s // p s}
  · -- two of these columns coincide
    obtain ⟨s₀⟩ : Nonempty {s // p s} := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a₀, -⟩ := hleft s₀
    let h' : {s // p s} → κ := fun s => Sum.elim id (fun _ => a₀) (g' s)
    have hh' : ∀ s : {s // p s}, g' s = Sum.inl (h' s) := fun s => by
      obtain ⟨a, ha⟩ := hleft s; simp [h', ha]
    have : ¬ Function.Injective h' := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      omega
    obtain ⟨a, b, hab, hne⟩ : ∃ a b : {s // p s}, h' a = h' b ∧ a ≠ b := by
      by_contra! h
      exact this fun a b hab => h a b hab
    have hgab : g' a = g' b := by rw [hh' a, hh' b, hab]
    rw [det_zero_of_column_eq (fun h => hne (Subtype.ext h)) (by simp [hgab])]
    exact zero_mem _
  · push Not at hbig
    let σ : {s // p s} ⊕ {s // ¬ p s} ≃ S := Equiv.sumCompl p
    have h2 := det_mem_span_of_const_cols (A := F) (G.submatrix Sum.inr g') σ
      (fun g i => Sum.elim (Q i) (fun _ => 0) (g' g)) (by
        intro i g
        simp only [submatrix_apply, σ, Equiv.sumCompl_apply_inl]
        obtain ⟨a, ha⟩ := hleft g
        rw [ha]
        simp [G])
    refine (Submodule.span_le.mpr ?_) h2
    rintro _ ⟨f', rfl⟩
    show ((G.submatrix Sum.inr g').submatrix f' (fun r => σ (Sum.inr r))).det ∈ _
    have hcols : (G.submatrix Sum.inr g').submatrix f' (fun r => σ (Sum.inr r)) =
        (shifted M).submatrix f' (fun r : {s // ¬ p s} => Sum.elim (fun _ => r.1) id (g' r)) := by
      ext a b
      simp only [submatrix_apply, σ, Equiv.sumCompl_apply_inr]
      obtain ⟨t, ht⟩ := hright b
      rw [ht]
      simp [G]
    rw [hcols]
    apply det_submatrix_mem_Vspace
    have := Fintype.card_subtype_compl p
    have h3 : Fintype.card {s // p s} ≤ Fintype.card S := Fintype.card_subtype_le p
    omega

end Hitting
