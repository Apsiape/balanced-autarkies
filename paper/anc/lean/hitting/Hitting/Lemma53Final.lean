import Hitting.Lemma53Main

/-!
# Lemma 5.3, final part

Iterating `deriv_step` (all monomials would lie in `𝒱_d(R)`), the dimension count, and the dual
separation `V ↦ tr(KV)` that yields equation (2).
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset TrivSqZeroExt

section Main

variable {H : Type*} [Fintype H] [DecidableEq H] [LinearOrder H] {K : Type*} [Field K]

local notation "Fw" => FractionRing (MvPolynomial H K)
local notation "ε" => (DualNumber.eps : DualNumber (FractionRing (MvPolynomial H K)))
local notation "ι₀" => (inlHom (FractionRing (MvPolynomial H K)) (FractionRing (MvPolynomial H K)))

variable (M : Matrix H H K) (S : Finset H)

/-- If every `E_ii` were in the span of the directions, all `2^b` monomials would lie in
`𝒱_d(R)`. -/
theorem all_monomials [CharP K 2] (d : ℕ)
    (htop : (∏ s : S, X s : MvPolynomial S Fw) ∈ Vspace d (Rmat M S))
    (hall : ∀ i : S, Matrix.single i i (1 : Fw) ∈ dirs M S) :
    ∀ U : Finset S, (∏ u ∈ U, X u : MvPolynomial S Fw) ∈ Vspace d (Rmat M S) := by
  classical
  suffices h : ∀ n, ∀ U : Finset S, Uᶜ.card = n →
      (∏ u ∈ U, X u : MvPolynomial S Fw) ∈ Vspace d (Rmat M S) from fun U => h _ U rfl
  intro n
  induction n with
  | zero =>
    intro U hU
    have : U = univ := by
      rw [card_eq_zero, compl_eq_empty_iff] at hU; exact hU
    subst this
    simpa using htop
  | succ n ih =>
    intro U hU
    obtain ⟨i, hi⟩ : ∃ i, i ∈ Uᶜ := card_pos.mp (by omega)
    have hiU : i ∉ U := by simpa using hi
    have h1 := ih (insert i U) (by
      rw [show (insert i U)ᶜ = Uᶜ.erase i by ext x; simp, card_erase_of_mem hi, hU]
      rfl)
    have h2 := deriv_step M S d (insert i U) h1 i (mem_insert_self i U) (hall i)
    rwa [erase_insert hiU] at h2

/-- Some `E_ii` is not in the span of the directions (dimension count, Section 5.3). -/
theorem exists_not_mem_dirs [CharP K 2] (d b : ℕ)
    (hb : ∑ j ∈ range (d + 1), b.choose j ^ 2 < 2 ^ b) (hS : S.card = b)
    (htop : (∏ s : S, X s : MvPolynomial S Fw) ∈ Vspace d (Rmat M S)) :
    ∃ i : S, Matrix.single i i (1 : Fw) ∉ dirs M S := by
  classical
  by_contra! hall
  have hmon := all_monomials M S d htop hall
  set V := Vspace d (Rmat M S)
  have hVspan := Vspace_eq_span d (Rmat M S)
  have : FiniteDimensional Fw V := by
    rw [show V = _ from hVspan]; exact FiniteDimensional.span_of_finite Fw (Set.finite_range _)
  have hli : LinearIndependent Fw (fun U : Finset S =>
      (⟨∏ u ∈ U, X u, hmon U⟩ : V)) := by
    apply LinearIndependent.of_comp V.subtype
    have h0 := (MvPolynomial.basisMonomials S Fw).linearIndependent.comp sqmono sqmono_injective
    convert h0 using 1
    funext U
    simp [prod_X_eq_monomial, MvPolynomial.coe_basisMonomials]
  have h1 := hli.fintype_card_le_finrank
  have h2 : Module.finrank Fw V ≤ Fintype.card (GenIdx S d) := by
    have := finrank_range_le_card (R := Fw)
      (fun g : GenIdx S d => minor (shifted (Rmat M S)) g.1.1 g.1.2)
    rwa [Set.finrank, ← hVspan] at this
  have h3 := card_GenIdx_le (σ := S) d
  rw [Fintype.card_finset, Fintype.card_coe, hS] at h1
  rw [Fintype.card_coe, hS] at h3
  omega

/-- **Lemma 5.3**, with the hypothesis "`1 ∈ 𝒫_d(Z[S,S])`" in the
equivalent form `v^S ∈ 𝒱_d(Z[S,S])` (see `top_monomial_mem_Vspace`): for some `i ∈ S` there is a
matrix `K`, supported on `S × S`, with `K_ii = 1` and `diag(ZK) = diag(KZ) = diag(ZKZ) = 0`
(equation (2)); the last equation holds at every label. -/
theorem lemma_5_3 [CharP K 2] (d b : ℕ) (hb : ∑ j ∈ range (d + 1), b.choose j ^ 2 < 2 ^ b)
    (hS : S.card = b) (htop : (∏ s : S, X s : MvPolynomial S Fw) ∈ Vspace d (Rmat M S)) :
    ∃ i ∈ S, ∃ Km : Matrix H H Fw, (∀ x y, Km x y ≠ 0 → x ∈ S ∧ y ∈ S) ∧ Km i i = 1 ∧
      (∀ j, (Zw M * Km) j j = 0) ∧ (∀ j, (Km * Zw M) j j = 0) ∧
      (∀ l, (Zw M * Km * Zw M) l l = 0) := by
  classical
  obtain ⟨i, hi⟩ := exists_not_mem_dirs M S d b hb hS htop
  obtain ⟨φ, hφi, hφd⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
  have hφ0 : ∀ V ∈ dirs M S, φ V = 0 := fun V hV => by
    have : φ V ∈ (dirs M S).map φ := Submodule.mem_map_of_mem hV
    rw [hφd] at this; exact this
  set c := φ (Matrix.single i i (1 : Fw))
  set Ks : Matrix S S Fw := Matrix.of fun b a => φ (Matrix.single a b 1) * c⁻¹
  -- the trace pairing `tr (Ks V) = φ V / φ E_ii`
  have hpair : ∀ V : Matrix S S Fw, ∑ a, ∑ b, Ks b a * V a b = φ V * c⁻¹ := by
    intro V
    conv_rhs => rw [Matrix.matrix_eq_sum_single V]
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _
    rw [show Matrix.single a b (V a b) = V a b • Matrix.single a b (1 : Fw) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    simp only [Ks, of_apply]; ring
  have hsingle_mul : ∀ (j : S) (R : Matrix S S Fw) (a b : S),
      (Matrix.single j j (1 : Fw) * R) a b = if a = j then R j b else 0 := by
    intro j R a b
    rw [mul_apply, Finset.sum_eq_single j]
    · by_cases ha : a = j
      · subst ha; simp
      · simp [ha, Ne.symm ha]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have hmul_single : ∀ (j : S) (R : Matrix S S Fw) (a b : S),
      (R * Matrix.single j j (1 : Fw)) a b = if b = j then R a j else 0 := by
    intro j R a b
    rw [mul_apply, Finset.sum_eq_single j]
    · by_cases hb : b = j
      · subst hb; simp
      · simp [hb, Ne.symm hb]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  set Km : Matrix H H Fw := Matrix.of fun x y =>
    if hx : x ∈ S then if hy : y ∈ S then Ks ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0
  have hsum : ∀ f : H → Fw, (∀ x, x ∉ S → f x = 0) → ∑ x, f x = ∑ a : S, f a := by
    intro f hf
    rw [Finset.sum_coe_sort S f]
    exact (Finset.sum_subset (subset_univ S) (fun x _ hx => hf x hx)).symm
  have hKm : ∀ a b : S, Km a b = Ks a b := fun a b => by simp [Km, a.2, b.2]
  set Z := Zw M
  have hR : ∀ a b : S, Rmat M S a b = Z a b := fun a b => rfl
  refine ⟨i, i.2, Km, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    simp only [Km, of_apply] at h
    split_ifs at h with hx hy
    · exact ⟨hx, hy⟩
    · exact absurd rfl h
    · exact absurd rfl h
  · rw [hKm]
    simp only [Ks, of_apply]
    exact mul_inv_cancel₀ hφi
  · intro j
    by_cases hj : j ∈ S
    · set j' : S := ⟨j, hj⟩
      rw [mul_apply, hsum _ (fun x hx => by simp [Km, hx])]
      have h0 := hpair (Matrix.single j' j' 1 * Rmat M S)
      rw [hφ0 _ (Submodule.subset_span (Or.inl (Or.inl ⟨j', rfl⟩))), zero_mul] at h0
      have e2 : ∑ a, ∑ b, Ks b a * ((Matrix.single j' j' (1 : Fw) * Rmat M S : Matrix S S Fw) a b) =
          ∑ b, Ks b j' * Rmat M S j' b := by
        rw [Finset.sum_eq_single j']
        · apply Finset.sum_congr rfl; intro b _
          rw [hsingle_mul, ite_eq_left rfl]
        · intro a _ ha
          exact Finset.sum_eq_zero fun b _ => by rw [hsingle_mul, ite_eq_right ha, mul_zero]
        · simp
      rw [← h0, e2]
      apply Finset.sum_congr rfl; intro b _
      rw [show Km b j = Ks b j' from hKm b j', show Z j b = Rmat M S j' b from (hR j' b).symm,
        mul_comm]
    · rw [mul_apply]
      exact Finset.sum_eq_zero fun x _ => by simp [Km, hj]
  · intro j
    by_cases hj : j ∈ S
    · set j' : S := ⟨j, hj⟩
      rw [mul_apply, hsum _ (fun x hx => by simp [Km, hx])]
      have h0 := hpair (Rmat M S * Matrix.single j' j' 1)
      rw [hφ0 _ (Submodule.subset_span (Or.inl (Or.inr ⟨j', rfl⟩))), zero_mul] at h0
      have e2 : ∑ a, ∑ b, Ks b a * ((Rmat M S * Matrix.single j' j' (1 : Fw) : Matrix S S Fw) a b) =
          ∑ a, Ks j' a * Rmat M S a j' := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_eq_single j']
        · rw [hmul_single, ite_eq_left rfl]
        · intro b _ hb; rw [hmul_single, ite_eq_right hb, mul_zero]
        · simp
      rw [← h0, e2]
      apply Finset.sum_congr rfl; intro a _
      rw [show Km j a = Ks j' a from hKm j' a, show Z a j = Rmat M S a j' from (hR a j').symm]
    · rw [mul_apply]
      exact Finset.sum_eq_zero fun x _ => by simp [Km, hj]
  · intro l
    have h0 := hpair (Vdir M S l)
    rw [hφ0 _ (Submodule.subset_span (Or.inr ⟨l, rfl⟩)), zero_mul] at h0
    have hV : ∀ a b : S, Vdir M S l a b = Z a l * Z l b := by
      intro a b
      simp only [Vdir, submatrix_apply, mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single l]
        · simp; rfl
        · intro k _ hk; simp [Ne.symm hk]
        · simp
      · intro k _ hk
        apply mul_eq_zero_of_left
        exact Finset.sum_eq_zero fun m _ => by simp [Ne.symm hk]
      · simp
    rw [← h0, mul_apply, hsum _ (fun y hy => by simp [mul_apply, Km, hy])]
    apply Finset.sum_congr rfl; intro b _
    rw [mul_apply, hsum _ (fun x hx => by simp [Km, hx]), Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [hKm, hV]
    ring

end Main

end Hitting
