import Hitting.Lemma53Tau
import Hitting.Multiaffine
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Lemma 5.3

Let `Z = (M + diag w)⁻¹` over `K(w)`, `S` a set of `b` labels with `Σ_{j ≤ d} C(b,j)² < 2^b`,
`R = Z[S,S]`, and suppose the top monomial `v^S` lies in `𝒱_d(R)` (this is `1 ∈ 𝒫_d(R)` in the
reciprocal variables; it holds by `top_monomial_mem_Vspace`).  Then for some `i ∈ S` there is a
matrix `K` supported on `S × S` with `K_ii = 1` and `diag(ZK) = diag(KZ) = diag(ZKZ) = 0`
(equation (2)), the last one at every label.

Proof as in the paper: the directions `E_jj R`, `R E_jj` (scaling) and `Z[S,ℓ] Z[ℓ,S]`
(differentiation in `w_ℓ`) move the generators inside `𝒱_d(R)`; if every `E_ii` were in their span,
the diagonal shift would produce all `2^b` monomials from `v^S`, contradicting
`dim 𝒱_d(R) ≤ Σ_{j ≤ d} C(b,j)² < 2^b`.  A functional separating some `E_ii` from the directions
is `V ↦ tr(KV)`, which gives (2).
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset TrivSqZeroExt

section Gen

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [LinearOrder σ] {F : Type*} [Field F]

/-- Index type of the generators of `𝒱_d`. -/
abbrev GenIdx (σ : Type*) [Fintype σ] [DecidableEq σ] (d : ℕ) :=
  {IJ : Finset σ × Finset σ // IJ.1.card = IJ.2.card ∧ IJ.1ᶜ.card ≤ d}

lemma Vspace_eq_span (d : ℕ) (R : Matrix σ σ F) :
    Vspace d R = Submodule.span F
      (Set.range fun g : GenIdx σ d => minor (shifted R) g.1.1 g.1.2) := by
  unfold Vspace
  congr 1
  ext f
  constructor
  · rintro ⟨I, J, h1, h2, rfl⟩; exact ⟨⟨(I, J), h1, h2⟩, rfl⟩
  · rintro ⟨g, rfl⟩; exact ⟨g.1.1, g.1.2, g.2.1, g.2.2, rfl⟩

lemma card_GenIdx_le (d : ℕ) : Fintype.card (GenIdx σ d) ≤
    ∑ j ∈ range (d + 1), (Fintype.card σ).choose j ^ 2 := by
  classical
  rw [Fintype.card_subtype]
  have hsub : (univ.filter fun IJ : Finset σ × Finset σ => IJ.1.card = IJ.2.card ∧
      IJ.1ᶜ.card ≤ d) ⊆ (range (d + 1)).biUnion (fun j =>
        ((powersetCard j (univ : Finset σ)) ×ˢ (powersetCard j (univ : Finset σ))).map
          ⟨fun IJ => (IJ.1ᶜ, IJ.2ᶜ), fun a b h => by
            simp only [Prod.mk.injEq, compl_inj_iff] at h; exact Prod.ext h.1 h.2⟩) := by
    intro IJ hIJ
    simp only [mem_filter, mem_univ, true_and] at hIJ
    simp only [mem_biUnion, mem_range, mem_map, mem_product, mem_powersetCard, subset_univ,
      true_and]
    refine ⟨IJ.1ᶜ.card, by omega, (IJ.1ᶜ, IJ.2ᶜ), ⟨rfl, ?_⟩, ?_⟩
    · rw [card_compl, card_compl, hIJ.1]
    · show (IJ.1ᶜᶜ, IJ.2ᶜᶜ) = IJ
      simp
  refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
  apply sum_congr rfl
  intro j _
  rw [card_map, card_product, card_powersetCard, card_univ, sq]

end Gen

section Absorb

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [LinearOrder σ] {F : Type*} [Field F]

lemma fst_scaleHom (j : σ) (x : MvPolynomial σ F) :
    MvPolynomial.map (fstHom F F F).toRingHom (scaleHom j x) = x := by
  have : (MvPolynomial.map (fstHom F F F).toRingHom).comp (scaleHom j) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [scaleHom]
    · intro k; by_cases hk : k = j <;> simp [scaleHom, hk]
  exact RingHom.congr_fun this x

/-- `ε` absorbs the substitution `v_j ↦ v_j (1 + ε)`. -/
lemma eps_scaleHom (j : σ) (x : MvPolynomial σ F) :
    C DualNumber.eps * scaleHom j x = C DualNumber.eps * Mι x := by
  rw [eps_mul_eq, show MvPolynomial.map (fstHom F F F) (scaleHom j x) =
    MvPolynomial.map (fstHom F F F).toRingHom (scaleHom j x) from rfl, fst_scaleHom]

lemma Mι_prod_X (U : Finset σ) : Mι (∏ u ∈ U, X u : MvPolynomial σ F) = ∏ u ∈ U, X u := by
  simp [map_prod]

lemma shiftHom_prod_X (i : σ) (U : Finset σ) (hi : i ∈ U) :
    shiftHom i (∏ u ∈ U, X u : MvPolynomial σ F) =
      Mι (∏ u ∈ U, X u) + C DualNumber.eps * Mι (∏ u ∈ U.erase i, X u) := by
  rw [Mι_prod_X, Mι_prod_X, map_prod, ← Finset.mul_prod_erase U _ hi,
    ← Finset.mul_prod_erase U (fun u => (X u : MvPolynomial σ (DualNumber F))) hi]
  have : ∏ x ∈ U.erase i, shiftHom i (X x : MvPolynomial σ F) = ∏ x ∈ U.erase i, X x := by
    apply Finset.prod_congr rfl
    intro x hx
    simp [shiftHom, (mem_erase.mp hx).1]
  rw [this]
  simp [shiftHom]
  ring

lemma scaleHom_prod_X [CharP F 2] (j : σ) (U : Finset σ) :
    scaleHom j (∏ u ∈ U, X u : MvPolynomial σ F) =
      Mι (∏ u ∈ U, X u) + C DualNumber.eps * Mι (if j ∈ U then ∏ u ∈ U, X u else 0) := by
  rw [Mι_prod_X, map_prod]
  by_cases hj : j ∈ U
  · rw [ite_eq_left hj, Mι_prod_X, ← Finset.mul_prod_erase U _ hj,
      ← Finset.mul_prod_erase U (fun u => (X u : MvPolynomial σ (DualNumber F))) hj]
    have : ∏ x ∈ U.erase j, scaleHom j (X x : MvPolynomial σ F) = ∏ x ∈ U.erase j, X x := by
      apply Finset.prod_congr rfl
      intro x hx
      simp [scaleHom, (mem_erase.mp hx).1]
    rw [this]
    simp [scaleHom]
    ring
  · rw [ite_eq_right hj, map_zero, mul_zero, add_zero]
    apply Finset.prod_congr rfl
    intro x hx
    have : x ≠ j := fun h => hj (h ▸ hx)
    simp [scaleHom, this]

end Absorb

section Main

variable {H : Type*} [Fintype H] [DecidableEq H] [LinearOrder H] {K : Type*} [Field K]

local notation "Fw" => FractionRing (MvPolynomial H K)
local notation "ε" => (DualNumber.eps : DualNumber (FractionRing (MvPolynomial H K)))
local notation "ι₀" => (inlHom (FractionRing (MvPolynomial H K)) (FractionRing (MvPolynomial H K)))

variable (M : Matrix H H K) (S : Finset H)

/-- `R = Z[S,S]`. -/
noncomputable def Rmat : Matrix S S Fw := (Zw M).submatrix Subtype.val Subtype.val

/-- The direction `Z[S,ℓ] Z[ℓ,S]` of the derivative in `w_ℓ`. -/
noncomputable def Vdir (ℓ : H) : Matrix S S Fw :=
  (Zw M * Matrix.single ℓ ℓ (1 : Fw) * Zw M).submatrix Subtype.val Subtype.val

/-- The span of the three types of directions. -/
noncomputable def dirs : Submodule Fw (Matrix S S Fw) :=
  Submodule.span Fw (Set.range (fun j : S => Matrix.single j j (1 : Fw) * Rmat M S) ∪
    Set.range (fun j : S => Rmat M S * Matrix.single j j (1 : Fw)) ∪ Set.range (Vdir M S))

set_option maxHeartbeats 1000000 in
/-- **The key step of Lemma 5.3**: if `v^U ∈ 𝒱_d(R)`, `i ∈ U` and `E_ii` lies
in the span of the directions, then `v^{U ∖ i} ∈ 𝒱_d(R)`. -/
theorem deriv_step [CharP K 2] (d : ℕ) (U : Finset S)
    (hU : (∏ u ∈ U, X u : MvPolynomial S Fw) ∈ Vspace d (Rmat M S)) (i : S) (hi : i ∈ U)
    (hdir : Matrix.single i i (1 : Fw) ∈ dirs M S) :
    (∏ u ∈ U.erase i, X u : MvPolynomial S Fw) ∈ Vspace d (Rmat M S) := by
  classical
  set R := Rmat M S
  set G : GenIdx S d → MvPolynomial S Fw := fun g => minor (shiftedR R) g.1.1 g.1.2
  have hspan : Vspace d R = Submodule.span Fw (Set.range G) := Vspace_eq_span d R
  have hG : ∀ g, G g ∈ Vspace d R := fun g => by rw [hspan]; exact Submodule.subset_span ⟨g, rfl⟩
  set P : MvPolynomial S Fw := ∏ u ∈ U, X u
  rw [hspan] at hU
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Fw).mp hU
  -- the derivative along a direction
  let δ : Matrix S S Fw →ₗ[Fw] MvPolynomial S Fw :=
    { toFun := fun V => ∑ g, a g • DG R V g.1.1 g.1.2
      map_add' := fun V V' => by simp [DG_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c V => by
        simp [DG_smul, Finset.smul_sum, smul_smul, mul_comm] }
  have hMι_smul : ∀ (c : Fw) (p : MvPolynomial S Fw), Mι (c • p) = C (ι₀ c) * Mι p := by
    intro c p; rw [smul_eq_C_mul, map_mul, Mι, map_C]
  have hMιP : Mι P = ∑ g, C (ι₀ (a g)) * Mι (G g) := by
    rw [← ha, map_sum]; simp_rw [hMι_smul]
  -- (F1) first-order expansion of the representation
  have F1 : ∀ V : Matrix S S Fw, ∑ g, C (ι₀ (a g)) *
      minor (shiftedR (R.map ι₀ + ε • V.map ι₀)) g.1.1 g.1.2 = Mι P + C ε * Mι (δ V) := by
    intro V
    simp_rw [gen_dual, mul_add, Finset.sum_add_distrib]
    rw [← hMιP]
    congr 1
    simp only [δ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, hMι_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g _; ring
  -- (F2) the diagonal shift
  have F2 : δ (Matrix.single i i 1) = ∏ u ∈ U.erase i, X u := by
    have h := F1 (Matrix.single i i 1)
    simp_rw [gen_shift] at h
    have h' : ∑ g, C (ι₀ (a g)) * shiftHom i (G g) = shiftHom i P := by
      rw [← ha, map_sum]
      apply Finset.sum_congr rfl; intro g _
      rw [smul_eq_C_mul, map_mul]; simp [shiftHom]
    rw [h', shiftHom_prod_X i U hi] at h
    exact (eps_inj _ _ _ _ h.symm).2
  have hP : P ∈ Vspace d R := by rw [hspan]; exact hU
  have hscale_sum : ∀ (j : S) (c : GenIdx S d → Prop) [DecidablePred c],
      ∑ g, C (ι₀ (a g)) * ((1 + if c g then C ε else 0) * scaleHom j (G g)) =
        Mι P + C ε * Mι ((if j ∈ U then P else 0) + ∑ g, if c g then a g • G g else 0) := by
    intro j c _
    have h1 : ∀ g, C (ι₀ (a g)) * ((1 + if c g then C ε else 0) * scaleHom j (G g)) =
        C (ι₀ (a g)) * scaleHom j (G g) + C ε * Mι (if c g then a g • G g else 0) := by
      intro g
      by_cases hg : c g
      · rw [ite_eq_left hg, ite_eq_left hg, hMι_smul, add_mul, one_mul, mul_add,
          show C (ι₀ (a g)) * (C ε * scaleHom j (G g)) = C (ι₀ (a g)) * (C ε * Mι (G g)) by
            rw [eps_scaleHom]]
        ring
      · rw [ite_eq_right hg, ite_eq_right hg, add_zero, one_mul, map_zero, mul_zero, add_zero]
    simp_rw [h1, Finset.sum_add_distrib]
    have h2 : ∑ g, C (ι₀ (a g)) * scaleHom j (G g) = scaleHom j P := by
      rw [← ha, map_sum]
      apply Finset.sum_congr rfl; intro g _
      rw [smul_eq_C_mul, map_mul]; simp [scaleHom]
    rw [h2, scaleHom_prod_X j U, ← Finset.mul_sum, ← map_sum, add_assoc, ← mul_add, ← map_add]
  have hQ : ∀ (c : GenIdx S d → Prop) [DecidablePred c],
      (∑ g, if c g then a g • G g else 0) ∈ Vspace d R := by
    intro c _
    refine Submodule.sum_mem _ fun g _ => ?_
    split_ifs
    · exact Submodule.smul_mem _ _ (hG g)
    · exact zero_mem _
  have hjP : ∀ j : S, (if j ∈ U then P else 0) ∈ Vspace d R := by
    intro j; split_ifs
    · exact hP
    · exact zero_mem _
  -- (F3) row scaling
  have F3 : ∀ j : S, δ (Matrix.single j j 1 * R) ∈ Vspace d R := by
    intro j
    have h := F1 (Matrix.single j j 1 * R)
    simp_rw [gen_scale_row] at h
    rw [hscale_sum j (fun g => j ∈ g.1.1)] at h
    rw [← (eps_inj _ _ _ _ h).2]
    exact add_mem (hjP j) (hQ _)
  -- (F3') column scaling
  have F3' : ∀ j : S, δ (R * Matrix.single j j 1) ∈ Vspace d R := by
    intro j
    have h := F1 (R * Matrix.single j j 1)
    simp_rw [gen_scale_col] at h
    rw [hscale_sum j (fun g => j ∈ g.1.2)] at h
    rw [← (eps_inj _ _ _ _ h).2]
    exact add_mem (hjP j) (hQ _)
  -- (F4) differentiation in `w_ℓ`
  have F4 : ∀ ℓ : H, δ (Vdir M S ℓ) ∈ Vspace d R := by
    intro ℓ
    have hRτ : R.map (tau ℓ) = R.map ι₀ + ε • (Vdir M S ℓ).map ι₀ := by
      refine Matrix.ext fun x y => ?_
      simp only [R, Rmat, Vdir, map_apply, submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      exact tau_Zw M ℓ x y
    have hGτ : ∀ g, MvPolynomial.map (tau ℓ) (G g) =
        minor (shiftedR (R.map ι₀ + ε • (Vdir M S ℓ).map ι₀)) g.1.1 g.1.2 := by
      intro g; rw [← hRτ, ← shiftedR_map, minor_map]
    have hPτ : MvPolynomial.map (tau ℓ) P = Mι P := by simp [P, map_prod]
    obtain ⟨m, hm⟩ : ∃ m : GenIdx S d → MvPolynomial S (DualNumber Fw),
        m = fun g => minor (shiftedR (R.map ι₀ + ε • (Vdir M S ℓ).map ι₀)) g.1.1 g.1.2 :=
      ⟨_, rfl⟩
    have F1' : ∑ g, C (ι₀ (a g)) * m g = Mι P + C ε * Mι (δ (Vdir M S ℓ)) := by
      rw [hm]; exact F1 (Vdir M S ℓ)
    have hm' : ∀ g, m g = Mι (G g) + C ε * Mι (DG R (Vdir M S ℓ) g.1.1 g.1.2) := by
      intro g; rw [hm]; exact gen_dual R (Vdir M S ℓ) g.1.1 g.1.2
    have e1 : MvPolynomial.map (tau ℓ) P =
        ∑ g, (C (ι₀ (a g)) + C ε * C (ι₀ (tau ℓ (a g)).snd)) * m g := by
      rw [← ha, map_sum]
      apply Finset.sum_congr rfl; intro g _
      rw [smul_eq_C_mul, map_mul, MvPolynomial.map_C, hGτ, ← map_mul, ← map_add, ← tau_eq, hm]
    have e2 : ∑ g, C ε * C (ι₀ (tau ℓ (a g)).snd) * m g =
        C ε * Mι (∑ g, (tau ℓ (a g)).snd • G g) := by
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro g _
      rw [hm' g, hMι_smul]
      have hee : (C ε * C ε : MvPolynomial S (DualNumber Fw)) = 0 := C_eps_mul_C_eps
      generalize C ε = e at hee ⊢
      generalize C (ι₀ (tau ℓ (a g)).snd) = x
      generalize Mι (G g) = y
      generalize Mι (DG R (Vdir M S ℓ) g.1.1 g.1.2) = z
      linear_combination (x * z) * hee
    have e3 : ∑ g, (C (ι₀ (a g)) + C ε * C (ι₀ (tau ℓ (a g)).snd)) * m g =
        ∑ g, C (ι₀ (a g)) * m g + ∑ g, C ε * C (ι₀ (tau ℓ (a g)).snd) * m g := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => add_mul _ _ _
    obtain ⟨Q', hQ'⟩ : ∃ Q' : MvPolynomial S Fw, Q' = ∑ g, (tau ℓ (a g)).snd • G g := ⟨_, rfl⟩
    obtain ⟨D', hD'⟩ : ∃ D' : MvPolynomial S Fw, D' = δ (Vdir M S ℓ) := ⟨_, rfl⟩
    rw [← hQ'] at e2
    rw [← hD'] at F1'
    have h' : (MvPolynomial.map (tau ℓ) P : MvPolynomial S (DualNumber Fw)) =
        Mι P + C ε * Mι (D' + Q') := by
      rw [e1, e3, F1', e2, map_add, mul_add, add_assoc]
    have h : Mι P + C ε * Mι (0 : MvPolynomial S Fw) = Mι P + C ε * Mι (D' + Q') := by
      rw [map_zero, mul_zero, add_zero, ← h', hPτ]
    have h0 := (eps_inj _ _ _ _ h).2
    have hδ : D' = -Q' := by rw [eq_neg_iff_add_eq_zero, ← h0]
    rw [← hD', hδ, hQ']
    exact neg_mem (Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hG g))
  -- all directions are mapped into `𝒱_d(R)`
  have F5 : dirs M S ≤ (Vspace d R).comap δ := by
    rw [dirs, Submodule.span_le]
    rintro V ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨ℓ, rfl⟩)
    · exact F3 j
    · exact F3' j
    · exact F4 ℓ
  have := F5 hdir
  rw [Submodule.mem_comap, F2] at this
  exact this

end Main

end Hitting
