import Hitting.GF16
import Hitting.LapMinor
import Hitting.Examples

/-!
# Appendix A: the lower bound example

The four-label example of Section A.5 over `𝔽₁₆` (`GF16`, modulus `z⁴ + z + 1`), with
`x, y, u, v = 4, 11, 15, 3` and diagonal `11, 10, 15, 2` (codes as in `GF16`):
`Y = [[11,1,1,1],[1,10,4,15],[1,11,15,3],[1,15,3,2]]`, `D = Y⁻¹` (`DA`), `H` with
`λ₁₃ = λ₃₁ = λ₂₃ = λ₃₂ = 1`, `C = D H D` (`CA`), `c = tr(C Y)` (`cA`).  The query
`f = c det B(t) + Σ_{ij} C_ij det B(t)[{i}ᶜ,{j}ᶜ] = det B(t) (c + tr(C B(t)⁻¹))` lies in `𝒱₁(D)`;
every minor of `D` (hence, by Jacobi, of `B(0)⁻¹`) is nonzero, `f` vanishes at every point
`1_T` with `|T| ≤ 3`, and `f(1,1,1,1) ≠ 0`.  All numerical facts are checked by `decide`.

Consequences: `DetectsAll 1 3` is false (`not_detectsAll_one_three`), so in Theorem B
`L(1) ≥ 4` (`TheoremB_L_one_ge_four`): "Four is necessary" (Theorem A.1).
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset GF16

/-- `D = Y⁻¹` (computed from `Y`; the identity `D Y = 1` is `DA_mul_YA`). -/
def DA : Matrix (Fin 4) (Fin 4) GF16 :=
  Matrix.of ![![g 6, g 13, g 7, g 4], ![g 5, g 1, g 10, g 10], ![g 5, g 12, g 4, g 9],
    ![g 14, g 11, g 10, g 9]]

/-- `Y` with `Y₀ᵢ = Yᵢ₀ = 1`, `Y₁₂ = x`, `Y₂₁ = y`, `Y₁₃ = Y₃₁ = u`, `Y₂₃ = Y₃₂ = v`. -/
def YA : Matrix (Fin 4) (Fin 4) GF16 :=
  Matrix.of ![![g 11, g 1, g 1, g 1], ![g 1, g 10, g 4, g 15], ![g 1, g 11, g 15, g 3],
    ![g 1, g 15, g 3, g 2]]

/-- `C = D H D`. -/
def CA : Matrix (Fin 4) (Fin 4) GF16 :=
  Matrix.of ![![g 9, g 14, g 6, g 4], ![g 10, g 10, g 7, g 15], ![g 0, g 14, g 14, g 0],
    ![g 6, g 12, g 6, g 5]]

/-- `c = tr(C Y)`. -/
def cA : GF16 := g 10

lemma DA_mul_YA : DA * YA = 1 := by decide

/-- `Y` has the shape of Appendix A with `x, y, u, v` nonzero and pairwise distinct. -/
lemma YA_shape : YA 0 1 = 1 ∧ YA 0 2 = 1 ∧ YA 0 3 = 1 ∧ YA 1 0 = 1 ∧ YA 2 0 = 1 ∧ YA 3 0 = 1 ∧
    YA 1 3 = YA 3 1 ∧ YA 2 3 = YA 3 2 ∧
    [YA 1 2, YA 2 1, YA 1 3, YA 2 3].Nodup ∧ 0 ∉ [YA 1 2, YA 2 1, YA 1 3, YA 2 3] := by
  decide

/-- `C = D H D` with `H_ij = λ_ij Y_ij`, `λ₁₃ = λ₃₁ = λ₂₃ = λ₃₂ = 1`, other `λ = 0`, and
`c = tr(C Y)`. -/
lemma CA_eq : CA = DA * (Matrix.of fun i j =>
    if (i, j) ∈ [((1 : Fin 4), (3 : Fin 4)), (3, 1), (2, 3), (3, 2)] then YA i j else 0) * DA ∧
    cA = ∑ i, (CA * YA) i i := by
  decide

set_option maxRecDepth 100000 in
lemma minors_DA_ne_zero : ∀ I J : Finset (Fin 4), I.card = J.card → minor DA I J ≠ 0 := by
  have key : ∀ I J : Finset (Fin 4), I.card = J.card →
      lapMinor DA ((List.finRange 4).filter (· ∈ I)) J ≠ 0 := by decide
  intro I J h
  rw [minor_fin_eq_lapMinor DA I J h]
  exact key I J h

/-- The query `f = c det B(t) + Σ_{ij} C_ij det B(t)[{i}ᶜ,{j}ᶜ]`. -/
noncomputable def fA : MvPolynomial (Fin 4) GF16 :=
  C cA * minor (shifted DA) univ univ +
    ∑ i : Fin 4, ∑ j : Fin 4, C (CA i j) * minor (shifted DA) {i}ᶜ {j}ᶜ

lemma fA_mem : fA ∈ Vspace 1 DA := by
  have mem : ∀ I J : Finset (Fin 4), I.card = J.card → Iᶜ.card ≤ 1 →
      minor (shifted DA) I J ∈ Vspace 1 DA :=
    fun I J h hd => Submodule.subset_span ⟨I, J, h, hd, rfl⟩
  have hsmul : ∀ (a : GF16) (q : MvPolynomial (Fin 4) GF16), C a * q = a • q :=
    fun a q => (smul_eq_C_mul q a).symm
  unfold fA
  refine add_mem ?_ (sum_mem fun i _ => sum_mem fun j _ => ?_)
  · rw [hsmul]; exact Submodule.smul_mem _ _ (mem univ univ rfl (by simp))
  · rw [hsmul]
    exact Submodule.smul_mem _ _ (mem {i}ᶜ {j}ᶜ
      (by rw [card_compl, card_compl, card_singleton, card_singleton]) (by simp))

/-- `B(1_T) = D + diag(1_T)`. -/
def BA (T : Finset (Fin 4)) : Matrix (Fin 4) (Fin 4) GF16 :=
  DA + diagonal fun k => if k ∈ T then 1 else 0

/-- The value `f(1_T)`, in kernel-computable form. -/
def fAval (T : Finset (Fin 4)) : GF16 :=
  cA * lapMinor (BA T) ((List.finRange 4).filter (· ∈ (univ : Finset (Fin 4)))) univ +
    ∑ i : Fin 4, ∑ j : Fin 4,
      CA i j * lapMinor (BA T) ((List.finRange 4).filter (· ∈ ({i}ᶜ : Finset (Fin 4)))) {j}ᶜ

lemma eval_fA (T : Finset (Fin 4)) :
    eval (fun k => if k ∈ T then (1 : GF16) else 0) fA = fAval T := by
  simp only [fA, map_add, map_sum, map_mul, eval_C, eval_minor_shifted, fAval]
  rw [minor_fin_eq_lapMinor _ univ univ rfl]
  congr 1
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [minor_fin_eq_lapMinor _ ({i}ᶜ) ({j}ᶜ)
    (by rw [card_compl, card_compl, card_singleton, card_singleton])]
  rfl

set_option maxRecDepth 100000 in
lemma fAval_small : ∀ T : Finset (Fin 4), T.card ≤ 3 → fAval T = 0 := by decide

set_option maxRecDepth 100000 in
lemma fAval_univ : fAval univ = g 10 := by decide

lemma fA_ne_zero : fA ≠ 0 := by
  intro h
  have := eval_fA univ
  rw [h, map_zero, fAval_univ] at this
  exact absurd this.symm (by decide)

/-- **Depth three does not suffice for `d = 1`** (Theorem A.1, "Four is necessary"), even at a point preserving every inverse minor. -/
theorem not_detectsAll_one_three : ¬ DetectsAll 1 3 := by
  intro h
  have hD : DA.map (algebraMap GF16 GF16) = DA := by ext i j; rfl
  have hfaith : FaithfulThrough (DA.map (algebraMap GF16 GF16)) 3 0 := by
    rw [hD]; exact faithful_zero_of_minors_ne_zero _ minors_DA_ne_zero 3
  obtain ⟨q, ⟨T, hT, rfl⟩, hq⟩ := h GF16 4 DA GF16 0 hfaith fA fA_mem fA_ne_zero
  apply hq
  have e : (0 + fun i => if i ∈ T then (1 : GF16) else 0) =
      fun k => if k ∈ T then (1 : GF16) else 0 := zero_add _
  rw [e, show aeval (fun k => if k ∈ T then (1 : GF16) else 0) fA =
      eval (fun k => if k ∈ T then (1 : GF16) else 0) fA from rfl, eval_fA]
  exact fAval_small T hT

/-- Any `L` witnessing the hitting property of Theorem B has `L 1 ≥ 4`. -/
theorem TheoremB_L_one_ge_four (L : ℕ → ℕ) (hL : ∀ d, DetectsAll d (L d)) : 4 ≤ L 1 := by
  by_contra h
  push Not at h
  exact not_detectsAll_one_three ((hL 1).mono (by omega))

end Hitting
