import Hitting.Persistence
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# The walk expansion

Expand `Z' = (Z⁻¹ + diag u)⁻¹` as a formal power series in the increments `u_t` (`t ∈ T`).  In
characteristic two, the coefficient of a product `u^S` of distinct increment variables in `Z'_{uv}`
is the sum of the products along walks from `u` to `v` visiting the labels of `S` exactly once,
in any order (`walk_expansion`).  With two labels `a, b` this is
`Z_{ua} Z_{ab} Z_{bv} + Z_{ub} Z_{ba} Z_{av}` (`walkSum_pair`).
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix Finset

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {F : Type*} [Field F]

/-- The sum over walks `u → a₁ → ⋯ → a_m → v` through the labels of `S`, each visited exactly
once, in any order. -/
noncomputable def walkSum (Z : Matrix κ κ F) (S : Finset κ) (u v : κ) : F :=
  if S = ∅ then Z u v else ∑ a ∈ S.attach, Z u a * walkSum Z (S.erase a) a v
termination_by S.card
decreasing_by exact card_erase_lt_of_mem a.2

lemma walkSum_empty (Z : Matrix κ κ F) (u v : κ) : walkSum Z ∅ u v = Z u v := by
  rw [walkSum, ite_eq_left rfl]

lemma walkSum_of_ne (Z : Matrix κ κ F) (S : Finset κ) (hS : S ≠ ∅) (u v : κ) :
    walkSum Z S u v = ∑ a ∈ S, Z u a * walkSum Z (S.erase a) a v := by
  rw [walkSum, ite_eq_right hS]
  exact Finset.sum_attach S (fun a => Z u a * walkSum Z (S.erase a) a v)

lemma walkSum_singleton (Z : Matrix κ κ F) (a u v : κ) :
    walkSum Z {a} u v = Z u a * Z a v := by
  rw [walkSum_of_ne _ _ (by simp), sum_singleton, erase_singleton, walkSum_empty]

/-- The two-label example of Section 5.4. -/
lemma walkSum_pair (Z : Matrix κ κ F) (a b u v : κ) (hab : a ≠ b) :
    walkSum Z {a, b} u v = Z u a * Z a b * Z b v + Z u b * Z b a * Z a v := by
  rw [walkSum_of_ne _ _ (by simp), sum_pair hab]
  have h1 : ({a, b} : Finset κ).erase a = {b} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; constructor
    · rintro ⟨hx, rfl | rfl⟩; exacts [absurd rfl hx, rfl]
    · rintro rfl; exact ⟨Ne.symm hab, Or.inr rfl⟩
  have h2 : ({a, b} : Finset κ).erase b = {a} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; constructor
    · rintro ⟨hx, rfl | rfl⟩; exacts [rfl, absurd rfl hx]
    · rintro rfl; exact ⟨hab, Or.inl rfl⟩
  rw [h1, h2, walkSum_singleton, walkSum_singleton]
  ring

/-- The exponent vector of `u^S`. -/
noncomputable def sqExp (S : Finset κ) : κ →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

lemma sqExp_apply (S : Finset κ) (i : κ) : sqExp S i = if i ∈ S then 1 else 0 := by
  simp [sqExp, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma single_le_sqExp_iff (S : Finset κ) (k : κ) : Finsupp.single k 1 ≤ sqExp S ↔ k ∈ S := by
  constructor
  · intro h
    have := h k
    rw [Finsupp.single_eq_same, sqExp_apply] at this
    by_contra hk; rw [if_neg hk] at this; omega
  · intro hk i
    rw [sqExp_apply, Finsupp.single_apply]
    split_ifs with h1 h2 <;> simp_all

lemma sqExp_sub_single (S : Finset κ) (k : κ) (hk : k ∈ S) :
    sqExp S - Finsupp.single k 1 = sqExp (S.erase k) := by
  ext i
  rw [Finsupp.tsub_apply, sqExp_apply, sqExp_apply, Finsupp.single_apply]
  by_cases hik : i = k
  · subst hik; simp [hk]
  · simp [Ne.symm hik, hik]

lemma sqExp_eq_zero_iff (S : Finset κ) : sqExp S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hS
    obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.mpr hS
    have := DFunLike.congr_fun h k
    rw [sqExp_apply, if_pos hk] at this
    simp at this
  · rintro rfl; simp [sqExp]

/-- The increment matrix `diag(u_t, t ∈ T)` over formal power series. -/
noncomputable def incPS (T : Finset κ) : Matrix κ κ (MvPowerSeries κ F) :=
  diagonal fun k => if k ∈ T then MvPowerSeries.X k else 0

/-- **Walk expansion**, characteristic two: in the power series expansion of
`Z' = (Z⁻¹ + diag u_T)⁻¹`, the coefficient of `u^S` (`S ⊆ T`, distinct variables) in `Z'_{uv}` is
the sum over walks from `u` to `v` visiting the labels of `S` exactly once, in any order. -/
theorem walk_expansion [CharP F 2] (A : Matrix κ κ F) (hA : IsUnit A.det) (T : Finset κ) :
    ∀ S : Finset κ, S ⊆ T → ∀ u v : κ,
      MvPowerSeries.coeff (sqExp S)
        ((A.map (MvPowerSeries.C : F →+* MvPowerSeries κ F) + incPS T :
          Matrix κ κ (MvPowerSeries κ F))⁻¹ u v) =
        walkSum A⁻¹ S u v := by
  classical
  set A' := A.map (MvPowerSeries.C : F →+* MvPowerSeries κ F) + incPS T
  set W := A'⁻¹
  set Zc := A⁻¹.map (MvPowerSeries.C : F →+* MvPowerSeries κ F)
  have hconst : A'.map MvPowerSeries.constantCoeff = A := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ T <;> simp [A', incPS, hi]
    · simp [A', incPS, hij]
  have hunit : IsUnit A'.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← det_map', hconst]; exact hA
  have h1 : A' * W = 1 := mul_nonsing_inv A' hunit
  have hZA : Zc * A.map (MvPowerSeries.C : F →+* MvPowerSeries κ F) = 1 := by
    rw [show Zc * A.map (MvPowerSeries.C : F →+* MvPowerSeries κ F) =
      (A⁻¹ * A).map (MvPowerSeries.C : F →+* MvPowerSeries κ F) from Matrix.map_mul.symm,
      nonsing_inv_mul A hA, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : W + Zc * incPS T * W = Zc := by
    have : Zc * A' * W = Zc := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [Matrix.mul_add, hZA, Matrix.add_mul, Matrix.one_mul] at this
    exact this
  -- entrywise recursion
  have hrec : ∀ u v, W u v = Zc u v - ∑ k ∈ T, Zc u k * (MvPowerSeries.X k * W k v) := by
    intro u v
    have := congrFun (congrFun h2 u) v
    rw [Matrix.add_apply] at this
    rw [eq_sub_of_add_eq this]
    congr 1
    rw [Matrix.mul_apply]
    simp only [incPS, mul_diagonal]
    rw [← Finset.sum_subset (subset_univ T)]
    · apply Finset.sum_congr rfl; intro k hk; rw [if_pos hk]; ring
    · intro k _ hk; rw [if_neg hk]; ring
  have hcoeffX : ∀ (S : Finset κ) (k : κ) (f : MvPowerSeries κ F),
      MvPowerSeries.coeff (sqExp S) (MvPowerSeries.X k * f) =
        if k ∈ S then MvPowerSeries.coeff (sqExp (S.erase k)) f else 0 := by
    intro S k f
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    by_cases hk : k ∈ S
    · rw [if_pos ((single_le_sqExp_iff S k).mpr hk), if_pos hk, one_mul, sqExp_sub_single S k hk]
    · rw [if_neg (fun h => hk ((single_le_sqExp_iff S k).mp h)), if_neg hk]
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hST u v
    rw [hrec, map_sub, map_sum]
    simp only [Zc, map_apply, MvPowerSeries.coeff_C_mul, hcoeffX, MvPowerSeries.coeff_C]
    by_cases hS : S = ∅
    · subst hS
      simp [sqExp_eq_zero_iff, walkSum_empty]
    · rw [if_neg (by rwa [sqExp_eq_zero_iff]), walkSum_of_ne _ _ hS, zero_sub,
        CharTwo.neg_eq]
      rw [← Finset.sum_subset hST]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [if_pos hk, ih (S.erase k) (erase_ssubset hk) ((erase_subset k S).trans hST)]
      · intro k _ hk
        rw [if_neg hk, mul_zero]

end Hitting
