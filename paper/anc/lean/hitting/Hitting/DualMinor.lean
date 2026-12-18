import Hitting.Persistence
import Mathlib.Algebra.DualNumber

/-!
# First-order calculus for minors over dual numbers (tool for Lemma 5.3)

The proof of Lemma 5.3 differentiates the generators of `𝒫_d(R)` along
directions `V` in the matrix `R`.  We implement directional derivatives with dual numbers
`F[ε]`, `ε² = 0`:

* `det_add_smul_of_sq_zero`: `det (N + e W) = det N + e Σ_a det (N with row a replaced by W_a)`
  whenever `e² = 0`.
* `Dminor N W I J`: the derivative of the minor on `I, J` in direction `W`; it is additive and
  homogeneous in `W` and natural under ring maps.
* `eps_inj`: in `F[ε][y]`, `p + ε q` determines `p` and `q`.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset TrivSqZeroExt

section EpsDet

variable {B : Type*} [CommRing B] {n : Type*} [Fintype n] [DecidableEq n]

/-- First-order expansion of a determinant along an element of square zero. -/
theorem det_add_smul_of_sq_zero (e : B) (he : e * e = 0) (N W : Matrix n n B) :
    (N + e • W).det = N.det + e * ∑ a, (N.updateRow a (W a)).det := by
  classical
  let D := (detRowAlternating : (n → B) [⋀^n]→ₗ[B] B)
  have h1 : (N + e • W).det = D (fun a => (fun a => e • W a) a + N a) := by
    change D _ = D _
    congr 1; funext a; rw [add_comm]; rfl
  rw [h1, show (fun a => (fun a => e • W a) a + N a) = (fun a => e • W a) + (fun a => N a) from rfl,
    D.map_add_univ]
  have h2 : ∀ s : Finset n, D (s.piecewise (fun a => e • W a) (fun a => N a)) =
      e ^ s.card * D (s.piecewise (fun a => W a) (fun a => N a)) := by
    intro s
    have := (D : MultilinearMap B (fun _ : n => n → B) B).map_piecewise_smul (fun _ => e)
      (s.piecewise (fun a => W a) (fun a => N a)) s
    rw [smul_eq_mul, Finset.prod_const] at this
    calc D (s.piecewise (fun a => e • W a) (fun a => N a))
        = (D : MultilinearMap B (fun _ : n => n → B) B) (s.piecewise
          (fun i => e • s.piecewise (fun a => W a) (fun a => N a) i)
            (s.piecewise (fun a => W a) (fun a => N a))) := by
          change D _ = D _
          congr 1
          funext a
          by_cases ha : a ∈ s <;> simp [ha]
      _ = _ := this
  simp_rw [h2]
  have hpow : ∀ k, 2 ≤ k → e ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, sq, he, zero_mul]
  -- split the sum by the cardinality of `s`
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun s : Finset n => s.card ≤ 1)]
  rw [Finset.sum_eq_zero (s := univ.filter fun s : Finset n => ¬ s.card ≤ 1)
    (fun s hs => by rw [hpow _ (by simp at hs; omega), zero_mul]), add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun s : Finset n => s.card = 0)]
  have e0 : (univ.filter fun s : Finset n => s.card ≤ 1).filter (fun s => s.card = 0) = {∅} := by
    ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton, card_eq_zero]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro rfl; simp
  have e1 : (univ.filter fun s : Finset n => s.card ≤ 1).filter (fun s => ¬ s.card = 0) =
      univ.map ⟨fun a => {a}, singleton_injective⟩ := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : s.card = 1 := by omega
      obtain ⟨a, rfl⟩ := card_eq_one.mp h3
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; simp
  rw [e0, e1, sum_singleton, sum_map, Finset.mul_sum]
  congr 1
  · simp; rfl
  · apply Finset.sum_congr rfl
    intro a _
    simp only [Function.Embedding.coeFn_mk, card_singleton, pow_one]
    congr 1
    change D _ = D _
    congr 1
    funext x
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx]

end EpsDet

section Dminor

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [LinearOrder σ]
variable {B : Type*} [CommRing B]

/-- The derivative of the minor on `I, J` at `N` in the direction `W`. -/
noncomputable def Dminor (N W : Matrix σ σ B) (I J : Finset σ) : B :=
  if h : J.card = I.card then
    ∑ a, ((N.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h)).updateRow a
      ((W.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h)) a)).det
  else 0

lemma minor_add_smul_of_sq_zero (e : B) (he : e * e = 0) (N W : Matrix σ σ B)
    (I J : Finset σ) : minor (N + e • W) I J = minor N I J + e * Dminor N W I J := by
  unfold minor Dminor
  split_ifs with h
  · rw [show (N + e • W).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h) =
      N.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h) +
        e • W.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h) from rfl,
      det_add_smul_of_sq_zero e he]
  · simp

lemma Dminor_add (N W W' : Matrix σ σ B) (I J : Finset σ) :
    Dminor N (W + W') I J = Dminor N W I J + Dminor N W' I J := by
  unfold Dminor
  split_ifs with h
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact det_updateRow_add _ _ _ _
  · simp

lemma Dminor_smul (N W : Matrix σ σ B) (c : B) (I J : Finset σ) :
    Dminor N (c • W) I J = c * Dminor N W I J := by
  unfold Dminor
  split_ifs with h
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact det_updateRow_smul _ _ _ _
  · simp

lemma Dminor_map {B' : Type*} [CommRing B'] (f : B →+* B') (N W : Matrix σ σ B)
    (I J : Finset σ) : Dminor (N.map f) (W.map f) I J = f (Dminor N W I J) := by
  unfold Dminor
  split_ifs with h
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [RingHom.map_det]
    congr 1
    ext x y
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx]
  · simp

lemma minor_diagonal_mul (c : σ → B) (N : Matrix σ σ B) (I J : Finset σ) :
    minor (diagonal c * N) I J = (∏ k ∈ I, c k) * minor N I J := by
  unfold minor
  split_ifs with h
  · rw [show (diagonal c * N).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h) =
      diagonal (fun a => c (I.orderEmbOfFin rfl a)) *
        N.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h) by ext; simp [diagonal_mul],
      det_mul, det_diagonal]
    congr 1
    conv_rhs => rw [← map_orderEmbOfFin_univ I rfl]
    rw [Finset.prod_map]
    rfl
  · simp

lemma minor_mul_diagonal (c : σ → B) (N : Matrix σ σ B) (I J : Finset σ) (hIJ : I.card = J.card) :
    minor (N * diagonal c) I J = minor N I J * ∏ k ∈ J, c k := by
  unfold minor
  rw [dite_eq_left hIJ.symm, dite_eq_left hIJ.symm]
  rw [show (N * diagonal c).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) =
    N.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) *
      diagonal (fun a => c (J.orderEmbOfFin hIJ.symm a)) by ext; simp [mul_diagonal],
    det_mul, det_diagonal]
  congr 1
  conv_rhs => rw [← map_orderEmbOfFin_univ J hIJ.symm]
  rw [Finset.prod_map]
  rfl

end Dminor

section DualPoly

variable {F : Type*} [Field F] {σ : Type*}

/-- The coefficientwise embedding `F[y] → F[ε][y]`. -/
noncomputable abbrev Mι : MvPolynomial σ F →+* MvPolynomial σ (DualNumber F) :=
  MvPolynomial.map (inlHom F F)

/-- In `F[ε][y]`, an element `p + ε q` determines `p` and `q`. -/
lemma eps_inj (p q p' q' : MvPolynomial σ F)
    (h : Mι p + C DualNumber.eps * Mι q = Mι p' + C DualNumber.eps * Mι q') :
    p = p' ∧ q = q' := by
  constructor
  · ext m
    have := congrArg (fun x : MvPolynomial σ (DualNumber F) => (x.coeff m).fst) h
    simpa [coeff_map, coeff_C_mul] using this
  · ext m
    have := congrArg (fun x : MvPolynomial σ (DualNumber F) => (x.coeff m).snd) h
    simpa [coeff_map, coeff_C_mul] using this

/-- `ε x` only depends on the `ε`-free part of `x`. -/
lemma eps_mul_eq (x : MvPolynomial σ (DualNumber F)) :
    C DualNumber.eps * x = C DualNumber.eps * Mι (MvPolynomial.map (fstHom F F F) x) := by
  ext m : 1
  simp only [coeff_C_mul, coeff_map]
  apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps]

lemma C_eps_mul_C_eps : (C DualNumber.eps * C DualNumber.eps : MvPolynomial σ (DualNumber F)) = 0 := by
  rw [← C_mul, DualNumber.eps_mul_eps, C_0]

end DualPoly

end Hitting
