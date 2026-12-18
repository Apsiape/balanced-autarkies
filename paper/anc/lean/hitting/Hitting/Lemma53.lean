import Hitting.DualMinor

/-!
# Lemma 5.3, part 1: how the generators move

For `R : Matrix S S F` the generators of `𝒱_d(R)` are the minors of `R + diag v`.  Along a
direction `V` (to first order, with `ε² = 0`) a generator becomes `G(R) + ε DG(R)[V]`, with `DG`
linear in `V` (`gen_dual`).  The two operations in Section 5.3:

* adding `ε E_ii` to `R` shifts the variable `v_i` by `ε` (`gen_shift`);
* scaling row (column) `j` of `R` by `1 + ε` rescales `v_j` and multiplies the generator by a
  scalar depending on the generator (`gen_scale_row`, `gen_scale_col`).
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset TrivSqZeroExt

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [LinearOrder σ]

/-- `R + diag v` over any commutative ring. -/
noncomputable def shiftedR {A : Type*} [CommRing A] (R : Matrix σ σ A) :
    Matrix σ σ (MvPolynomial σ A) :=
  R.map C + diagonal X

lemma shifted_eq_shiftedR {F : Type*} [Field F] (R : Matrix σ σ F) : shifted R = shiftedR R := rfl

lemma shiftedR_map {A A' : Type*} [CommRing A] [CommRing A'] (f : A →+* A') (R : Matrix σ σ A) :
    (shiftedR R).map (MvPolynomial.map f) = shiftedR (R.map f) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [shiftedR]
  · simp [shiftedR, hij]

variable {F : Type*} [Field F]

local notation "ε" => (DualNumber.eps : DualNumber F)
local notation "ι₀" => (inlHom F F : F →+* DualNumber F)

/-- The derivative of the generator on `I, J` at `R` in the direction `V`. -/
noncomputable def DG (R V : Matrix σ σ F) (I J : Finset σ) : MvPolynomial σ F :=
  Dminor (shiftedR R) (V.map C) I J

lemma DG_add (R V V' : Matrix σ σ F) (I J : Finset σ) :
    DG R (V + V') I J = DG R V I J + DG R V' I J := by
  unfold DG; rw [Matrix.map_add _ (map_add C), Dminor_add]

lemma DG_smul (R V : Matrix σ σ F) (c : F) (I J : Finset σ) :
    DG R (c • V) I J = c • DG R V I J := by
  unfold DG
  rw [show (c • V).map C = (C c : MvPolynomial σ F) • V.map C by ext; simp [C_mul],
    Dminor_smul, smul_eq_C_mul]

/-- **First-order expansion of a generator** along a direction `V`. -/
theorem gen_dual (R V : Matrix σ σ F) (I J : Finset σ) :
    minor (shiftedR (R.map ι₀ + ε • V.map ι₀)) I J =
      Mι (minor (shiftedR R) I J) + C ε * Mι (DG R V I J) := by
  have hmat : shiftedR (R.map ι₀ + ε • V.map ι₀) =
      (shiftedR R).map Mι + (C ε : MvPolynomial σ (DualNumber F)) • (V.map C).map Mι := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp [shiftedR, Matrix.add_apply, Matrix.smul_apply, map_add, map_mul]
      ring
    · simp [shiftedR, Matrix.add_apply, Matrix.smul_apply, hij, map_add, map_mul]
  rw [hmat, minor_add_smul_of_sq_zero _ C_eps_mul_C_eps, minor_map, DG, Dminor_map]

/-- The substitution `v_i ↦ v_i + ε` (composed with `F ⊆ F[ε]`). -/
noncomputable def shiftHom (i : σ) : MvPolynomial σ F →+* MvPolynomial σ (DualNumber F) :=
  eval₂Hom (C.comp ι₀) fun k => X k + if k = i then C ε else 0

/-- **Diagonal shift**: adding `ε E_ii` to `R` substitutes `v_i ↦ v_i + ε`. -/
theorem gen_shift (R : Matrix σ σ F) (i : σ) (I J : Finset σ) :
    minor (shiftedR (R.map ι₀ + ε • (Matrix.single i i (1 : F)).map ι₀)) I J =
      shiftHom i (minor (shiftedR R) I J) := by
  have hmat : shiftedR (R.map ι₀ + ε • (Matrix.single i i (1 : F)).map ι₀) =
      (shiftedR R).map (shiftHom i) := by
    refine Matrix.ext fun k l => ?_
    by_cases hkl : k = l
    · subst hkl
      by_cases hki : k = i
      · subst hki
        simp [shiftHom, shiftedR, Matrix.add_apply, map_add, add_comm, add_left_comm]
      · simp [shiftHom, shiftedR, Matrix.add_apply, hki, Ne.symm hki]
    · simp only [shiftHom, shiftedR, Matrix.add_apply, Matrix.smul_apply, map_apply,
        Matrix.single_apply, diagonal_apply_ne _ hkl]
      rw [ite_eq_right (fun h => hkl (h.1.symm.trans h.2))]
      simp
  rw [hmat, minor_map]

/-- The substitution `v_j ↦ v_j (1 + ε)` (composed with `F ⊆ F[ε]`); in characteristic two
`1 + ε = (1 + ε)⁻¹`. -/
noncomputable def scaleHom (j : σ) : MvPolynomial σ F →+* MvPolynomial σ (DualNumber F) :=
  eval₂Hom (C.comp ι₀) fun k => X k * (1 + if k = j then C ε else 0)

instance charP_dualNumber [CharP F 2] : CharP (DualNumber F) 2 :=
  charP_of_injective_algebraMap (algebraMap F (DualNumber F)).injective 2

lemma two_eq_zero_dual [CharP F 2] : (2 : MvPolynomial σ (DualNumber F)) = 0 :=
  CharTwo.two_eq_zero

lemma one_add_eps_sq [CharP F 2] :
    ((1 : MvPolynomial σ (DualNumber F)) + C ε) * (1 + C ε) = 1 := by
  have h2 : (2 : MvPolynomial σ (DualNumber F)) = 0 := two_eq_zero_dual
  have h3 : (C ε * C ε : MvPolynomial σ (DualNumber F)) = 0 := C_eps_mul_C_eps
  linear_combination h3 + C ε * h2

/-- **Row scaling**: scaling row `j` of `R` by `1 + ε` rescales `v_j` and
multiplies the generator on `I, J` by `1 + ε [j ∈ I]`. -/
theorem gen_scale_row [CharP F 2] (R : Matrix σ σ F) (j : σ) (I J : Finset σ) :
    minor (shiftedR (R.map ι₀ + ε • (Matrix.single j j (1 : F) * R).map ι₀)) I J =
      (1 + if j ∈ I then C ε else 0) * scaleHom j (minor (shiftedR R) I J) := by
  set c : σ → MvPolynomial σ (DualNumber F) := fun k => 1 + if k = j then C ε else 0
  have h2 : (2 : MvPolynomial σ (DualNumber F)) = 0 := two_eq_zero_dual
  have hmat : shiftedR (R.map ι₀ + ε • (Matrix.single j j (1 : F) * R).map ι₀) =
      diagonal c * (shiftedR R).map (scaleHom j) := by
    refine Matrix.ext fun k l => ?_
    rw [diagonal_mul]
    by_cases hkl : k = l
    · subst hkl
      by_cases hkj : k = j
      · subst hkj
        simp only [c, shiftedR, scaleHom, Matrix.add_apply, Matrix.smul_apply, map_apply,
          diagonal_apply_eq, ite_true, Matrix.single_mul_apply_same, one_mul]
        simp only [map_add, eval₂Hom_C, eval₂Hom_X', RingHom.coe_comp, Function.comp_apply,
          smul_eq_mul, map_mul, ite_true]
        have := one_add_eps_sq (F := F) (σ := σ)
        linear_combination (X k) * this + (-2 * C ε * X k - C ε ^ 2 * X k) * h2
      · simp [c, shiftedR, scaleHom, Matrix.add_apply, hkj, Matrix.single_mul_apply_of_ne]
    · by_cases hkj : k = j
      · subst hkj
        simp [c, shiftedR, scaleHom, Matrix.add_apply, hkl, map_add, map_mul]
        ring
      · simp [c, shiftedR, scaleHom, Matrix.add_apply, hkl, hkj, Matrix.single_mul_apply_of_ne]
  rw [hmat, minor_diagonal_mul, minor_map]
  congr 1
  by_cases hjI : j ∈ I
  · rw [ite_eq_left hjI, ← Finset.mul_prod_erase I c hjI, Finset.prod_eq_one]
    · simp [c]
    · intro k hk; simp [c, (mem_erase.mp hk).1]
  · rw [ite_eq_right hjI, Finset.prod_eq_one]
    · simp
    · intro k hk
      have : k ≠ j := fun h => hjI (h ▸ hk)
      simp [c, this]

/-- **Column scaling**: scaling column `j` of `R` by `1 + ε` rescales `v_j`
and multiplies the generator on `I, J` by `1 + ε [j ∈ J]`. -/
theorem gen_scale_col [CharP F 2] (R : Matrix σ σ F) (j : σ) (I J : Finset σ) :
    minor (shiftedR (R.map ι₀ + ε • (R * Matrix.single j j (1 : F)).map ι₀)) I J =
      (1 + if j ∈ J then C ε else 0) * scaleHom j (minor (shiftedR R) I J) := by
  set c : σ → MvPolynomial σ (DualNumber F) := fun k => 1 + if k = j then C ε else 0
  have h2 : (2 : MvPolynomial σ (DualNumber F)) = 0 := two_eq_zero_dual
  have hmat : shiftedR (R.map ι₀ + ε • (R * Matrix.single j j (1 : F)).map ι₀) =
      (shiftedR R).map (scaleHom j) * diagonal c := by
    refine Matrix.ext fun k l => ?_
    rw [mul_diagonal]
    by_cases hkl : k = l
    · subst hkl
      by_cases hkj : k = j
      · subst hkj
        simp only [c, shiftedR, scaleHom, Matrix.add_apply, Matrix.smul_apply, map_apply,
          diagonal_apply_eq, ite_true, Matrix.mul_single_apply_same, mul_one]
        simp only [map_add, eval₂Hom_C, eval₂Hom_X', RingHom.coe_comp, Function.comp_apply,
          smul_eq_mul, map_mul, ite_true]
        have := one_add_eps_sq (F := F) (σ := σ)
        linear_combination (X k) * this + (-2 * C ε * X k - C ε ^ 2 * X k) * h2
      · simp [c, shiftedR, scaleHom, Matrix.add_apply, hkj, Matrix.mul_single_apply_of_ne]
    · by_cases hlj : l = j
      · subst hlj
        simp [c, shiftedR, scaleHom, Matrix.add_apply, hkl, map_add, map_mul]
        ring
      · simp [c, shiftedR, scaleHom, Matrix.add_apply, hkl, hlj, Matrix.mul_single_apply_of_ne]
  by_cases hIJ : I.card = J.card
  · rw [hmat, minor_mul_diagonal _ _ _ _ hIJ, minor_map, mul_comm]
    congr 1
    by_cases hjJ : j ∈ J
    · rw [ite_eq_left hjJ, ← Finset.mul_prod_erase J c hjJ, Finset.prod_eq_one]
      · simp [c]
      · intro k hk; simp [c, (mem_erase.mp hk).1]
    · rw [ite_eq_right hjJ, Finset.prod_eq_one]
      · simp
      · intro k hk
        have : k ≠ j := fun h => hjJ (h ▸ hk)
        simp [c, this]
  · have h0 : ∀ (N : Matrix σ σ (MvPolynomial σ (DualNumber F))), minor N I J = 0 := by
      intro N; unfold minor; rw [dite_eq_right (fun h => hIJ h.symm)]
    have h0' : minor (shiftedR R) I J = 0 := by
      unfold minor; rw [dite_eq_right (fun h => hIJ h.symm)]
    rw [h0, h0', map_zero, mul_zero]

end Hitting
