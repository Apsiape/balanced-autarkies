import Autarkies.Matching
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Finite

/-!
# Corollary 4.2: sign patterns and L-matrices

`A` is an `n × N` sign pattern (entries `0, ±1`).  A realization is a real matrix with exactly
these signs.  The pattern forces full row rank (is an L-matrix) if every realization has trivial
left kernel.  Rows become variables and columns become signed NAE constraints (`signFamily`).

* `signFamily_maxDef`: if some matching covers all rows, `δ* = N - n`.
* `exists_autarky_of_kernel`: a nonzero left kernel vector of a realization gives a balanced
  autarky (signs of its coordinates) touching every row where it is nonzero.
* `exists_integer_witness`: a nonempty balanced autarky gives an integer realization with entries
  of magnitude at most `n` and a nonzero `{0, ±1}` left kernel vector.
* `not_lMatrix_iff`: for patterns without zero rows, the pattern is not an L-matrix iff the
  family has a nonempty balanced autarky.
* `kernel_of_no_matching`: if no matching covers the rows, `A` itself is rank deficient.
-/

namespace Autarkies

open Finset Matrix

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Rows of the pattern become variables, columns become signed NAE constraints. -/
def signFamily (A : Matrix (Fin n) κ ℤ) : Rows κ (Fin n) :=
  ⟨fun j => univ.filter fun i => A i j ≠ 0, fun j i => if A i j < 0 then 1 else 0⟩

/-- A realization: a real matrix with exactly the signs of `A`. -/
def IsRealization (A : Matrix (Fin n) κ ℤ) (A' : Matrix (Fin n) κ ℝ) : Prop :=
  ∀ i j, (0 < A i j ↔ 0 < A' i j) ∧ (A i j < 0 ↔ A' i j < 0)

/-- The pattern forces full row rank: every realization has trivial left kernel (an L-matrix in
the full-row-rank convention). -/
def IsLMatrix (A : Matrix (Fin n) κ ℤ) : Prop :=
  ∀ A' : Matrix (Fin n) κ ℝ, IsRealization A A' → ∀ v : Fin n → ℝ, v ᵥ* A' = 0 → v = 0

/-- A sign pattern: entries in `{0, ±1}`. -/
def IsSignPattern (A : Matrix (Fin n) κ ℤ) : Prop := ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1

lemma IsRealization.ne_zero_iff {A : Matrix (Fin n) κ ℤ} {A' : Matrix (Fin n) κ ℝ}
    (h : IsRealization A A') (i : Fin n) (j : κ) : A i j ≠ 0 ↔ A' i j ≠ 0 := by
  obtain ⟨h1, h2⟩ := h i j
  constructor
  · intro hA hA'
    rcases lt_or_gt_of_ne hA with h | h
    · exact (lt_irrefl _) (hA' ▸ h2.1 h)
    · exact (lt_irrefl _) (hA' ▸ h1.1 h)
  · intro hA' hA
    rcases lt_or_gt_of_ne hA' with h | h
    · have := h2.2 h; rw [hA] at this; exact lt_irrefl _ this
    · have := h1.2 h; rw [hA] at this; exact lt_irrefl _ this

/-- **Deficiency of the sign family**: if some matching covers all rows of `A`, then
`δ* = N - n`, where `N` is the number of columns. -/
theorem signFamily_maxDef (A : Matrix (Fin n) κ ℤ) (f : Fin n → κ) (hf : Function.Injective f)
    (hfA : ∀ i, A i (f i) ≠ 0) :
    (signFamily A).maxDef univ = (Fintype.card κ : ℤ) - n := by
  rw [Rows.maxDef_eq_card_sub_matchingNumber, card_univ]
  congr 2
  apply le_antisymm
  · obtain ⟨M, -, ⟨g, hg, -⟩, hM⟩ := (signFamily A).exists_matchable_card univ
    rw [← hM]
    have := Fintype.card_le_of_injective g hg
    simpa using this
  · have hrange : ∀ j : ↥(univ.image f), j.1 ∈ Set.range f := fun j => by
      obtain ⟨i, -, hi⟩ := mem_image.1 j.2; exact ⟨i, hi⟩
    let g : ↥(univ.image f) → Fin n := fun j =>
      (Equiv.ofInjective f hf).symm ⟨j.1, hrange j⟩
    have hfg : ∀ j, f (g j) = j.1 := fun j => Equiv.apply_ofInjective_symm hf ⟨j.1, hrange j⟩
    have hM : (signFamily A).Matchable (univ.image f) := by
      refine ⟨g, fun a b hab => Subtype.ext (by rw [← hfg a, ← hfg b, hab]), fun j => ?_⟩
      simp only [signFamily, mem_filter, mem_univ, true_and]
      rw [← hfg j]; exact hfA (g j)
    have := (signFamily A).card_le_matchingNumber (subset_univ _) hM
    rwa [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at this

lemma mul_neg_iff_pos_right' {a b : ℝ} (hb : 0 < b) : a * b < 0 ↔ a < 0 :=
  ⟨fun h => by by_contra hc; push Not at hc; nlinarith, fun h => mul_neg_of_neg_of_pos h hb⟩

lemma zmod2_cases' (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

lemma exists_pos_neg_of_sum_eq_zero {ι' : Type*} (s : Finset ι') (t : ι' → ℝ)
    (hs : ∑ i ∈ s, t i = 0) {i0 : ι'} (hi0 : i0 ∈ s) (ht0 : t i0 ≠ 0) :
    (∃ i ∈ s, 0 < t i) ∧ ∃ i ∈ s, t i < 0 := by
  constructor
  · by_contra h; push Not at h
    have : ∑ i ∈ s, t i < 0 := by
      refine sum_neg' h ⟨i0, hi0, lt_of_le_of_ne (h i0 hi0) ht0⟩
    linarith
  · by_contra h; push Not at h
    have : 0 < ∑ i ∈ s, t i :=
      sum_pos' h ⟨i0, hi0, lt_of_le_of_ne (h i0 hi0) (Ne.symm ht0)⟩
    linarith

/-- The balanced autarky given by the signs of a left kernel vector. -/
noncomputable def kernelAutarky (v : Fin n → ℝ) : Fin n → Option (ZMod 2) :=
  fun i => if v i = 0 then none else some (if v i < 0 then 1 else 0)

lemma lit_kernel (A : Matrix (Fin n) κ ℤ) {A' : Matrix (Fin n) κ ℝ} (hR : IsRealization A A')
    (v : Fin n → ℝ) {i : Fin n} {j : κ} (hv : v i ≠ 0) (hA : A' i j ≠ 0) :
    (if v i < 0 then (1 : ZMod 2) else 0) + (signFamily A).sign j i =
      if v i * A' i j < 0 then 1 else 0 := by
  obtain ⟨h1, h2⟩ := hR i j
  simp only [signFamily]
  rcases lt_or_gt_of_ne hv with hv' | hv' <;> rcases lt_or_gt_of_ne hA with hA' | hA'
  · simp [hv', h2.2 hA', not_lt.2 (mul_pos_of_neg_of_neg hv' hA').le]; decide
  · have : ¬ A i j < 0 := fun h => absurd (h2.1 h) (not_lt.2 hA'.le)
    simp [hv', this, mul_neg_of_neg_of_pos hv' hA']
  · simp [not_lt.2 hv'.le, h2.2 hA', mul_neg_of_pos_of_neg hv' hA']
  · have : ¬ A i j < 0 := fun h => absurd (h2.1 h) (not_lt.2 hA'.le)
    simp [not_lt.2 hv'.le, this, not_lt.2 (mul_pos hv' hA').le]

/-- **A left kernel vector of a realization gives a balanced autarky**: in any
touched column, a vanishing sum of nonzero terms needs both signs. -/
theorem kernelAutarky_isBalancedAutarky (A : Matrix (Fin n) κ ℤ) {A' : Matrix (Fin n) κ ℝ}
    (hR : IsRealization A A') (v : Fin n → ℝ) (hv : v ᵥ* A' = 0) :
    (signFamily A).IsBalancedAutarky univ (kernelAutarky v) := by
  intro j _ ⟨i0, hi0, hs0⟩
  have hv0 : v i0 ≠ 0 := by
    intro h; simp [kernelAutarky, h] at hs0
  have hA0 : A i0 j ≠ 0 := by simpa [signFamily] using hi0
  have hsum : ∑ i, v i * A' i j = 0 := by
    have := congrFun hv j; simpa [vecMul, dotProduct] using this
  obtain ⟨⟨ip, -, hp⟩, ⟨im, -, hm⟩⟩ := exists_pos_neg_of_sum_eq_zero univ (fun i => v i * A' i j)
    hsum (mem_univ i0) (mul_ne_zero hv0 ((hR.ne_zero_iff i0 j).1 hA0))
  have hvp : v ip ≠ 0 := fun h => by simp [h] at hp
  have hvm : v im ≠ 0 := fun h => by simp [h] at hm
  have hAp : A' ip j ≠ 0 := fun h => by simp [h] at hp
  have hAm : A' im j ≠ 0 := fun h => by simp [h] at hm
  refine ⟨ip, ?_, im, ?_, (if v ip < 0 then 1 else 0), (if v im < 0 then 1 else 0),
    by simp [kernelAutarky, hvp], by simp [kernelAutarky, hvm], ?_⟩
  · simpa [signFamily] using (hR.ne_zero_iff ip j).2 hAp
  · simpa [signFamily] using (hR.ne_zero_iff im j).2 hAm
  · rw [lit_kernel A hR v hvp hAp, lit_kernel A hR v hvm hAm, if_neg (not_lt.2 hp.le),
      if_pos hm]
    decide

/-- The `{0, ±1}` vector of a partial assignment: bit `x` gives `(-1)^x`, unassigned gives `0`. -/
def autVec (α : Fin n → Option (ZMod 2)) : Fin n → ℤ := fun i =>
  match α i with
  | none => 0
  | some b => if b = 0 then 1 else -1

lemma autVec_mul_cases (A : Matrix (Fin n) κ ℤ) (hA : IsSignPattern A)
    (α : Fin n → Option (ZMod 2)) (i : Fin n) (j : κ) :
    autVec α i * A i j = 0 ∨ autVec α i * A i j = 1 ∨ autVec α i * A i j = -1 := by
  unfold autVec
  cases α i with
  | none => simp
  | some b =>
    simp only
    rcases hA i j with h | h | h <;> by_cases hb : b = 0 <;> simp [h, hb]

/-- For an assigned variable of a column, the product is `1` iff its literal is `0`. -/
lemma autVec_mul_of_some (A : Matrix (Fin n) κ ℤ) (hA : IsSignPattern A)
    {α : Fin n → Option (ZMod 2)} {i : Fin n} {j : κ} {b : ZMod 2} (hb : α i = some b)
    (hAij : A i j ≠ 0) :
    autVec α i * A i j = if b + (signFamily A).sign j i = 0 then 1 else -1 := by
  simp only [autVec, hb, signFamily]
  rcases hA i j with h | h | h
  · exact absurd h hAij
  · rcases zmod2_cases' b with rfl | rfl <;> simp [h]
  · rcases zmod2_cases' b with rfl | rfl <;> simp [h] <;> decide

/-- **The integer witness**.  A nonempty balanced autarky of the sign family gives
an integer realization with entries of magnitude at most `n` and a nonzero `{0, ±1}` left kernel
vector: in each touched column with `p` positive and `q` negative products `v_i A_ij`, multiply
the positive-product entries by `q` and the negative-product entries by `p`. -/
theorem exists_integer_witness (A : Matrix (Fin n) κ ℤ) (hA : IsSignPattern A)
    {α : Fin n → Option (ZMod 2)} (hα : (signFamily A).IsBalancedAutarky univ α)
    (hne : ((signFamily A).support univ α).Nonempty) :
    ∃ A'' : Matrix (Fin n) κ ℤ, IsRealization A (A''.map fun x => (x : ℝ)) ∧
      (∀ i j, |A'' i j| ≤ n) ∧
      ∃ v : Fin n → ℤ, v ≠ 0 ∧ (∀ i, v i = 0 ∨ v i = 1 ∨ v i = -1) ∧ v ᵥ* A'' = 0 := by
  classical
  let P : κ → ℕ := fun j => (univ.filter fun i => autVec α i * A i j = 1).card
  let Q : κ → ℕ := fun j => (univ.filter fun i => autVec α i * A i j = -1).card
  let A'' : Matrix (Fin n) κ ℤ := fun i j =>
    if autVec α i * A i j = 1 then A i j * Q j else if autVec α i * A i j = -1 then A i j * P j else A i j
  have hwsome : ∀ i, autVec α i ≠ 0 → ∃ b, α i = some b := by
    intro i hi
    cases h : α i with
    | none => simp [autVec, h] at hi
    | some b => exact ⟨b, rfl⟩
  have htouch : ∀ i j, autVec α i * A i j ≠ 0 → 1 ≤ P j ∧ 1 ≤ Q j := by
    intro i j hij
    obtain ⟨b, hb⟩ := hwsome i (left_ne_zero_of_mul hij)
    have hAij : A i j ≠ 0 := right_ne_zero_of_mul hij
    have hi : i ∈ (signFamily A).vars j := by simp [signFamily, hAij]
    obtain ⟨u, hu, v, hv, a, c, ha, hc, hne⟩ := hα j (mem_univ _) ⟨i, hi, by simp [hb]⟩
    have hAu : A u j ≠ 0 := by simpa [signFamily] using hu
    have hAv : A v j ≠ 0 := by simpa [signFamily] using hv
    have eu := autVec_mul_of_some A hA ha hAu
    have ev := autVec_mul_of_some A hA hc hAv
    rcases zmod2_cases' (a + (signFamily A).sign j u) with h1 | h1 <;>
      rcases zmod2_cases' (c + (signFamily A).sign j v) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1] at eu; rw [h2] at ev; simp at eu ev
      exact ⟨card_pos.2 ⟨u, by simp [eu]⟩, card_pos.2 ⟨v, by simp [ev]⟩⟩
    · rw [h1] at eu; rw [h2] at ev; simp at eu ev
      exact ⟨card_pos.2 ⟨v, by simp [ev]⟩, card_pos.2 ⟨u, by simp [eu]⟩⟩
    · exact absurd (h1.trans h2.symm) hne
  refine ⟨A'', ?_, ?_, autVec α, ?_, ?_, ?_⟩
  · intro i j
    show (0 < A i j ↔ 0 < ((A'' i j : ℤ) : ℝ)) ∧ (A i j < 0 ↔ ((A'' i j : ℤ) : ℝ) < 0)
    rcases (autVec_mul_cases A hA α i j :
      autVec α i * A i j = 0 ∨ autVec α i * A i j = 1 ∨ autVec α i * A i j = -1) with h | h | h
    · have e : A'' i j = A i j := by
        show (if _ then _ else if _ then _ else _) = _
        rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide)]
      rw [e]; exact ⟨by rw [Int.cast_pos], by rw [Int.cast_lt_zero]⟩
    · have hQ := (htouch i j (by rw [h]; decide)).2
      have e : A'' i j = A i j * Q j := by
        show (if _ then _ else _) = _
        rw [if_pos h]
      have hQ' : (0 : ℝ) < Q j := by exact_mod_cast hQ
      rw [e, Int.cast_mul, Int.cast_natCast]
      exact ⟨by rw [mul_pos_iff_of_pos_right hQ', Int.cast_pos],
        by rw [mul_neg_iff_pos_right' hQ', Int.cast_lt_zero]⟩
    · have hP := (htouch i j (by rw [h]; decide)).1
      have e : A'' i j = A i j * P j := by
        show (if _ then _ else if _ then _ else _) = _
        rw [if_neg (by rw [h]; decide), if_pos h]
      have hP' : (0 : ℝ) < P j := by exact_mod_cast hP
      rw [e, Int.cast_mul, Int.cast_natCast]
      exact ⟨by rw [mul_pos_iff_of_pos_right hP', Int.cast_pos],
        by rw [mul_neg_iff_pos_right' hP', Int.cast_lt_zero]⟩
  · intro i j
    have hA1 : |A i j| ≤ 1 := by rcases hA i j with h | h | h <;> simp [h]
    have hn : (1 : ℤ) ≤ n := by exact_mod_cast i.pos
    have hQn : (Q j : ℤ) ≤ n := by
      have := card_le_univ (univ.filter fun i => autVec α i * A i j = -1)
      rw [Fintype.card_fin] at this; exact_mod_cast this
    have hPn : (P j : ℤ) ≤ n := by
      have := card_le_univ (univ.filter fun i => autVec α i * A i j = 1)
      rw [Fintype.card_fin] at this; exact_mod_cast this
    simp only [A'']
    split_ifs
    · rw [abs_mul, Nat.abs_cast]; nlinarith [abs_nonneg (A i j)]
    · rw [abs_mul, Nat.abs_cast]; nlinarith [abs_nonneg (A i j)]
    · linarith
  · obtain ⟨i, hi⟩ := hne
    have hs := (mem_filter.1 hi).2
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
    intro h0
    have := congrFun h0 i
    simp only [autVec, hb, Pi.zero_apply] at this
    split_ifs at this <;> omega
  · intro i
    simp only [autVec]
    cases α i with
    | none => simp
    | some b => by_cases hb : b = 0 <;> simp [hb]
  · funext j
    simp only [vecMul, dotProduct, Pi.zero_apply]
    have hterm : ∀ i, autVec α i * A'' i j =
        (if autVec α i * A i j = 1 then (Q j : ℤ) else 0) +
          (if autVec α i * A i j = -1 then -(P j : ℤ) else 0) := by
      intro i
      rcases (autVec_mul_cases A hA α i j :
        autVec α i * A i j = 0 ∨ autVec α i * A i j = 1 ∨ autVec α i * A i j = -1) with h | h | h
      · have h1 : autVec α i * A i j ≠ 1 := by rw [h]; decide
        have h2 : autVec α i * A i j ≠ -1 := by rw [h]; decide
        have e : A'' i j = A i j := by
          show (if _ then _ else if _ then _ else _) = _
          rw [if_neg h1, if_neg h2]
        rw [e, if_neg h1, if_neg h2, h]; simp
      · have h2 : autVec α i * A i j ≠ -1 := by rw [h]; decide
        have e : A'' i j = A i j * Q j := by
          show (if _ then _ else _) = _
          rw [if_pos h]
        rw [e, if_pos h, if_neg h2, add_zero, ← mul_assoc, h, one_mul]
      · have h1 : autVec α i * A i j ≠ 1 := by rw [h]; decide
        have e : A'' i j = A i j * P j := by
          show (if _ then _ else if _ then _ else _) = _
          rw [if_neg h1, if_pos h]
        rw [e, if_neg h1, if_pos h, zero_add, ← mul_assoc, h]; ring
    rw [sum_congr rfl fun i _ => hterm i, sum_add_distrib, ← sum_filter, ← sum_filter,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    simp only [P, Q]
    ring

lemma isRealization_cast (A : Matrix (Fin n) κ ℤ) :
    IsRealization A (A.map fun x => (x : ℝ)) := fun i j => by
  simp only [Matrix.map_apply, Int.cast_pos, Int.cast_lt_zero, iff_self, and_self]

/-- **Corollary 4.2, the matching case**.  For a sign pattern without zero rows,
the pattern fails to force full row rank iff the sign family has a nonempty balanced autarky. -/
theorem not_lMatrix_iff (A : Matrix (Fin n) κ ℤ) (hA : IsSignPattern A)
    (hrows : ∀ i, ∃ j, A i j ≠ 0) :
    ¬ IsLMatrix A ↔ ∃ α, (signFamily A).IsBalancedAutarky univ α ∧
      ((signFamily A).support univ α).Nonempty := by
  constructor
  · intro hL
    unfold IsLMatrix at hL
    push Not at hL
    obtain ⟨A', hR, v, hv, hv0⟩ := hL
    refine ⟨kernelAutarky v, kernelAutarky_isBalancedAutarky A hR v hv, ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    obtain ⟨j, hj⟩ := hrows i
    refine ⟨i, mem_filter.2 ⟨(Rows.mem_varsOf _).2 ⟨j, mem_univ _, by simp [signFamily, hj]⟩, ?_⟩⟩
    simp only [kernelAutarky]
    rw [if_neg (by simpa using hi)]; rfl
  · rintro ⟨α, hα, hne⟩ hL
    obtain ⟨A'', hR, -, v, hv0, -, hv⟩ := exists_integer_witness A hA hα hne
    have h := hL _ hR (fun i => (v i : ℝ)) (by
      funext j
      have := congrFun hv j
      simp only [vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at this ⊢
      exact_mod_cast this)
    apply hv0
    funext i
    have := congrFun h i
    simp only [Pi.zero_apply] at this ⊢
    exact_mod_cast this

/-- **Corollary 4.2, the case without a matching**: if no matching of the support
graph covers all rows, `A` itself (a realization of its own pattern) has a nonzero left kernel
vector, so every maximal minor vanishes. -/
theorem kernel_of_no_matching (A : Matrix (Fin n) κ ℤ)
    (h : ¬ ∃ f : Fin n → κ, Function.Injective f ∧ ∀ i, A i (f i) ≠ 0) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ v ᵥ* (A.map fun x => (x : ℝ)) = 0 := by
  classical
  let t : Fin n → Finset κ := fun i => univ.filter fun j => A i j ≠ 0
  have hHall : ¬ ∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card := by
    intro hall
    obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).1 hall
    exact h ⟨f, hf, fun i => (mem_filter.1 (hft i)).2⟩
  push Not at hHall
  obtain ⟨s, hs⟩ := hHall
  set N := s.biUnion t
  let g : s → (N → ℝ) := fun i c => (A i c : ℝ)
  have hnli : ¬ LinearIndependent ℝ g := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at this
    omega
  obtain ⟨c, hc, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  refine ⟨fun i => if hi : i ∈ s then c ⟨i, hi⟩ else 0, ?_, ?_⟩
  · intro h0
    have := congrFun h0 i0.1
    simp only [i0.2, dite_true, Pi.zero_apply, Subtype.coe_eta] at this
    exact hi0 this
  · funext j
    simp only [vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← sum_subset (subset_univ s) (fun i _ hi => by simp [hi])]
    rw [← sum_coe_sort s]
    simp only [Subtype.coe_prop, dite_true, Subtype.coe_eta]
    by_cases hj : j ∈ N
    · have := congrFun hc ⟨j, hj⟩
      simpa [g, Finset.sum_apply] using this
    · refine sum_eq_zero fun i _ => ?_
      have : A i j = 0 := by
        by_contra hne
        exact hj (mem_biUnion.2 ⟨i, i.2, mem_filter.2 ⟨mem_univ _, hne⟩⟩)
      simp [this]

/-- **Corollary 4.2**, the mathematical content.  Let `A` be an `n × N` sign
pattern.
1. If no matching covers the rows, `A` itself is a rank-deficient realization.
2. Otherwise the sign family has maximum deficiency `N - n`, and `A` fails to force full row rank
   iff the family has a nonempty balanced autarky; in that case there is a rank-deficient
   integer realization with entries of magnitude at most `n` (and a `{0, ±1}` kernel vector).
Deciding the balanced-autarky condition at maximum deficiency `k = N - n` is Theorem A. -/
theorem corollary_4_2 (A : Matrix (Fin n) κ ℤ) (hA : IsSignPattern A) :
    ((¬ ∃ f : Fin n → κ, Function.Injective f ∧ ∀ i, A i (f i) ≠ 0) →
      ∃ v : Fin n → ℝ, v ≠ 0 ∧ v ᵥ* (A.map fun x => (x : ℝ)) = 0) ∧
    (∀ f : Fin n → κ, Function.Injective f → (∀ i, A i (f i) ≠ 0) →
      (signFamily A).maxDef univ = (Fintype.card κ : ℤ) - n ∧
      (¬ IsLMatrix A ↔ ∃ α, (signFamily A).IsBalancedAutarky univ α ∧
        ((signFamily A).support univ α).Nonempty) ∧
      (¬ IsLMatrix A → ∃ A'' : Matrix (Fin n) κ ℤ, IsRealization A (A''.map fun x => (x : ℝ)) ∧
        (∀ i j, |A'' i j| ≤ n) ∧
        ∃ v : Fin n → ℤ, v ≠ 0 ∧ (∀ i, v i = 0 ∨ v i = 1 ∨ v i = -1) ∧ v ᵥ* A'' = 0)) := by
  refine ⟨kernel_of_no_matching A, fun f hf hfA => ?_⟩
  have hrows : ∀ i, ∃ j, A i j ≠ 0 := fun i => ⟨f i, hfA i⟩
  refine ⟨signFamily_maxDef A f hf hfA, not_lMatrix_iff A hA hrows, fun hL => ?_⟩
  obtain ⟨α, hα, hne⟩ := (not_lMatrix_iff A hA hrows).1 hL
  exact exists_integer_witness A hA hα hne

end Autarkies
