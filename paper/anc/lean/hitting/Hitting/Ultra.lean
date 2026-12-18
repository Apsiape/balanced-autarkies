import Hitting.RankMinors
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Ultraproducts of fields

The compactness step of Proposition 6.1 is carried out by an explicit
ultraproduct: for an ultrafilter `U` on an index type `α` and fields `K a`, the quotient of
`∏ a, K a` by the ideal of `U`-almost-everywhere-zero families is a field (`UProd`).  An element
vanishes there iff its coordinates vanish `U`-almost everywhere (`π_eq_zero_iff`), integer
polynomial expressions are computed coordinatewise (`π_aeval`), and the rank of a matrix of fixed
finite size is the `U`-almost-everywhere rank of its coordinates (`eventually_rank_eq`).  This is
the part of Łoś's theorem that the proof needs.
-/

namespace Hitting

open Filter Matrix MvPolynomial

section Ultra

variable {α : Type*} (U : Ultrafilter α) (K : α → Type*) [∀ a, Field (K a)]

/-- The ideal of families vanishing `U`-almost everywhere. -/
def uIdeal : Ideal (∀ a, K a) where
  carrier := {x | ∀ᶠ a in (U : Filter α), x a = 0}
  add_mem' := fun {x y} hx hy => by
    filter_upwards [hx, hy] with a ha hb
    simp [ha, hb]
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    filter_upwards [hx] with a ha
    simp [ha]

lemma mem_uIdeal (x : ∀ a, K a) : x ∈ uIdeal U K ↔ ∀ᶠ a in (U : Filter α), x a = 0 := Iff.rfl

instance uIdeal_isMaximal : (uIdeal U K).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hIJ hx hxJ => ?_⟩
  · rw [mem_uIdeal] at h
    have : ∀ᶠ a in (U : Filter α), False := by
      filter_upwards [h] with a ha
      exact one_ne_zero ha
    exact (Filter.eventually_false_iff_eq_bot.mp this) |> (U.neBot.ne)
  · rw [mem_uIdeal, ← Ultrafilter.eventually_not] at hx
    have h1 : (1 - (fun a => (x a)⁻¹) * x) ∈ uIdeal U K := by
      rw [mem_uIdeal]
      filter_upwards [hx] with a ha
      simp [inv_mul_cancel₀ ha]
    have : (1 : ∀ a, K a) = (fun a => (x a)⁻¹) * x + (1 - (fun a => (x a)⁻¹) * x) := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_left _ hxJ) (hIJ h1)

/-- The ultraproduct field `∏ a, K a / U`. -/
abbrev UProd := (∀ a, K a) ⧸ uIdeal U K

noncomputable instance : Field (UProd U K) := Ideal.Quotient.field _

/-- The quotient map. -/
abbrev upi : (∀ a, K a) →+* UProd U K := Ideal.Quotient.mk _

lemma upi_eq_zero_iff (x : ∀ a, K a) : upi U K x = 0 ↔ ∀ᶠ a in (U : Filter α), x a = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma upi_ne_zero_iff (x : ∀ a, K a) : upi U K x ≠ 0 ↔ ∀ᶠ a in (U : Filter α), x a ≠ 0 := by
  rw [Ne, upi_eq_zero_iff, ← Ultrafilter.eventually_not]

lemma upi_eq_iff (x y : ∀ a, K a) : upi U K x = upi U K y ↔ ∀ᶠ a in (U : Filter α), x a = y a := by
  rw [← sub_eq_zero, ← map_sub, upi_eq_zero_iff]
  simp [sub_eq_zero]

instance charP_UProd [∀ a, CharP (K a) 2] : CharP (UProd U K) 2 := by
  apply CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
  have : (2 : ∀ a, K a) = 0 := by
    funext a; exact CharTwo.two_eq_zero
  rw [← map_ofNat (upi U K) 2, this, map_zero]

end Ultra

section Aeval

/-- A ring hom commutes with evaluation of integer polynomials. -/
lemma map_aeval_int {R S : Type*} [CommRing R] [CommRing S] {_ : Algebra ℤ R} {_ : Algebra ℤ S}
    (φ : R →+* S) {σ : Type*} (x : σ → R) (P : MvPolynomial σ ℤ) :
    φ (aeval x P) = aeval (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [eq_intCast]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Integer polynomial evaluation does not depend on the `ℤ`-algebra instance. -/
lemma aeval_int_eq_eval₂ {R : Type*} [CommRing R] {σ : Type*} {inst : Algebra ℤ R}
    (x : σ → R) (P : MvPolynomial σ ℤ) :
    @aeval ℤ R σ _ _ inst x P = eval₂ (Int.castRingHom R) x P := by
  rw [aeval_def]
  congr 1
  exact RingHom.ext_int _ _

/-- A ring hom commutes with evaluation of integer polynomials (`eval₂` form). -/
lemma map_eval₂_int {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {σ : Type*}
    (x : σ → R) (P : MvPolynomial σ ℤ) :
    φ (eval₂ (Int.castRingHom R) x P) = eval₂ (Int.castRingHom S) (fun i => φ (x i)) P := by
  have : φ.comp (eval₂Hom (Int.castRingHom R) x) =
      eval₂Hom (Int.castRingHom S) (fun i => φ (x i)) := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro i; simp
  exact RingHom.congr_fun this P

variable {α : Type*} (U : Ultrafilter α) (K : α → Type*) [∀ a, Field (K a)]

/-- Integer polynomial expressions in the ultraproduct are computed coordinatewise. -/
lemma upi_eval₂ {σ : Type*} (x : σ → ∀ a, K a) (P : MvPolynomial σ ℤ) :
    eval₂ (Int.castRingHom _) (fun i => upi U K (x i)) P =
      upi U K (fun a => eval₂ (Int.castRingHom (K a)) (fun i => x i a) P) := by
  rw [← map_eval₂_int]
  congr 1
  funext a
  exact map_eval₂_int (Pi.evalRingHom K a) x P

/-- An integer polynomial expression vanishes in the ultraproduct iff it vanishes in `U`-almost
every factor. -/
lemma eval₂_upi_eq_zero_iff {σ : Type*} (x : σ → ∀ a, K a) (P : MvPolynomial σ ℤ) :
    eval₂ (Int.castRingHom _) (fun i => upi U K (x i)) P = 0 ↔
      ∀ᶠ a in (U : Filter α), eval₂ (Int.castRingHom (K a)) (fun i => x i a) P = 0 := by
  rw [upi_eval₂, upi_eq_zero_iff]

end Aeval

section Rank

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Ranks are preserved by field embeddings. -/
lemma rank_map_of_injective {F F' : Type*} [Field F] [Field F'] (φ : F →+* F')
    (A : Matrix m n F) : (A.map φ).rank = A.rank := by
  symm
  apply rank_eq_of_det_eq_zero_iff
  intro k f g
  rw [show (A.map φ).submatrix f g = φ.mapMatrix (A.submatrix f g) from rfl, ← RingHom.map_det,
    map_eq_zero_iff φ φ.injective]

variable {α : Type*} (U : Ultrafilter α) (K : α → Type*) [∀ a, Field (K a)]

/-- **Rank transfer**: the rank of a matrix over the ultraproduct is the rank of its coordinates
for `U`-almost every index. -/
theorem eventually_rank_eq (A : ∀ a, Matrix m n (K a)) :
    ∀ᶠ a in (U : Filter α), (A a).rank =
      (Matrix.of fun i j => upi U K (fun a => A a i j)).rank := by
  classical
  set Aπ : Matrix m n (UProd U K) := Matrix.of fun i j => upi U K (fun a => A a i j)
  have hdet : ∀ k (f : Fin k → m) (g : Fin k → n),
      (Aπ.submatrix f g).det = upi U K (fun a => ((A a).submatrix f g).det) := by
    intro k f g
    set B : Matrix (Fin k) (Fin k) (∀ a, K a) := Matrix.of fun i j => fun a => A a (f i) (g j)
    have h1 : Aπ.submatrix f g = (upi U K).mapMatrix B := by ext i j; rfl
    rw [h1, ← RingHom.map_det]
    congr 1
    funext a
    have h2 : (A a).submatrix f g = (Pi.evalRingHom K a).mapMatrix B := by ext i j; rfl
    rw [h2, ← RingHom.map_det]
    rfl
  have hk : ∀ k, ∀ᶠ a in (U : Filter α), ∀ (f : Fin k → m) (g : Fin k → n),
      (((A a).submatrix f g).det = 0 ↔ (Aπ.submatrix f g).det = 0) := by
    intro k
    by_cases hkm : k ≤ Fintype.card m
    · rw [Filter.eventually_all]
      intro f
      rw [Filter.eventually_all]
      intro g
      rw [hdet]
      by_cases h0 : upi U K (fun a => ((A a).submatrix f g).det) = 0
      · have := (upi_eq_zero_iff U K _).mp h0
        filter_upwards [this] with a ha
        simp [ha, h0]
      · have := (upi_ne_zero_iff U K _).mp h0
        filter_upwards [this] with a ha
        simp [ha, h0]
    · refine Filter.Eventually.of_forall fun a f g => ?_
      obtain ⟨i, j, hij, hfij⟩ : ∃ i j, i ≠ j ∧ f i = f j := by
        by_contra hcon
        push Not at hcon
        have : Function.Injective f := fun i j h => by
          by_contra hne; exact hcon i j hne h
        have := Fintype.card_le_of_injective f this
        simp at this; omega
      have e1 : ((A a).submatrix f g).det = 0 :=
        det_zero_of_row_eq hij (by ext l; simp [hfij])
      have e2 : (Aπ.submatrix f g).det = 0 :=
        det_zero_of_row_eq hij (by ext l; simp [hfij])
      simp [e1, e2]
  have hall : ∀ᶠ a in (U : Filter α), ∀ k ∈ Finset.range (Fintype.card m + 1),
      ∀ (f : Fin k → m) (g : Fin k → n),
        (((A a).submatrix f g).det = 0 ↔ (Aπ.submatrix f g).det = 0) := by
    rw [Filter.eventually_all_finset]
    intro k _
    exact hk k
  filter_upwards [hall] with a ha
  apply rank_eq_of_det_eq_zero_iff
  intro k f g
  by_cases hkm : k ≤ Fintype.card m
  · exact ha k (Finset.mem_range.mpr (by omega)) f g
  · obtain ⟨i, j, hij, hfij⟩ : ∃ i j, i ≠ j ∧ f i = f j := by
      by_contra hcon
      push Not at hcon
      have : Function.Injective f := fun i j h => by
        by_contra hne; exact hcon i j hne h
      have := Fintype.card_le_of_injective f this
      simp at this; omega
    have e1 : ((A a).submatrix f g).det = 0 :=
      det_zero_of_row_eq hij (by ext l; simp [hfij])
    have e2 : (Aπ.submatrix f g).det = 0 :=
      det_zero_of_row_eq hij (by ext l; simp [hfij])
    simp [e1, e2]

end Rank

end Hitting
