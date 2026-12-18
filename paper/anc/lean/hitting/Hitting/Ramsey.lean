import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

/-!
# Finite Ramsey theorem for hypergraphs (cited as [ramsey])

Used in the proof of Proposition 6.1.  We prove it here: every colouring of
the `r`-subsets of a large enough finite linearly ordered set with `c` colours has a large
homogeneous subset (`ramsey`), and the same simultaneously for finitely many colourings of
possibly different arities (`ramsey_multi`, the "successive extractions" of Proposition 6.1).

The proof is the classical one: an end-homogeneous set (the colour of an `(r+1)`-set depends only
on its least element) is built greedily from the theorem for `r`, then pigeonhole.
-/

namespace Hitting

open Finset

/-- `Y` is homogeneous for the colouring `col` of `r`-subsets. -/
def Homog {α C : Type*} (col : Finset α → C) (r : ℕ) (Y : Finset α) : Prop :=
  ∀ A ⊆ Y, ∀ B ⊆ Y, A.card = r → B.card = r → col A = col B

lemma Homog.mono {α C : Type*} {col : Finset α → C} {r : ℕ} {Y Y' : Finset α}
    (h : Homog col r Y) (hY : Y' ⊆ Y) : Homog col r Y' :=
  fun A hA B hB => h A (hA.trans hY) B (hB.trans hY)

/-- The finite Ramsey property for `r`-subsets and `c` colours; the bound `N` is uniform in the
ordered ground set. -/
def RamseyProp (r c : ℕ) : Prop :=
  ∀ m, ∃ N, ∀ {α : Type} [LinearOrder α] (X : Finset α), N ≤ X.card →
    ∀ col : Finset α → Fin c, ∃ Y ⊆ X, m ≤ Y.card ∧ Homog col r Y

lemma ramseyProp_zero (c : ℕ) : RamseyProp 0 c := by
  intro m
  refine ⟨m, fun X hX col => ⟨X, subset_refl _, hX, ?_⟩⟩
  intro A _ B _ hA hB
  rw [card_eq_zero.mp hA, card_eq_zero.mp hB]

/-- End-homogeneous sets: the colour of an `(r+1)`-subset depends only on its least element. -/
lemma end_homog {r c : ℕ} (hR : RamseyProp r c) (k : ℕ) :
    ∃ N, ∀ {α : Type} [LinearOrder α] (X : Finset α), N ≤ X.card →
      ∀ col : Finset α → Fin c, ∃ Y ⊆ X, k ≤ Y.card ∧ ∃ f : α → Fin c,
        ∀ A ⊆ Y, A.card = r + 1 → ∀ x ∈ A, (∀ y ∈ A, x ≤ y) → col A = f x := by
  induction k with
  | zero =>
    refine ⟨0, fun X _ col => ⟨∅, empty_subset _, le_refl _, fun _ => col ∅, ?_⟩⟩
    intro A hA hcard
    rw [subset_empty.mp hA] at hcard
    simp at hcard
  | succ k ih =>
    obtain ⟨Nk, hNk⟩ := ih
    obtain ⟨N', hN'⟩ := hR Nk
    refine ⟨N' + 1, fun {α} _ X hX col => ?_⟩
    have hXne : X.Nonempty := card_pos.mp (by omega)
    set x := X.min' hXne
    have hxX : x ∈ X := min'_mem X hXne
    have hxmin : ∀ y ∈ X, x ≤ y := fun y hy => min'_le X y hy
    set X' := X.erase x
    have hX' : N' ≤ X'.card := by rw [card_erase_of_mem hxX]; omega
    obtain ⟨Y', hY'X', hY'card, hY'hom⟩ := hN' X' hX' (fun A => col (insert x A))
    obtain ⟨Y'', hY''Y', hY''card, f'', hf''⟩ := hNk Y' hY'card col
    classical
    let c₀ : Fin c := if h : ∃ B ⊆ Y', B.card = r then col (insert x (Classical.choose h))
      else col ∅
    have hxY' : x ∉ Y' := fun h => by simpa [X'] using hY'X' h
    refine ⟨insert x Y'', ?_, ?_, Function.update f'' x c₀, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hxX
      · exact mem_of_mem_erase (hY'X' (hY''Y' hy))
    · rw [card_insert_of_notMem (fun h => hxY' (hY''Y' h))]; omega
    · intro A hA hcard z hz hzmin
      by_cases hxA : x ∈ A
      · have hzx : z = x := le_antisymm (hzmin x hxA) (hxmin z (by
          rcases mem_insert.mp (hA hz) with rfl | h
          · exact hxX
          · exact mem_of_mem_erase (hY'X' (hY''Y' h))))
        rw [hzx] at hz ⊢
        rw [Function.update_self]
        have hB : A.erase x ⊆ Y' := by
          intro y hy
          rcases mem_insert.mp (hA (mem_of_mem_erase hy)) with h | h
          · exact absurd h (ne_of_mem_erase hy)
          · exact hY''Y' h
        have hBcard : (A.erase x).card = r := by rw [card_erase_of_mem hz, hcard]; rfl
        have hex : ∃ B ⊆ Y', B.card = r := ⟨A.erase x, hB, hBcard⟩
        have hc0 : c₀ = col (insert x (Classical.choose hex)) := by
          simp only [c₀]; rw [dite_eq_left hex]
        rw [hc0]
        have := hY'hom (A.erase x) hB (Classical.choose hex) (Classical.choose_spec hex).1
          hBcard (Classical.choose_spec hex).2
        simp only at this
        rwa [insert_erase hz] at this
      · have hAY'' : A ⊆ Y'' := by
          intro y hy
          rcases mem_insert.mp (hA hy) with h | h
          · exact absurd (h ▸ hy) hxA
          · exact h
        have hzx : z ≠ x := fun h => hxA (h ▸ hz)
        rw [Function.update_of_ne hzx]
        exact hf'' A hAY'' hcard z hz hzmin

theorem ramseyProp_succ {r c : ℕ} (hR : RamseyProp r c) : RamseyProp (r + 1) c := by
  intro m
  obtain ⟨N, hN⟩ := end_homog hR (c * m)
  refine ⟨N, fun {α} _ X hX col => ?_⟩
  obtain ⟨Y, hYX, hYcard, f, hf⟩ := hN X hX col
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; exact (col ∅).elim0
    · exact h
  classical
  obtain ⟨y, -, hy⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := Y) (t := univ)
    (f := f) (fun _ _ => mem_univ _) ⟨⟨0, hc⟩, mem_univ _⟩ (by simpa using hYcard)
  refine ⟨Y.filter (fun x => f x = y), (filter_subset _ _).trans hYX, hy, ?_⟩
  have key : ∀ A ⊆ Y.filter (fun x => f x = y), A.card = r + 1 → col A = y := by
    intro A hA hcard
    have hne : A.Nonempty := card_pos.mp (by omega)
    rw [hf A (hA.trans (filter_subset _ _)) hcard (A.min' hne) (min'_mem A hne)
      (fun z hz => min'_le A z hz)]
    exact (mem_filter.mp (hA (min'_mem A hne))).2
  intro A hA B hB hAc hBc
  rw [key A hA hAc, key B hB hBc]

/-- **Finite Ramsey theorem.** -/
theorem ramsey (r c : ℕ) : RamseyProp r c := by
  induction r with
  | zero => exact ramseyProp_zero c
  | succ r ih => exact ramseyProp_succ ih

/-- **Successive Ramsey extractions**: finitely many colourings, of
possibly different arities, admit a common large homogeneous set. -/
theorem ramsey_multi {ι : Type*} (s : Finset ι) (ar : ι → ℕ) (c m : ℕ) :
    ∃ N, ∀ {α : Type} [LinearOrder α] (X : Finset α), N ≤ X.card →
      ∀ col : ι → Finset α → Fin c, ∃ Y ⊆ X, m ≤ Y.card ∧ ∀ i ∈ s, Homog (col i) (ar i) Y := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    exact ⟨m, fun X hX col => ⟨X, subset_refl _, hX, fun i hi => absurd hi (notMem_empty i)⟩⟩
  | insert i s _ ih =>
    obtain ⟨Ns, hNs⟩ := ih m
    obtain ⟨N, hN⟩ := ramsey (ar i) c Ns
    refine ⟨N, fun {α} _ X hX col => ?_⟩
    obtain ⟨Y₁, hY₁X, hY₁card, hY₁⟩ := hN X hX (col i)
    obtain ⟨Y, hYY₁, hYcard, hY⟩ := hNs Y₁ hY₁card col
    refine ⟨Y, hYY₁.trans hY₁X, hYcard, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact hY₁.mono hYY₁
    · exact hY j hj

end Hitting
