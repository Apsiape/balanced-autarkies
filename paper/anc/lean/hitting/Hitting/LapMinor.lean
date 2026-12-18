import Hitting.Defs

/-!
# Laplace expansion of minors and a kernel-computable evaluation

In characteristic two, `minor A (insert i I) J = Σ_{j ∈ J} A i j · minor A I (J ∖ {j})`
(`minor_insert`).  Iterating it along a list of rows gives `lapMinor`, a structurally recursive
expression that the kernel can evaluate (`minor_fin_eq_lapMinor`).  This is how the concrete
examples of Appendix A are checked by `decide`.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {R : Type*} [CommRing R]

/-- **Laplace expansion along a row** (characteristic two). -/
theorem minor_insert [CharP R 2] (A : Matrix ι ι R) (i : ι) (I J : Finset ι) (hi : i ∉ I)
    (hc : I.card + 1 = J.card) :
    minor A (insert i I) J = ∑ j ∈ J, A i j * minor A I (J.erase j) := by
  classical
  set k := I.card
  let fI : Fin k ↪o ι := I.orderEmbOfFin rfl
  let f : Fin (k + 1) → ι := Fin.cons i fI
  have hf : Function.Injective f := by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, fI.injective⟩
    rw [range_orderEmbOfFin]
    exact hi
  let g : Fin (k + 1) ↪o ι := J.orderEmbOfFin hc.symm
  have h1 : univ.map ⟨f, hf⟩ = insert i I := by
    ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_insert]
    constructor
    · rintro ⟨r, rfl⟩
      refine Fin.cases ?_ (fun r => ?_) r
      · left; rfl
      · right; simp only [f, Fin.cons_succ]; exact I.orderEmbOfFin_mem rfl r
    · rintro (rfl | hx)
      · exact ⟨0, rfl⟩
      · obtain ⟨r, hr⟩ : x ∈ Set.range fI := by rw [range_orderEmbOfFin]; exact hx
        exact ⟨r.succ, by simp only [f, Fin.cons_succ]; exact hr⟩
  have h2 : univ.map ⟨g, g.injective⟩ = J := by
    ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨r, rfl⟩; exact J.orderEmbOfFin_mem hc.symm r
    · intro hx
      obtain ⟨r, hr⟩ : x ∈ Set.range g := by rw [range_orderEmbOfFin]; exact hx
      exact ⟨r, hr⟩
  have hfI : univ.map ⟨fI, fI.injective⟩ = I := by
    ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨r, rfl⟩; exact I.orderEmbOfFin_mem rfl r
    · intro hx
      obtain ⟨r, hr⟩ : x ∈ Set.range fI := by rw [range_orderEmbOfFin]; exact hx
      exact ⟨r, hr⟩
  have hgc : ∀ c : Fin (k + 1), Function.Injective (fun r => g (c.succAbove r)) :=
    fun c => g.injective.comp (Fin.succAbove_right_injective)
  have h3 : ∀ c : Fin (k + 1), univ.map ⟨fun r => g (c.succAbove r), hgc c⟩ = J.erase (g c) := by
    intro c
    ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_erase]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨fun h => Fin.succAbove_ne c r (g.injective h), J.orderEmbOfFin_mem hc.symm _⟩
    · rintro ⟨hne, hx⟩
      obtain ⟨r, hr⟩ : x ∈ Set.range g := by rw [range_orderEmbOfFin]; exact hx
      have hrc : r ≠ c := fun h => hne (by rw [← hr, h])
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hrc
      exact ⟨y, hr⟩
  have hneg : ∀ c : Fin (k + 1), ((-1 : R) ^ (c : ℕ)) = 1 := by
    intro c; rw [CharTwo.neg_eq, one_pow]
  rw [← h1, ← h2, ← det_submatrix_eq_minor A f g hf g.injective, det_succ_row_zero]
  rw [show (∑ j ∈ univ.map ⟨g, g.injective⟩, A i j *
        minor A I ((univ.map ⟨g, g.injective⟩).erase j))
      = ∑ c : Fin (k + 1), A i (g c) * minor A I ((univ.map ⟨g, g.injective⟩).erase (g c)) from
      sum_map _ _ _]
  apply sum_congr rfl
  intro c _
  rw [hneg, one_mul]
  congr 1
  rw [h2, ← h3 c, ← hfI, ← det_submatrix_eq_minor]
  rfl

/-- Iterated Laplace expansion along a list of rows: kernel-computable. -/
def lapMinor (A : Matrix ι ι R) : List ι → Finset ι → R
  | [], J => if J = ∅ then 1 else 0
  | i :: l, J => ∑ j ∈ J, A i j * lapMinor A l (J.erase j)

theorem minor_eq_lapMinor [CharP R 2] (A : Matrix ι ι R) :
    ∀ (l : List ι), l.Nodup → ∀ J : Finset ι, l.length = J.card →
      minor A l.toFinset J = lapMinor A l J
  | [], _, J, h => by
    have hJ : J = ∅ := card_eq_zero.mp h.symm
    subst hJ
    simp [lapMinor]
  | i :: l, hnd, J, h => by
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, minor_insert A i l.toFinset J (by simpa using hnd.1)
      (by rw [List.toFinset_card_of_nodup hnd.2]; simpa using h), lapMinor]
    apply sum_congr rfl
    intro j hj
    rw [minor_eq_lapMinor A l hnd.2 (J.erase j)
      (by rw [card_erase_of_mem hj]; simp at h; omega)]

theorem minor_fin_eq_lapMinor [CharP R 2] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n)) (h : I.card = J.card) :
    minor A I J = lapMinor A ((List.finRange n).filter (· ∈ I)) J := by
  have hnd : ((List.finRange n).filter (· ∈ I)).Nodup := (List.nodup_finRange n).filter _
  have hto : ((List.finRange n).filter (· ∈ I)).toFinset = I := by
    ext x; simp
  have hlen : ((List.finRange n).filter (· ∈ I)).length = J.card := by
    rw [← List.toFinset_card_of_nodup hnd, hto, h]
  rw [← minor_eq_lapMinor A _ hnd J hlen, hto]

end Hitting
