import Hitting.LapMinor

/-!
# Minors of block-diagonal matrices (used for the direct sums of Appendix A)

In characteristic two, for a matrix `M` that is block diagonal with respect to a predicate `P`
(`M i j ≠ 0 → (P i ↔ P j)`):
* if the row and column sets have different numbers of `P`-labels, the minor vanishes
  (`minor_eq_zero_of_filter_card_ne`);
* otherwise the minor factors into the `P` part and the `¬P` part (`minor_two_blocks`).
For a labelling `blk : ι → β` of blocks, `minor_blocks` factors a minor into the product of its
block minors.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {R : Type*} [CommRing R]

lemma minor_of_card_ne (A : Matrix ι ι R) {I J : Finset ι} (h : I.card ≠ J.card) :
    minor A I J = 0 := by
  unfold minor
  rw [dite_eq_right_iff]
  intro h'; exact absurd h'.symm h

variable [CharP R 2]

/-- Mismatched block counts give a zero minor. -/
theorem minor_eq_zero_of_filter_card_ne (M : Matrix ι ι R) (P : ι → Prop) [DecidablePred P]
    (hM : ∀ i j, M i j ≠ 0 → (P i ↔ P j)) :
    ∀ n, ∀ I J : Finset ι, I.card = n → (I.filter P).card ≠ (J.filter P).card →
      minor M I J = 0 := by
  intro n
  induction n with
  | zero =>
    intro I J hI hne
    have hI0 : I = ∅ := card_eq_zero.mp hI
    by_cases hJ : J = ∅
    · subst hI0 hJ; simp at hne
    · exact minor_of_card_ne M (by rw [hI]; exact (Nat.pos_of_ne_zero (by
        rwa [Ne, card_eq_zero])).ne)
  | succ n ih =>
    intro I J hI hne
    by_cases hIJ : I.card = J.card
    · obtain ⟨i, hi⟩ : I.Nonempty := card_pos.mp (by omega)
      have hI' : (I.erase i).card + 1 = J.card := by rw [card_erase_of_mem hi]; omega
      rw [← insert_erase hi, minor_insert M i (I.erase i) J (notMem_erase i I) hI']
      apply sum_eq_zero
      intro j hj
      by_cases hij : M i j = 0
      · rw [hij, zero_mul]
      · have hPij := hM i j hij
        rw [ih (I.erase i) (J.erase j) (by rw [card_erase_of_mem hi]; omega), mul_zero]
        rw [filter_erase, filter_erase]
        by_cases hPi : P i
        · have hPj : P j := hPij.mp hPi
          rw [card_erase_of_mem (mem_filter.mpr ⟨hi, hPi⟩),
            card_erase_of_mem (mem_filter.mpr ⟨hj, hPj⟩)]
          have h1 : 0 < (I.filter P).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hPi⟩⟩
          have h2 : 0 < (J.filter P).card := card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, hPj⟩⟩
          omega
        · have hPj : ¬ P j := fun h => hPi (hPij.mpr h)
          rw [erase_eq_of_notMem (fun h => hPi (mem_filter.mp h).2),
            erase_eq_of_notMem (fun h => hPj (mem_filter.mp h).2)]
          exact hne
    · exact minor_of_card_ne M hIJ

/-- **Two blocks**: with equal `P`-counts, a minor factors into its `P` and `¬P` parts. -/
theorem minor_two_blocks (M : Matrix ι ι R) (P : ι → Prop) [DecidablePred P]
    (hM : ∀ i j, M i j ≠ 0 → (P i ↔ P j)) :
    ∀ k, ∀ I J : Finset ι, (I.filter P).card = k → (J.filter P).card = k →
      minor M I J = minor M (I.filter P) (J.filter P) *
        minor M (I.filter fun x => ¬ P x) (J.filter fun x => ¬ P x) := by
  intro k
  induction k with
  | zero =>
    intro I J hI hJ
    have h1 : I.filter P = ∅ := card_eq_zero.mp hI
    have h2 : J.filter P = ∅ := card_eq_zero.mp hJ
    have h3 : I.filter (fun x => ¬ P x) = I := by
      rw [filter_true_of_mem]
      intro x hx hPx
      have : x ∈ I.filter P := mem_filter.mpr ⟨hx, hPx⟩
      rw [h1] at this; exact notMem_empty x this
    have h4 : J.filter (fun x => ¬ P x) = J := by
      rw [filter_true_of_mem]
      intro x hx hPx
      have : x ∈ J.filter P := mem_filter.mpr ⟨hx, hPx⟩
      rw [h2] at this; exact notMem_empty x this
    rw [h1, h2, h3, h4, minor_empty, one_mul]
  | succ k ih =>
    intro I J hI hJ
    have hIJ' := card_filter_add_card_filter_not (s := I) P
    have hJJ' := card_filter_add_card_filter_not (s := J) P
    by_cases hIJ : I.card = J.card
    · obtain ⟨i, hiP⟩ : (I.filter P).Nonempty := card_pos.mp (by omega)
      have hi : i ∈ I := (mem_filter.mp hiP).1
      have hPi : P i := (mem_filter.mp hiP).2
      have hI' : (I.erase i).card + 1 = J.card := by rw [card_erase_of_mem hi]; omega
      have hIP' : ((I.filter P).erase i).card + 1 = (J.filter P).card := by
        rw [card_erase_of_mem hiP]; omega
      have hnotP : (I.erase i).filter (fun x => ¬ P x) = I.filter (fun x => ¬ P x) := by
        rw [filter_erase, erase_eq_of_notMem
          (fun h : i ∈ I.filter (fun x => ¬ P x) => (mem_filter.mp h).2 hPi)]
      have e1 : minor M I J = ∑ j ∈ J, M i j * minor M (I.erase i) (J.erase j) := by
        conv_lhs => rw [← insert_erase hi]
        exact minor_insert M i (I.erase i) J (notMem_erase i I) hI'
      have e2 : minor M (I.filter P) (J.filter P) = ∑ j ∈ J.filter P,
          M i j * minor M ((I.filter P).erase i) ((J.filter P).erase j) := by
        conv_lhs => rw [← insert_erase hiP]
        exact minor_insert M i _ _ (notMem_erase i _) hIP'
      have hsupp : ∀ j ∈ J, M i j * minor M (I.erase i) (J.erase j) ≠ 0 → P j := by
        intro j _ hj
        by_contra hPj
        apply hj
        have : M i j = 0 := by
          by_contra h0
          exact hPj ((hM i j h0).mp hPi)
        rw [this, zero_mul]
      rw [e1, e2, sum_mul, ← sum_filter_of_ne (s := J) (p := P)
        (f := fun j => M i j * minor M (I.erase i) (J.erase j)) hsupp]
      apply sum_congr rfl
      intro j hjP
      have hPj := (mem_filter.mp hjP).2
      have hnotPJ : (J.erase j).filter (fun x => ¬ P x) = J.filter (fun x => ¬ P x) := by
        rw [filter_erase, erase_eq_of_notMem
          (fun h : j ∈ J.filter (fun x => ¬ P x) => (mem_filter.mp h).2 hPj)]
      rw [ih (I.erase i) (J.erase j) (by rw [filter_erase, card_erase_of_mem hiP]; omega)
        (by
          have h' : (J.filter fun x => P x).card = k + 1 := hJ
          rw [filter_erase, card_erase_of_mem hjP]; omega), filter_erase, filter_erase,
        hnotP, hnotPJ]
      ring
    · rw [minor_of_card_ne M hIJ, minor_of_card_ne M (I := I.filter fun x => ¬ P x)
        (J := J.filter fun x => ¬ P x) (by omega), mul_zero]

/-- **Block factorization** of minors: for `M` block diagonal with respect to `blk`, a minor
whose rows and columns lie in the blocks of `S` and have matching counts in each block is the
product of its block minors. -/
theorem minor_blocks {β : Type*} [DecidableEq β] (M : Matrix ι ι R) (blk : ι → β)
    (hM : ∀ i j, M i j ≠ 0 → blk i = blk j) (S : Finset β) :
    ∀ I J : Finset ι, (∀ x ∈ I, blk x ∈ S) → (∀ x ∈ J, blk x ∈ S) →
      (∀ b ∈ S, (I.filter (blk · = b)).card = (J.filter (blk · = b)).card) →
      minor M I J = ∏ b ∈ S, minor M (I.filter (blk · = b)) (J.filter (blk · = b)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro I J hI hJ _
    have h1 : I = ∅ := eq_empty_of_forall_notMem fun x hx => notMem_empty _ (hI x hx)
    have h2 : J = ∅ := eq_empty_of_forall_notMem fun x hx => notMem_empty _ (hJ x hx)
    subst h1 h2; simp
  | insert b S hb ih =>
    intro I J hI hJ hc
    have hM' : ∀ i j, M i j ≠ 0 → ((blk i = b) ↔ (blk j = b)) := by
      intro i j h; rw [hM i j h]
    rw [minor_two_blocks M (blk · = b) hM' _ I J rfl (hc b (mem_insert_self b S)).symm,
      prod_insert hb]
    congr 1
    have hfilt : ∀ (K : Finset ι), ∀ b' ∈ S,
        (K.filter fun x => ¬ blk x = b).filter (blk · = b') = K.filter (blk · = b') := by
      intro K b' hb'
      rw [filter_filter]
      apply filter_congr
      intro x _
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨fun h' => hb (by rw [← h', h]; exact hb'), h⟩
    rw [ih _ _ (fun x hx => ?_) (fun x hx => ?_) (fun b' hb' => ?_)]
    · exact prod_congr rfl fun b' hb' => by rw [hfilt I b' hb', hfilt J b' hb']
    · obtain ⟨hxI, hxb⟩ := mem_filter.mp hx
      rcases mem_insert.mp (hI x hxI) with h | h
      · exact absurd h hxb
      · exact h
    · obtain ⟨hxJ, hxb⟩ := mem_filter.mp hx
      rcases mem_insert.mp (hJ x hxJ) with h | h
      · exact absurd h hxb
      · exact h
    · rw [hfilt I b' hb', hfilt J b' hb']
      exact hc b' (mem_insert_of_mem hb')

end Hitting
