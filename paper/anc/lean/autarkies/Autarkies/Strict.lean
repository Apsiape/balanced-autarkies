import Autarkies.Basic

/-!
# Strict families: refinement to pairs, forests and models

Section 2 ("Why literal pairs are enough").  We prove the special case of
Lemma 2.1 (forest selection) that the paper actually uses in Sections 3 and 4: when every row
carries the complete graph on its variables (optionally restricted to pairs that disagree in a
given model), one pair per row can be selected so that the selected pairs again form a strict
family, i.e. a forest.  The proof is elementary (a submodularity argument), with no appeal to
Rado's theorem or matroid intersection.  Consequences: every strict family has a full model
, and the rooted tree of selected pairs fixes every bit.
-/

namespace Autarkies

open Finset

variable {ι V : Type*} [DecidableEq V]

namespace Rows

variable (R : Rows ι V)

/-- Replace the variable set of row `i` by `S` (signs unchanged). -/
def setVars [DecidableEq ι] (i : ι) (S : Finset V) : Rows ι V :=
  ⟨Function.update R.vars i S, R.sign⟩

lemma card_vars_ge_two {F : Finset ι} (hs : R.Strict F) {i : ι} (hi : i ∈ F) :
    2 ≤ (R.vars i).card := by
  have := hs {i} (by simpa using hi) (singleton_nonempty i)
  simpa [varsOf] using this

/-- If shrinking row `i` by `u` destroys strictness, there is a tight subfamily through `i`
in which `u` occurs only in row `i`. -/
lemma tight_of_not_strict_setVars [DecidableEq ι] {F : Finset ι} (hs : R.Strict F) {i : ι}
    {u : V} (hnot : ¬ (R.setVars i ((R.vars i).erase u)).Strict F) :
    ∃ J ⊆ F, i ∈ J ∧ (R.varsOf J).card = J.card + 1 ∧ ∀ j ∈ J, j ≠ i → u ∉ R.vars j := by
  simp only [Strict, not_forall, not_le, exists_prop] at hnot
  obtain ⟨J, hJF, hJne, hlt⟩ := hnot
  set R' := R.setVars i ((R.vars i).erase u)
  have hsub : (R.varsOf J).erase u ⊆ R'.varsOf J := by
    intro v hv
    rw [mem_erase] at hv
    obtain ⟨j, hj, hvj⟩ := (R.mem_varsOf).1 hv.2
    refine (R'.mem_varsOf).2 ⟨j, hj, ?_⟩
    by_cases hji : j = i
    · subst hji; simp [R', setVars, hv.1, hvj]
    · simpa [R', setVars, hji] using hvj
  have hsub2 : R'.varsOf J ⊆ R.varsOf J := by
    intro v hv
    obtain ⟨j, hj, hvj⟩ := (R'.mem_varsOf).1 hv
    refine (R.mem_varsOf).2 ⟨j, hj, ?_⟩
    by_cases hji : j = i
    · subst hji; simp only [R', setVars, Function.update_self] at hvj; exact mem_of_mem_erase hvj
    · simpa [R', setVars, hji] using hvj
  have h1 := hs J hJF hJne
  have h2 := card_le_card hsub
  have h3 : ((R.varsOf J).erase u).card ≥ (R.varsOf J).card - 1 := by
    have := pred_card_le_card_erase (s := R.varsOf J) (a := u); omega
  have hu : u ∈ R.varsOf J ∧ u ∉ R'.varsOf J := by
    by_contra hcon
    rw [not_and_or, not_not] at hcon
    rcases hcon with hc | hc
    · have : (R.varsOf J).erase u = R.varsOf J := erase_eq_of_notMem hc
      rw [this] at hsub; have := card_le_card hsub; omega
    · have : insert u ((R.varsOf J).erase u) ⊆ R'.varsOf J := insert_subset hc hsub
      have h4 := card_le_card this
      by_cases hm : u ∈ R.varsOf J
      · rw [insert_erase hm] at h4; omega
      · rw [erase_eq_of_notMem hm, card_insert_of_notMem hm] at h4; omega
  refine ⟨J, hJF, ?_, ?_, ?_⟩
  · by_contra hiJ
    apply hu.2
    obtain ⟨j, hj, hvj⟩ := (R.mem_varsOf).1 hu.1
    have hji : j ≠ i := fun h => hiJ (h ▸ hj)
    exact (R'.mem_varsOf).2 ⟨j, hj, by simpa [R', setVars, hji] using hvj⟩
  · have := card_le_card hsub2
    have h5 : (R'.varsOf J).card < (R.varsOf J).card :=
      card_lt_card ⟨hsub2, fun h => hu.2 (h hu.1)⟩
    omega
  · intro j hj hji hu'
    exact hu.2 ((R'.mem_varsOf).2 ⟨j, hj, by simpa [R', setVars, hji] using hu'⟩)

/-- The exchange step behind Lemma 2.1: in a strict family, if row `i` has at least three
variables and `u ≠ w` are two of them, deleting `u` or deleting `w` from row `i` keeps the
family strict. -/
theorem strict_setVars_erase_or [DecidableEq ι] {F : Finset ι} (hs : R.Strict F) {i : ι}
    (hi3 : 3 ≤ (R.vars i).card) {u w : V} (hu : u ∈ R.vars i) (hw : w ∈ R.vars i)
    (huw : u ≠ w) :
    (R.setVars i ((R.vars i).erase u)).Strict F ∨
      (R.setVars i ((R.vars i).erase w)).Strict F := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨J1, hJ1F, hiJ1, hc1, hu1⟩ := R.tight_of_not_strict_setVars hs hcon.1
  obtain ⟨J2, hJ2F, hiJ2, hc2, hw2⟩ := R.tight_of_not_strict_setVars hs hcon.2
  -- submodularity
  have hU : R.varsOf (J1 ∪ J2) = R.varsOf J1 ∪ R.varsOf J2 := R.varsOf_union J1 J2
  have hI : R.varsOf (J1 ∩ J2) ⊆ R.varsOf J1 ∩ R.varsOf J2 :=
    subset_inter (R.varsOf_mono inter_subset_left) (R.varsOf_mono inter_subset_right)
  have hsub := card_union_add_card_inter (R.varsOf J1) (R.varsOf J2)
  have hJ := card_union_add_card_inter J1 J2
  have hUs := hs (J1 ∪ J2) (union_subset hJ1F hJ2F) ⟨i, mem_union_left _ hiJ1⟩
  rw [hU] at hUs
  have hIc := card_le_card hI
  -- lower bound on `V(J1 ∩ J2)`
  set K := J1 ∩ J2 with hK
  have hiK : i ∈ K := mem_inter.2 ⟨hiJ1, hiJ2⟩
  have hlow : K.card + 2 ≤ (R.varsOf K).card := by
    by_cases hK1 : (K.erase i).Nonempty
    · have hs' := hs (K.erase i) ((erase_subset _ _).trans (inter_subset_left.trans hJ1F)) hK1
      have hsubK : insert u (insert w (R.varsOf (K.erase i))) ⊆ R.varsOf K := by
        refine insert_subset ((R.mem_varsOf).2 ⟨i, hiK, hu⟩)
          (insert_subset ((R.mem_varsOf).2 ⟨i, hiK, hw⟩) (R.varsOf_mono (erase_subset _ _)))
      have hwn : w ∉ R.varsOf (K.erase i) := by
        intro h; obtain ⟨j, hj, hwj⟩ := (R.mem_varsOf).1 h
        rw [mem_erase] at hj; exact hw2 j (mem_inter.1 hj.2).2 hj.1 hwj
      have hun : u ∉ insert w (R.varsOf (K.erase i)) := by
        rw [mem_insert, not_or]; refine ⟨huw, ?_⟩
        intro h; obtain ⟨j, hj, huj⟩ := (R.mem_varsOf).1 h
        rw [mem_erase] at hj; exact hu1 j (mem_inter.1 hj.2).1 hj.1 huj
      have := card_le_card hsubK
      rw [card_insert_of_notMem hun, card_insert_of_notMem hwn] at this
      have hKc : (K.erase i).card + 1 = K.card := card_erase_add_one hiK
      omega
    · rw [not_nonempty_iff_eq_empty] at hK1
      have hKi : K = {i} := by
        ext j; constructor
        · intro hj; by_contra hji
          have : j ∈ K.erase i := mem_erase.2 ⟨by simpa using hji, hj⟩
          rw [hK1] at this; simp at this
        · intro hj; rw [mem_singleton] at hj; exact hj ▸ hiK
      rw [hKi]; simpa [varsOf] using hi3
  omega

/-- Refinement to pairs (the complete-graph case of Lemma 2.1).  Let `ok i S`
be a property of candidate variable sets of row `i` which, for `|S| ≥ 3`, survives deletion of
either of two distinct elements.  Then every strict family whose rows satisfy `ok` can be
refined to a strict family of pairs `P i ⊆ V(i)` still satisfying `ok`. -/
theorem exists_pair_refinement [DecidableEq ι] (F : Finset ι) (ok : ι → Finset V → Prop)
    (hok : ∀ i ∈ F, ∀ S : Finset V, ok i S → 3 ≤ S.card →
      ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ ok i (S.erase u) ∧ ok i (S.erase w)) :
    ∀ R : Rows ι V, R.Strict F → (∀ i ∈ F, ok i (R.vars i)) →
      ∃ P : ι → Finset V, (∀ i ∈ F, P i ⊆ R.vars i ∧ (P i).card = 2 ∧ ok i (P i)) ∧
        (⟨P, R.sign⟩ : Rows ι V).Strict F := by
  suffices H : ∀ n : ℕ, ∀ R : Rows ι V, ∑ i ∈ F, (R.vars i).card = n → R.Strict F →
      (∀ i ∈ F, ok i (R.vars i)) →
      ∃ P : ι → Finset V, (∀ i ∈ F, P i ⊆ R.vars i ∧ (P i).card = 2 ∧ ok i (P i)) ∧
        (⟨P, R.sign⟩ : Rows ι V).Strict F from fun R hs h0 => H _ R rfl hs h0
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hn hs h0
  by_cases hall : ∀ i ∈ F, (R.vars i).card ≤ 2
  · refine ⟨R.vars, fun i hi => ⟨subset_rfl, le_antisymm (hall i hi) (R.card_vars_ge_two hs hi),
      h0 i hi⟩, hs⟩
  push Not at hall
  obtain ⟨i, hi, hi3⟩ := hall
  obtain ⟨u, hu, w, hw, huw, hoku, hokw⟩ := hok i hi _ (h0 i hi) hi3
  have key : ∀ y ∈ R.vars i, ok i ((R.vars i).erase y) →
      (R.setVars i ((R.vars i).erase y)).Strict F →
      ∃ P : ι → Finset V, (∀ i ∈ F, P i ⊆ R.vars i ∧ (P i).card = 2 ∧ ok i (P i)) ∧
        (⟨P, R.sign⟩ : Rows ι V).Strict F := by
    intro y hy hoky hsy
    set R' := R.setVars i ((R.vars i).erase y)
    have hlt : ∑ j ∈ F, (R'.vars j).card < n := by
      rw [← hn]
      apply sum_lt_sum
      · intro j _
        by_cases hji : j = i
        · subst hji; simp [R', setVars, card_erase_le]
        · simp [R', setVars, hji]
      · refine ⟨i, hi, ?_⟩
        have : (R'.vars i).card = (R.vars i).card - 1 := by
          simp [R', setVars, card_erase_of_mem hy]
        omega
    have h0' : ∀ j ∈ F, ok j (R'.vars j) := by
      intro j hj; by_cases hji : j = i
      · subst hji; simpa [R', setVars] using hoky
      · simpa [R', setVars, hji] using h0 j hj
    obtain ⟨P, hP, hPs⟩ := ih _ hlt R' rfl hsy h0'
    refine ⟨P, fun j hj => ⟨(hP j hj).1.trans ?_, (hP j hj).2⟩, hPs⟩
    by_cases hji : j = i
    · subst hji; simp [R', setVars, erase_subset]
    · simp [R', setVars, hji]
  rcases R.strict_setVars_erase_or hs hi3 hu hw huw with h | h
  · exact key u hu hoku h
  · exact key w hw hokw h

end Rows

/-- Double counting: the sum of the row sizes equals the sum of the variable degrees. -/
lemma sum_card_eq_sum_degree (P : ι → Finset V) (F : Finset ι) :
    ∑ i ∈ F, (P i).card = ∑ v ∈ F.biUnion P, (F.filter fun i => v ∈ P i).card := by
  classical
  calc ∑ i ∈ F, (P i).card
      = ∑ i ∈ F, ∑ v ∈ F.biUnion P, (if v ∈ P i then 1 else 0) := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 (subset_biUnion_of_mem P hi)]
        simp
    _ = ∑ v ∈ F.biUnion P, ∑ i ∈ F, (if v ∈ P i then 1 else 0) := sum_comm
    _ = _ := by simp [sum_boole]

/-- A strict family of pairs is a forest, so any XOR equations on it are consistent
: for all right-hand sides `c`, some `x` has `∑_{v ∈ P i} x v = c i` on every row. -/
theorem strict_pairs_solvable [DecidableEq ι] (P : ι → Finset V) (sgn : ι → V → ZMod 2)
    (c : ι → ZMod 2) : ∀ F : Finset ι, (∀ i ∈ F, (P i).card = 2) →
      (⟨P, sgn⟩ : Rows ι V).Strict F → ∃ x : V → ZMod 2, ∀ i ∈ F, ∑ v ∈ P i, x v = c i := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
  intro hP hs
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  -- a leaf: a variable lying in exactly one row
  have hdeg : ∃ v ∈ F.biUnion P, (F.filter fun i => v ∈ P i).card ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h1 := sum_card_eq_sum_degree P F
    have h2 : ∑ i ∈ F, (P i).card = 2 * F.card := by
      rw [sum_congr rfl hP]; simp [mul_comm]
    have h3 : ∑ v ∈ F.biUnion P, 2 ≤ ∑ v ∈ F.biUnion P, (F.filter fun i => v ∈ P i).card :=
      sum_le_sum fun v hv => hcon v hv
    have h4 := hs F subset_rfl hne
    simp only [Rows.varsOf] at h4
    simp at h3
    omega
  obtain ⟨v, hv, hv1⟩ := hdeg
  obtain ⟨i, hiF, hvi⟩ := mem_biUnion.1 hv
  have hfilt : F.filter (fun j => v ∈ P j) = {i} := by
    apply eq_singleton_iff_unique_mem.2
    refine ⟨mem_filter.2 ⟨hiF, hvi⟩, fun j hj => ?_⟩
    by_contra hji
    have : ({i, j} : Finset ι) ⊆ F.filter (fun j => v ∈ P j) := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_filter.2 ⟨hiF, hvi⟩
      · exact hj
    have := card_le_card this
    rw [card_pair (Ne.symm hji)] at this; omega
  have hsub : F.erase i ⊂ F := erase_ssubset hiF
  obtain ⟨x, hx⟩ := ih _ hsub (fun j hj => hP j (mem_of_mem_erase hj))
    ((⟨P, sgn⟩ : Rows ι V).strict_mono (erase_subset _ _) hs)
  -- adjust the leaf variable
  obtain ⟨a, b, hab, hPi⟩ := card_eq_two.1 (hP i hiF)
  have hother : ∀ j ∈ F.erase i, v ∉ P j := by
    intro j hj hvj
    have : j ∈ F.filter (fun j => v ∈ P j) := mem_filter.2 ⟨mem_of_mem_erase hj, hvj⟩
    rw [hfilt, mem_singleton] at this; exact (ne_of_mem_erase hj) this
  let w : V := if v = a then b else a
  have hw : w ∈ P i ∧ w ≠ v := by
    rw [hPi] at hvi ⊢
    simp only [mem_insert, mem_singleton] at hvi
    rcases hvi with rfl | rfl
    · simp [w, Ne.symm hab]
    · have : w = a := by simp [w, Ne.symm hab]
      rw [this]; exact ⟨by simp, hab⟩
  have hPi' : P i = {v, w} := by
    rw [hPi] at hvi ⊢
    simp only [mem_insert, mem_singleton] at hvi
    rcases hvi with rfl | rfl
    · simp [w]
    · simp [w, Ne.symm hab, pair_comm]
  refine ⟨Function.update x v (c i - x w), fun j hj => ?_⟩
  by_cases hji : j = i
  · subst hji
    rw [hPi', sum_pair (Ne.symm hw.2)]
    simp [Function.update_self, Function.update_of_ne hw.2]
  · have hj' : j ∈ F.erase i := mem_erase.2 ⟨hji, hj⟩
    rw [← hx j hj']
    refine sum_congr rfl fun u hu => ?_
    have : u ≠ v := fun h => hother j hj' (h ▸ hu)
    simp [Function.update_of_ne this]

/-- A spanning tree of pairs fixes every bit once the root bit is fixed: if `|F|`
pairs inside a vertex set `Vb` with `|Vb| = |F| + 1` form a strict family (a forest, hence a
spanning tree), then two assignments with the same root value and the same parity on every
pair agree on all of `Vb`. -/
theorem tree_unique (P : ι → Finset V) (sgn : ι → V → ZMod 2) (F : Finset ι) (Vb : Finset V)
    {ρ : V} (hρ : ρ ∈ Vb) (hP : ∀ i ∈ F, (P i).card = 2 ∧ P i ⊆ Vb)
    (hs : (⟨P, sgn⟩ : Rows ι V).Strict F) (hcard : F.card + 1 = Vb.card)
    (x y : V → ZMod 2) (hxy0 : x ρ = y ρ) (hxy : ∀ i ∈ F, ∑ v ∈ P i, x v = ∑ v ∈ P i, y v) :
    ∀ v ∈ Vb, x v = y v := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨v0, hv0, hv0'⟩ := hcon
  set U := Vb.filter (fun v => x v ≠ y v) with hU
  have hUne : U.Nonempty := ⟨v0, mem_filter.2 ⟨hv0, hv0'⟩⟩
  have hρU : ρ ∈ Vb \ U := mem_sdiff.2 ⟨hρ, fun h => (mem_filter.1 h).2 hxy0⟩
  set JU := F.filter (fun i => P i ⊆ U)
  set JC := F.filter (fun i => P i ⊆ Vb \ U)
  have hcover : F ⊆ JU ∪ JC := by
    intro i hi
    obtain ⟨a, b, hab, hPi⟩ := card_eq_two.1 (hP i hi).1
    have hsub := (hP i hi).2
    rw [hPi] at hsub
    have ha : a ∈ Vb := hsub (by simp)
    have hb : b ∈ Vb := hsub (by simp)
    have h := hxy i hi
    rw [hPi, sum_pair hab, sum_pair hab] at h
    have key : (x a ≠ y a ↔ x b ≠ y b) := by
      revert h; generalize x a = p; generalize x b = q; generalize y a = r; generalize y b = t
      revert p q r t; decide
    by_cases hxa : x a ≠ y a
    · refine mem_union_left _ (mem_filter.2 ⟨hi, ?_⟩)
      rw [hPi]; intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_filter.2 ⟨ha, hxa⟩
      · exact mem_filter.2 ⟨hb, key.1 hxa⟩
    · refine mem_union_right _ (mem_filter.2 ⟨hi, ?_⟩)
      rw [hPi]; intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_sdiff.2 ⟨ha, fun h => hxa (mem_filter.1 h).2⟩
      · exact mem_sdiff.2 ⟨hb, fun h => hxa (key.2 (mem_filter.1 h).2)⟩
  have bound : ∀ (W : Finset V), W.Nonempty → ∀ J ⊆ F, (∀ i ∈ J, P i ⊆ W) →
      J.card + 1 ≤ W.card := by
    intro W hW J hJ hJW
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · simpa using hW.card_pos
    · have := hs J hJ hJne
      have h2 : (⟨P, sgn⟩ : Rows ι V).varsOf J ⊆ W := by
        intro v hv; obtain ⟨i, hi, hvi⟩ := (Rows.mem_varsOf _).1 hv; exact hJW i hi hvi
      exact this.trans (card_le_card h2)
  have h1 := bound U hUne JU (filter_subset _ _) (fun i hi => (mem_filter.1 hi).2)
  have h2 := bound (Vb \ U) ⟨ρ, hρU⟩ JC (filter_subset _ _) (fun i hi => (mem_filter.1 hi).2)
  have h3 := card_le_card hcover
  have h4 := card_union_le JU JC
  have h5 : (Vb \ U).card + U.card = Vb.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

namespace Rows

variable (R : Rows ι V)

/-- Every strict family has a full model. -/
theorem strict_satisfiable [DecidableEq ι] {F : Finset ι} (hs : R.Strict F) :
    R.Satisfiable F := by
  obtain ⟨P, hP, hPs⟩ := exists_pair_refinement F (fun _ S => 2 ≤ S.card)
    (fun i _ S _ h3 => by
      obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.1 (by omega : 1 < S.card)
      refine ⟨u, hu, w, hw, huw, ?_, ?_⟩ <;>
        · rw [card_erase_of_mem ‹_›]; omega) R hs
    (fun i hi => R.card_vars_ge_two hs hi)
  obtain ⟨x, hx⟩ := strict_pairs_solvable P R.sign (fun i => 1 + ∑ v ∈ P i, R.sign i v) F
    (fun i hi => (hP i hi).2.1) hPs
  refine ⟨x, fun i hi => ?_⟩
  obtain ⟨a, b, hab, hPi⟩ := card_eq_two.1 (hP i hi).2.1
  have hsub := (hP i hi).1
  rw [hPi] at hsub
  refine ⟨a, hsub (by simp), b, hsub (by simp), fun h => ?_⟩
  have := hx i hi
  rw [hPi, sum_pair hab, sum_pair hab] at this
  simp only [lit] at h
  have key : ∀ p q r s : ZMod 2, p + q = 1 + (r + s) → p + r ≠ q + s := by decide
  exact key _ _ _ _ this h

/-- In a model, a strict family can be refined to a strict family of pairs that disagree in
that model (proof of Lemma 3.1). -/
theorem exists_disagreeing_pairs [DecidableEq ι] {F : Finset ι} (hs : R.Strict F)
    {x : V → ZMod 2} (hx : R.IsModel F x) :
    ∃ P : ι → Finset V, (∀ i ∈ F, P i ⊆ R.vars i ∧ (P i).card = 2 ∧
        ∃ u ∈ P i, ∃ v ∈ P i, R.lit i u x ≠ R.lit i v x) ∧
      (⟨P, R.sign⟩ : Rows ι V).Strict F := by
  refine exists_pair_refinement F (fun i S => ∃ u ∈ S, ∃ v ∈ S, R.lit i u x ≠ R.lit i v x)
    ?_ R hs hx
  intro i _ S ⟨a, ha, b, hb, hab⟩ h3
  -- two elements of `S` with the same literal value
  obtain ⟨u, hu, w, hw, huw, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S) (t := (univ : Finset (ZMod 2))) (by simp; omega) (f := fun v => R.lit i v x)
    (fun _ _ => mem_univ _)
  have H : ∀ y z, y ∈ S → z ∈ S → y ≠ z → R.lit i y x = R.lit i z x →
      ∃ p ∈ S.erase y, ∃ q ∈ S.erase y, R.lit i p x ≠ R.lit i q x := by
    intro y z hy hz hyz hl
    by_cases hya : R.lit i a x = R.lit i y x
    · refine ⟨z, mem_erase.2 ⟨hyz.symm, hz⟩, b, mem_erase.2 ⟨?_, hb⟩, ?_⟩
      · rintro rfl; exact hab hya
      · rw [← hl, ← hya]; exact hab
    · refine ⟨z, mem_erase.2 ⟨hyz.symm, hz⟩, a, mem_erase.2 ⟨?_, ha⟩, ?_⟩
      · rintro rfl; exact hya rfl
      · rw [← hl]; exact fun h => hya h.symm
  exact ⟨u, hu, w, hw, huw, H u w hu hw huw heq, H w u hw hu huw.symm heq.symm⟩

end Rows

end Autarkies
