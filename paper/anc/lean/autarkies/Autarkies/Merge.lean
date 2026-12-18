import Autarkies.Decomp

/-!
# The merge rule and Lemma 2.2

Start with one block per variable.  While the projected crossing family fails strictness, take
an inclusion-minimal (here: minimum-cardinality) violating family `J`; it touches exactly `|J|`
blocks, and all but one of its rows extend the trees of the touched blocks to a tree on their
union.  Merge.  On termination every block with `r + 1` variables has `r` primary rows supporting
a spanning tree of pairs, and at most `k + 1` further internal rows (Lemma 2.2).

We keep the invariant in terms of rows: the primary rows of a part `P` are internal, strict and
`|P| - 1` in number.  The designated pairs are then supplied by Lemma 2.1 (complete-graph case,
`Rows.exists_pair_refinement`) when the blocks are built.
-/

namespace Autarkies

open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- An intermediate stage of the merge procedure. -/
structure PreDecomp (R : Rows ι V) (F : Finset ι) where
  parts : Finset (Finset V)
  prim : Finset V → Finset ι
  disj : (parts : Set (Finset V)).PairwiseDisjoint id
  nonempty : ∀ P ∈ parts, P.Nonempty
  cover : R.varsOf F = parts.biUnion id
  prim_sub : ∀ P ∈ parts, prim P ⊆ F
  prim_internal : ∀ P ∈ parts, ∀ i ∈ prim P, R.vars i ⊆ P
  prim_card : ∀ P ∈ parts, (prim P).card + 1 = P.card
  prim_strict : ∀ P ∈ parts, R.Strict (prim P)

namespace PreDecomp

variable {R : Rows ι V} {F : Finset ι}

/-- One block per variable. -/
def init (R : Rows ι V) (F : Finset ι) : PreDecomp R F where
  parts := (R.varsOf F).image singleton
  prim := fun _ => ∅
  disj := by
    intro P hP Q hQ hPQ
    simp only [coe_image, Set.mem_image, mem_coe] at hP hQ
    obtain ⟨v, -, rfl⟩ := hP
    obtain ⟨w, -, rfl⟩ := hQ
    show Disjoint ({v} : Finset V) {w}
    rw [disjoint_singleton]
    intro h; exact hPQ (h ▸ rfl)
  nonempty := by
    intro P hP; obtain ⟨v, -, rfl⟩ := mem_image.1 hP; exact singleton_nonempty v
  cover := by
    ext v
    simp only [mem_biUnion, mem_image, id]
    constructor
    · intro hv; exact ⟨{v}, ⟨v, hv, rfl⟩, mem_singleton_self v⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, hv⟩; rw [mem_singleton] at hv; exact hv ▸ hw
  prim_sub := fun _ _ => empty_subset _
  prim_internal := fun _ _ i hi => absurd hi (notMem_empty i)
  prim_card := by
    intro P hP; obtain ⟨v, -, rfl⟩ := mem_image.1 hP; simp
  prim_strict := fun _ _ J hJ hne => by
    obtain ⟨i, hi⟩ := hne; exact absurd (hJ hi) (notMem_empty i)

variable (p : PreDecomp R F)

lemma part_unique {P Q : Finset V} (hP : P ∈ p.parts) (hQ : Q ∈ p.parts) {v : V} (hvP : v ∈ P)
    (hvQ : v ∈ Q) : P = Q := by
  by_contra h
  exact disjoint_left.1 (p.disj hP hQ h) hvP hvQ

lemma mem_part {v : V} (hv : v ∈ R.varsOf F) : ∃ P ∈ p.parts, v ∈ P := by
  rw [p.cover] at hv; simpa using hv

/-- A row meeting exactly the parts in `B` lies inside their union. -/
lemma vars_sub_union {i : ι} (hi : i ∈ F) {B : Finset (Finset V)}
    (hB : (projRows R p.parts).vars i ⊆ B) : R.vars i ⊆ B.biUnion id := by
  intro v hv
  obtain ⟨P, hP, hvP⟩ := p.mem_part (R.vars_subset_varsOf hi hv)
  have : P ∈ (projRows R p.parts).vars i := by
    simp only [projRows, mem_filter]; exact ⟨hP, v, mem_inter.2 ⟨hv, hvP⟩⟩
  exact mem_biUnion.2 ⟨P, hB this, hvP⟩

/-- A nonempty crossing row meets at least two parts. -/
lemma two_le_card_proj (hne : ∀ i ∈ F, (R.vars i).Nonempty) {i : ι}
    (hi : i ∈ crossRows R F p.parts) : 2 ≤ ((projRows R p.parts).vars i).card := by
  obtain ⟨hiF, hcross⟩ := mem_filter.1 hi
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv⟩ := hne i hiF
  obtain ⟨P, hP, hvP⟩ := p.mem_part (R.vars_subset_varsOf hiF hv)
  have hPin : P ∈ (projRows R p.parts).vars i := by
    simp only [projRows, mem_filter]; exact ⟨hP, v, mem_inter.2 ⟨hv, hvP⟩⟩
  have hsing : (projRows R p.parts).vars i = {P} := by
    apply eq_singleton_iff_unique_mem.2 ⟨hPin, fun Q hQ => ?_⟩
    by_contra hQP
    have : ({P, Q} : Finset (Finset V)) ⊆ (projRows R p.parts).vars i := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := card_le_card this
    rw [card_pair (Ne.symm hQP)] at this; omega
  apply hcross P hP
  have := p.vars_sub_union hiF (B := {P}) (by rw [hsing])
  simpa using this

lemma prim_disjoint (hne : ∀ i ∈ F, (R.vars i).Nonempty) {P Q : Finset V} (hP : P ∈ p.parts)
    (hQ : Q ∈ p.parts) (hPQ : P ≠ Q) : Disjoint (p.prim P) (p.prim Q) := by
  rw [disjoint_left]
  intro i hiP hiQ
  obtain ⟨v, hv⟩ := hne i (p.prim_sub P hP hiP)
  exact disjoint_left.1 (p.disj hP hQ hPQ) (p.prim_internal P hP i hiP hv)
    (p.prim_internal Q hQ i hiQ hv)

lemma prim_disjoint_cross {P : Finset V} (hP : P ∈ p.parts) :
    Disjoint (p.prim P) (crossRows R F p.parts) := by
  rw [disjoint_left]
  intro i hiP hiC
  exact (mem_filter.1 hiC).2 P hP (p.prim_internal P hP i hiP)

/-- **Trees of trees** (proof of Lemma 2.2): the primary rows of the merged parts
together with a strict family of crossing rows supported on them form a strict family. -/
lemma strict_merge (hne : ∀ i ∈ F, (R.vars i).Nonempty) {B : Finset (Finset V)}
    (hB : B ⊆ p.parts) {J0 : Finset ι} (hJ0C : J0 ⊆ crossRows R F p.parts)
    (hJ0 : (projRows R p.parts).Strict J0) (hJ0B : ∀ i ∈ J0, (projRows R p.parts).vars i ⊆ B) :
    R.Strict (B.biUnion p.prim ∪ J0) := by
  classical
  intro J' hJ' hJ'ne
  set Rp := projRows R p.parts
  let JP : Finset V → Finset ι := fun P => J'.filter (· ∈ p.prim P)
  let Jn := J'.filter (· ∈ J0)
  -- `J'` splits into its old parts and its new rows
  have hsplit : J'.card = ∑ P ∈ B, (JP P).card + Jn.card := by
    have h1 : J' = (B.biUnion JP) ∪ Jn := by
      ext i; constructor
      · intro hi
        rcases mem_union.1 (hJ' hi) with h | h
        · obtain ⟨P, hP, hiP⟩ := mem_biUnion.1 h
          exact mem_union_left _ (mem_biUnion.2 ⟨P, hP, mem_filter.2 ⟨hi, hiP⟩⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hi, h⟩)
      · intro hi
        rcases mem_union.1 hi with h | h
        · obtain ⟨P, _, hiP⟩ := mem_biUnion.1 h; exact (mem_filter.1 hiP).1
        · exact (mem_filter.1 h).1
    have hd1 : (B : Set (Finset V)).PairwiseDisjoint JP := by
      intro P hP Q hQ hPQ
      simp only [Function.onFun, JP]
      rw [disjoint_left]; intro i h1 h2
      exact disjoint_left.1 (p.prim_disjoint hne (hB hP) (hB hQ) hPQ) (mem_filter.1 h1).2
        (mem_filter.1 h2).2
    have hd2 : Disjoint (B.biUnion JP) Jn := by
      rw [disjoint_left]
      intro i hi hin
      obtain ⟨P, hP, hiP⟩ := mem_biUnion.1 hi
      exact disjoint_left.1 (p.prim_disjoint_cross (hB hP)) (mem_filter.1 hiP).2
        (hJ0C (mem_filter.1 hin).2)
    conv_lhs => rw [h1]
    rw [card_union_of_disjoint hd2, card_biUnion hd1]
  -- pieces of `V(J')` in the parts of `B`
  let W : Finset V → Finset V := fun P => R.varsOf J' ∩ P
  have hW : ∑ P ∈ B, (W P).card ≤ (R.varsOf J').card := by
    have hd : (B : Set (Finset V)).PairwiseDisjoint W := by
      intro P hP Q hQ hPQ
      exact disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right
        inter_subset_right (p.disj (hB hP) (hB hQ) hPQ))
    rw [← card_biUnion hd]
    exact card_le_card (biUnion_subset.2 fun P _ => inter_subset_left)
  have hWP : ∀ P ∈ B, (JP P).card + (if (W P).Nonempty then 1 else 0) ≤ (W P).card := by
    intro P hP
    by_cases hJP : (JP P).Nonempty
    · have hs := p.prim_strict P (hB hP) (JP P) (fun i hi => (mem_filter.1 hi).2) hJP
      have hsub : R.varsOf (JP P) ⊆ W P := by
        intro v hv
        obtain ⟨i, hi, hvi⟩ := (R.mem_varsOf).1 hv
        exact mem_inter.2 ⟨(R.mem_varsOf).2 ⟨i, (mem_filter.1 hi).1, hvi⟩,
          p.prim_internal P (hB hP) i (mem_filter.1 hi).2 hvi⟩
      have := card_le_card hsub
      split_ifs <;> omega
    · rw [not_nonempty_iff_eq_empty.1 hJP, card_empty, zero_add]
      split_ifs with h
      · exact h.card_pos
      · exact Nat.zero_le _
  -- the parts met by `J'`
  have hcount : Jn.card + 1 ≤ ∑ P ∈ B, (if (W P).Nonempty then 1 else 0) := by
    rw [sum_boole]
    by_cases hJn : Jn.Nonempty
    · have hs := hJ0 Jn (fun i hi => (mem_filter.1 hi).2) hJn
      refine hs.trans (card_le_card fun P hP => ?_)
      obtain ⟨i, hi, hPi⟩ := (Rp.mem_varsOf).1 hP
      have hPB : P ∈ B := hJ0B i (mem_filter.1 hi).2 hPi
      simp only [Rp, projRows, mem_filter] at hPi
      obtain ⟨v, hv⟩ := hPi.2
      exact mem_filter.2 ⟨hPB, v, mem_inter.2 ⟨(R.mem_varsOf).2 ⟨i, (mem_filter.1 hi).1,
        (mem_inter.1 hv).1⟩, (mem_inter.1 hv).2⟩⟩
    · rw [not_nonempty_iff_eq_empty.1 hJn, card_empty, zero_add]
      obtain ⟨i, hi⟩ := hJ'ne
      have hiB : i ∈ B.biUnion p.prim := by
        rcases mem_union.1 (hJ' hi) with h | h
        · exact h
        · exact absurd ⟨i, mem_filter.2 ⟨hi, h⟩⟩ hJn
      obtain ⟨P, hP, hiP⟩ := mem_biUnion.1 hiB
      obtain ⟨v, hv⟩ := hne i (p.prim_sub P (hB hP) hiP)
      refine card_pos.2 ⟨P, mem_filter.2 ⟨hP, v, mem_inter.2 ⟨(R.mem_varsOf).2 ⟨i, hi, hv⟩,
        p.prim_internal P (hB hP) i hiP hv⟩⟩⟩
  have := sum_le_sum hWP
  rw [sum_add_distrib] at this
  omega

/-- **The merge step**: if the projected crossing family is not strict, merging the
blocks touched by a minimum violating family `J` (which touches exactly `|J|` blocks; all rows of
`J` but one join the primary rows) gives a stage with fewer parts. -/
theorem merge_step (hne : ∀ i ∈ F, (R.vars i).Nonempty)
    (hns : ¬ (projRows R p.parts).Strict (crossRows R F p.parts)) :
    ∃ p' : PreDecomp R F, p'.parts.card < p.parts.card := by
  classical
  have hex : ((crossRows R F p.parts).powerset.filter fun J =>
      J.Nonempty ∧ ((projRows R p.parts).varsOf J).card < J.card + 1).Nonempty := by
    unfold Rows.Strict at hns; push Not at hns
    obtain ⟨J, hJ, hne, hlt⟩ := hns
    exact ⟨J, mem_filter.2 ⟨mem_powerset.2 hJ, hne, hlt⟩⟩
  obtain ⟨J, hJmem, hJmin⟩ := exists_min_image _ card hex
  obtain ⟨hJC, hJne, hJlt⟩ := mem_filter.1 hJmem
  rw [mem_powerset] at hJC
  have hsub : ∀ J' ⊆ J, J' ≠ J → J'.Nonempty →
      J'.card + 1 ≤ ((projRows R p.parts).varsOf J').card := by
    intro J' hJ' hne' hnon
    by_contra h; push Not at h
    have h1 := hJmin J' (mem_filter.2 ⟨mem_powerset.2 (hJ'.trans hJC), hnon, h⟩)
    have h2 := card_lt_card (ssubset_of_subset_of_ne hJ' hne')
    omega
  obtain ⟨h, hh⟩ := hJne
  have hJ2 : 2 ≤ J.card := by
    by_contra hlt; push Not at hlt
    have hJh : J = {h} := eq_singleton_iff_unique_mem.2 ⟨hh, fun i hi =>
      card_le_one.1 (by omega) i hi h hh⟩
    have := p.two_le_card_proj hne (hJC (hJh ▸ mem_singleton_self h))
    rw [hJh] at hJlt
    have e : (projRows R p.parts).varsOf {h} = (projRows R p.parts).vars h := by
      simp [Rows.varsOf]
    rw [e, card_singleton] at hJlt
    omega
  obtain ⟨J0, hJ0⟩ : ∃ J0, J0 = J.erase h := ⟨_, rfl⟩
  have hJ0J : J0 ⊆ J := hJ0 ▸ erase_subset h J
  have hhJ0 : h ∉ J0 := hJ0 ▸ notMem_erase h J
  have hJ0card : J0.card + 1 = J.card := hJ0 ▸ card_erase_add_one hh
  have hJ0ne : J0.Nonempty := card_pos.1 (by omega)
  have hJ0s : (projRows R p.parts).Strict J0 := fun J' hJ' hne' => hsub J' (hJ'.trans hJ0J)
    (fun heq => by rw [heq] at hJ'; exact hhJ0 (hJ' hh)) hne'
  have hJ0C : J0 ⊆ crossRows R F p.parts := hJ0J.trans hJC
  obtain ⟨B, hBdef⟩ : ∃ B, B = (projRows R p.parts).varsOf J := ⟨_, rfl⟩
  have hBparts : B ⊆ p.parts := by
    intro P hP
    rw [hBdef] at hP
    obtain ⟨i, _, hPi⟩ := ((projRows R p.parts).mem_varsOf).1 hP
    exact (mem_filter.1 hPi).1
  have hJ0B : ∀ i ∈ J0, (projRows R p.parts).vars i ⊆ B := fun i hi =>
    hBdef ▸ (projRows R p.parts).vars_subset_varsOf (hJ0J hi)
  have hb : B.card = J.card := by
    have h1 := hJ0s J0 subset_rfl hJ0ne
    have h2 := card_le_card ((projRows R p.parts).varsOf_mono hJ0J)
    rw [← hBdef] at h2 hJlt
    omega
  have hBne : B.Nonempty := card_pos.1 (by omega)
  obtain ⟨N, hN⟩ : ∃ N, N = B.biUnion id := ⟨_, rfl⟩
  have hmemN : ∀ v, v ∈ N ↔ ∃ P ∈ B, v ∈ P := fun v => by rw [hN]; simp
  have hNnot : N ∉ p.parts \ B := by
    intro hNm
    obtain ⟨P, hP⟩ := hBne
    obtain ⟨v, hv⟩ := p.nonempty P (hBparts hP)
    have hvN : v ∈ N := (hmemN v).2 ⟨P, hP, hv⟩
    have := p.part_unique (hBparts hP) (mem_sdiff.1 hNm).1 hv hvN
    exact (mem_sdiff.1 hNm).2 (this ▸ hP)
  have hdisjN : ∀ Q ∈ p.parts \ B, Disjoint N Q := by
    intro Q hQ
    rw [hN, disjoint_biUnion_left]
    intro P hP
    exact p.disj (hBparts hP) (mem_sdiff.1 hQ).1 (fun h => (mem_sdiff.1 hQ).2 (h ▸ hP))
  have hprimdisj : (B : Set (Finset V)).PairwiseDisjoint p.prim := fun P hP Q hQ hPQ =>
    p.prim_disjoint hne (hBparts hP) (hBparts hQ) hPQ
  refine ⟨{
    parts := insert N (p.parts \ B)
    prim := fun Q => if Q = N then B.biUnion p.prim ∪ J0 else p.prim Q
    disj := ?_
    nonempty := ?_
    cover := ?_
    prim_sub := ?_
    prim_internal := ?_
    prim_card := ?_
    prim_strict := ?_ }, ?_⟩
  · rw [coe_insert]
    refine Set.PairwiseDisjoint.insert (p.disj.subset (by simp [Set.sdiff_subset])) ?_
    intro Q hQ _
    exact hdisjN Q hQ
  · intro Q hQ
    rcases mem_insert.1 hQ with rfl | hQ
    · obtain ⟨P, hP⟩ := hBne
      obtain ⟨v, hv⟩ := p.nonempty P (hBparts hP)
      exact ⟨v, (hmemN v).2 ⟨P, hP, hv⟩⟩
    · exact p.nonempty Q (mem_sdiff.1 hQ).1
  · rw [p.cover, biUnion_insert, hN]
    ext v
    simp only [mem_union, mem_biUnion, mem_sdiff, id]
    constructor
    · rintro ⟨P, hP, hv⟩
      by_cases hPB : P ∈ B
      · exact Or.inl ⟨P, hPB, hv⟩
      · exact Or.inr ⟨P, ⟨hP, hPB⟩, hv⟩
    · rintro (⟨P, hP, hv⟩ | ⟨P, ⟨hP, _⟩, hv⟩)
      · exact ⟨P, hBparts hP, hv⟩
      · exact ⟨P, hP, hv⟩
  · intro Q hQ
    split_ifs with hQN
    · refine union_subset (biUnion_subset.2 fun P hP => p.prim_sub P (hBparts hP)) ?_
      exact hJ0C.trans (filter_subset _ _)
    · exact p.prim_sub Q (mem_sdiff.1 ((mem_insert.1 hQ).resolve_left hQN)).1
  · intro Q hQ i hi
    split_ifs at hi with hQN
    · subst hQN
      rcases mem_union.1 hi with hi | hi
      · obtain ⟨P, hP, hiP⟩ := mem_biUnion.1 hi
        exact (p.prim_internal P (hBparts hP) i hiP).trans (fun v hv => (hmemN v).2 ⟨P, hP, hv⟩)
      · rw [hN]; exact p.vars_sub_union ((hJ0C hi |> mem_filter.1).1) (hJ0B i hi)
    · exact p.prim_internal Q (mem_sdiff.1 ((mem_insert.1 hQ).resolve_left hQN)).1 i hi
  · intro Q hQ
    split_ifs with hQN
    · subst hQN
      have hd : Disjoint (B.biUnion p.prim) J0 := by
        rw [disjoint_biUnion_left]
        intro P hP
        exact disjoint_of_subset_right hJ0C (p.prim_disjoint_cross (hBparts hP))
      rw [card_union_of_disjoint hd, card_biUnion hprimdisj, hN,
        card_biUnion (fun P hP Q hQ hPQ => p.disj (hBparts hP) (hBparts hQ) hPQ)]
      have hsum : ∑ P ∈ B, (p.prim P).card + B.card = ∑ P ∈ B, (id P).card := by
        rw [card_eq_sum_ones B, ← sum_add_distrib]
        exact sum_congr rfl fun P hP => p.prim_card P (hBparts hP)
      omega
    · exact p.prim_card Q (mem_sdiff.1 ((mem_insert.1 hQ).resolve_left hQN)).1
  · intro Q hQ
    split_ifs with hQN
    · exact p.strict_merge hne hBparts hJ0C hJ0s hJ0B
    · exact p.prim_strict Q (mem_sdiff.1 ((mem_insert.1 hQ).resolve_left hQN)).1
  · rw [card_insert_of_notMem hNnot, card_sdiff_of_subset hBparts]
    have := card_le_card hBparts
    omega

/-- The merge procedure terminates: some stage has a strict projected crossing family. -/
theorem exists_strict (hne : ∀ i ∈ F, (R.vars i).Nonempty) (p : PreDecomp R F) :
    ∃ p' : PreDecomp R F, (projRows R p'.parts).Strict (crossRows R F p'.parts) := by
  suffices H : ∀ n, ∀ p : PreDecomp R F, p.parts.card = n →
      ∃ p' : PreDecomp R F, (projRows R p'.parts).Strict (crossRows R F p'.parts) from
    H _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    by_cases hs : (projRows R p.parts).Strict (crossRows R F p.parts)
    · exact ⟨p, hs⟩
    · obtain ⟨p', hlt⟩ := p.merge_step hne hs
      exact ih _ (hp ▸ hlt) p' rfl

/-- The block attached to a part of a final stage: the designated pairs come from Lemma 2.1
(complete-graph case). -/
noncomputable def toBlock (P : Finset V) (hP : P ∈ p.parts) : Block R :=
  let hT := Rows.exists_pair_refinement (p.prim P) (fun _ S => 2 ≤ S.card)
    (fun i _ S _ h3 => by
      obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.1 (by omega : 1 < S.card)
      refine ⟨u, hu, w, hw, huw, ?_, ?_⟩ <;>
        · rw [card_erase_of_mem ‹_›]; omega) R (p.prim_strict P hP)
    (fun i hi => R.card_vars_ge_two (p.prim_strict P hP) hi)
  { vars := P
    root := (p.nonempty P hP).choose
    root_mem := (p.nonempty P hP).choose_spec
    prim := p.prim P
    surp := (F.filter fun i => R.vars i ⊆ P) \ p.prim P
    disj := disjoint_sdiff
    internal := by
      intro i hi
      rcases mem_union.1 hi with h | h
      · exact p.prim_internal P hP i h
      · exact (mem_filter.1 (mem_sdiff.1 h).1).2
    tree := hT.choose
    tree_sub := fun i hi => (hT.choose_spec.1 i hi).1
    tree_card := fun i hi => (hT.choose_spec.1 i hi).2.1
    card_prim := p.prim_card P hP
    forest := hT.choose_spec.2 }

lemma toBlock_rows (P : Finset V) (hP : P ∈ p.parts) :
    (p.toBlock P hP).rows = F.filter fun i => R.vars i ⊆ P := by
  simp only [Block.rows, toBlock]
  rw [union_sdiff_of_subset]
  intro i hi
  exact mem_filter.2 ⟨p.prim_sub P hP hi, p.prim_internal P hP i hi⟩

/-- A final stage gives a block decomposition. -/
noncomputable def toBlockDecomp (hs : (projRows R p.parts).Strict (crossRows R F p.parts)) :
    BlockDecomp R F where
  parts := p.parts
  blk := p.toBlock
  vars_eq := fun _ _ => rfl
  disj := p.disj
  cover := p.cover.le
  rows_eq := p.toBlock_rows
  crossStrict := hs

lemma toBlock_surp_card (k : ℤ) (hk : R.maxDef F ≤ k) (P : Finset V) (hP : P ∈ p.parts) :
    ((p.toBlock P hP).surp.card : ℤ) ≤ k + 1 := by
  simp only [toBlock]
  obtain ⟨I, hI⟩ : ∃ I, I = F.filter fun i => R.vars i ⊆ P := ⟨_, rfl⟩
  rw [← hI]
  have hprimI : p.prim P ⊆ I := fun i hi =>
    hI ▸ mem_filter.2 ⟨p.prim_sub P hP hi, p.prim_internal P hP i hi⟩
  have h1 := R.defi_le_maxDef (hI ▸ filter_subset (fun i => R.vars i ⊆ P) F : I ⊆ F)
  have h2 : (R.varsOf I).card ≤ P.card := card_le_card fun v hv => by
    obtain ⟨i, hi, hvi⟩ := (R.mem_varsOf).1 hv
    rw [hI] at hi
    exact (mem_filter.1 hi).2 hvi
  have h3 := card_sdiff_add_card_eq_card hprimI
  have h4 := p.prim_card P hP
  simp only [Rows.defi] at h1
  omega

end PreDecomp

/-- **Lemma 2.2**, with the merge rule.  If no row is empty and
`δ*(F) ≤ k`, there is a block decomposition: blocks partitioning the occurring variables, each
with `r + 1` variables and `r` primary rows whose designated pairs form a spanning tree, at most
`k + 1` other internal rows, and a strict projected crossing family. -/
theorem lemma_2_2 {R : Rows ι V} {F : Finset ι} (hne : ∀ i ∈ F, (R.vars i).Nonempty) (k : ℤ)
    (hk : R.maxDef F ≤ k) :
    ∃ d : BlockDecomp R F, ∀ P (hP : P ∈ d.parts), ((d.blk P hP).surp.card : ℤ) ≤ k + 1 := by
  obtain ⟨p, hs⟩ := (PreDecomp.init R F).exists_strict hne
  exact ⟨p.toBlockDecomp hs, fun P hP => p.toBlock_surp_card k hk P hP⟩

end Autarkies
