import Autarkies.Lemma44
import Autarkies.Recognition
import Autarkies.Strict

/-!
# Theorem 4.5: recognition oracles decide satisfiability

Section 4.4, proof of Theorem 4.5. Either recognition oracle (minimal
unsatisfiability, or balanced leanness, at a whole-family deficiency `≤ k`) decides full
satisfiability at maximum deficiency `≤ k`.

The recursion: put `d = δ*(F)`.  If `F` is strict, answer yes (Lemma 2.1).  Otherwise take an
inclusion-minimal nonempty `A ⊆ F` attaining `d`.  If `d > 0`, decide the single-row deletions
of `A` recursively (they have maximum deficiency `< d`); if `d = 0` they are strict.  If all are
satisfiable, the oracle decides `A`.  Finally decide `H = F \ A` (Lemma 4.4, `δ*(H) = 0`).

The procedure `Rows.satVia` below is a (classical, noncomputable) recursive Boolean procedure
with an oracle `O`; the correctness theorem only assumes `O` correct on the subfamilies
`A ⊆ F` with `δ(A) = δ*(A)`; such `A` satisfy `0 ≤ δ(A) ≤ δ*(F)`, so the oracle is only needed
at parameters at most the input bound.  Polynomial running time is not formalized.
-/

namespace Autarkies

open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

namespace Rows

/-- An inclusion-minimal nonempty subfamily attaining `δ*(F)`. -/
structure IsMinMaximizer (R : Rows ι V) (F A : Finset ι) : Prop where
  sub : A ⊆ F
  nonempty : A.Nonempty
  attains : R.defi A = R.maxDef F
  minimal : ∀ B ⊂ A, B.Nonempty → R.defi B < R.maxDef F

variable (R : Rows ι V)

omit [DecidableEq ι] in
lemma defi_empty : R.defi (∅ : Finset ι) = 0 := by simp [defi, varsOf]

omit [DecidableEq ι] in
lemma maxDef_eq_zero_of_strict {F : Finset ι} (h : R.Strict F) : R.maxDef F = 0 := by
  refine le_antisymm (R.maxDef_le_iff.2 fun J hJ => ?_) (R.maxDef_nonneg F)
  rcases J.eq_empty_or_nonempty with rfl | hne
  · rw [R.defi_empty]
  · have := h J hJ hne; simp only [defi]; omega

/-- A non-strict family has an inclusion-minimal nonempty maximizer.  The paper
finds one by greedy deletion; here one of minimum cardinality is taken. -/
lemma exists_minMaximizer {F : Finset ι} (h : ¬ R.Strict F) : ∃ A, R.IsMinMaximizer F A := by
  have hex : ∃ J ⊆ F, J.Nonempty ∧ R.defi J = R.maxDef F := by
    rcases (R.maxDef_nonneg F).lt_or_eq with hpos | hzero
    · obtain ⟨J, hJ, hJd⟩ := R.exists_maxDef F
      refine ⟨J, hJ, nonempty_iff_ne_empty.2 fun he => ?_, hJd⟩
      rw [he, R.defi_empty] at hJd; omega
    · simp only [Strict, not_forall] at h
      obtain ⟨J, hJ, hne, hlt⟩ := h
      refine ⟨J, hJ, hne, le_antisymm (R.defi_le_maxDef hJ) ?_⟩
      rw [← hzero]; simp only [defi]; omega
  let S := F.powerset.filter fun J => J.Nonempty ∧ R.defi J = R.maxDef F
  obtain ⟨J, hJ, hJne, hJd⟩ := hex
  obtain ⟨A, hAS, hAmin⟩ := exists_min_image S card
    ⟨J, mem_filter.2 ⟨mem_powerset.2 hJ, hJne, hJd⟩⟩
  obtain ⟨hAF, hAne, hAd⟩ := mem_filter.1 hAS
  refine ⟨A, mem_powerset.1 hAF, hAne, hAd, fun B hB hBne => ?_⟩
  rcases (R.defi_le_maxDef (hB.1.trans (mem_powerset.1 hAF))).lt_or_eq with hlt | heq
  · exact hlt
  · have := hAmin B (mem_filter.2 ⟨mem_powerset.2 (hB.1.trans (mem_powerset.1 hAF)), hBne, heq⟩)
    exact absurd (card_lt_card hB) (not_lt.2 this)

variable {R}

lemma IsMinMaximizer.defi_eq_maxDef {F A : Finset ι} (hA : R.IsMinMaximizer F A) :
    R.defi A = R.maxDef A :=
  le_antisymm (R.defi_le_maxDef subset_rfl) (hA.attains ▸ R.maxDef_mono hA.sub)

/-- At a positive level each single-row deletion of `A` has smaller maximum deficiency
: `δ*(A - i) ≤ d - 1`. -/
lemma IsMinMaximizer.maxDef_erase_lt {F A : Finset ι} (hA : R.IsMinMaximizer F A)
    (hd : 0 < R.maxDef F) {i : ι} (hi : i ∈ A) : R.maxDef (A.erase i) < R.maxDef F := by
  obtain ⟨J, hJ, hJd⟩ := R.exists_maxDef (A.erase i)
  rw [← hJd]
  rcases J.eq_empty_or_nonempty with rfl | hne
  · rw [R.defi_empty]; exact hd
  · exact hA.minimal J (Finset.ssubset_of_subset_of_ssubset hJ (erase_ssubset hi)) hne

/-- At level zero every proper subfamily of `A` is strict. -/
lemma IsMinMaximizer.strict_erase {F A : Finset ι} (hA : R.IsMinMaximizer F A)
    (hd : R.maxDef F = 0) {i : ι} (hi : i ∈ A) : R.Strict (A.erase i) := by
  intro J hJ hne
  have := hA.minimal J (Finset.ssubset_of_subset_of_ssubset hJ (erase_ssubset hi)) hne
  rw [hd] at this
  simp only [defi] at this
  omega

variable (R)

/-- If every single-row deletion of a nonempty `A` is satisfiable, then `A` is unsatisfiable iff
it is minimally unsatisfiable, iff it is balanced-lean. -/
theorem not_satisfiable_iff_of_deletions {A : Finset ι} (hne : A.Nonempty)
    (hdel : ∀ i ∈ A, R.Satisfiable (A.erase i)) :
    (¬ R.Satisfiable A ↔ R.MinimalUnsat A) ∧ (¬ R.Satisfiable A ↔ R.BalancedLean A) := by
  refine ⟨⟨fun h => ⟨h, hdel⟩, fun h => h.1⟩, ⟨fun h => MinimalUnsat.balancedLean R ⟨h, hdel⟩,
    fun h => h.not_satisfiable R hne⟩⟩

open Classical in
/-- **The reduction of satisfiability to a recognition oracle**.  The answer at
`F` uses the oracle `O` only at the chosen minimal maximizer `A` and recurses on the deletions
`A - i` (skipped at level zero) and on the remainder `F \ A`. -/
noncomputable def satVia (O : Finset ι → Bool) (F : Finset ι) : Bool :=
  if hs : R.Strict F then true else
    (decide (R.maxDef F = 0) ||
        @decide (∀ i ∈ Classical.choose (R.exists_minMaximizer hs),
          satVia O ((Classical.choose (R.exists_minMaximizer hs)).erase i) = true)
          (Classical.propDecidable _)) &&
      !O (Classical.choose (R.exists_minMaximizer hs)) &&
      satVia O (F \ Classical.choose (R.exists_minMaximizer hs))
termination_by F.card
decreasing_by
  all_goals
    have hA := Classical.choose_spec (R.exists_minMaximizer hs)
    first
    | exact card_lt_card (sdiff_ssubset hA.sub hA.nonempty)
    | exact lt_of_lt_of_le (card_erase_lt_of_mem ‹_›) (card_le_card hA.sub)

/-- **Theorem 4.5, `(1)/(2) ⇒ (3)`, generic form.**  If the oracle answers "unsatisfiable"
correctly on every nonempty `A ⊆ F` with `δ(A) = δ*(A)` all of whose single-row deletions are
satisfiable, then `satVia` decides full satisfiability of `F`. -/
theorem satVia_correct (O : Finset ι → Bool) (F : Finset ι)
    (hO : ∀ A ⊆ F, A.Nonempty → R.defi A = R.maxDef A → (∀ i ∈ A, R.Satisfiable (A.erase i)) →
      (O A = true ↔ ¬ R.Satisfiable A)) :
    R.satVia O F = true ↔ R.Satisfiable F := by
  induction F using Finset.strongInduction with
  | H F ih =>
  rw [satVia]
  split_ifs with h
  · simp only [true_iff]; exact R.strict_satisfiable h
  have hA := Classical.choose_spec (R.exists_minMaximizer h)
  set A := Classical.choose (R.exists_minMaximizer h)
  have hdel : ∀ i ∈ A, (R.satVia O (A.erase i) = true ↔ R.Satisfiable (A.erase i)) :=
    fun i hi => ih _ (Finset.ssubset_of_ssubset_of_subset (erase_ssubset hi) hA.sub)
      (fun B hB => hO B (hB.trans ((erase_subset _ _).trans hA.sub)))
  have hH := ih (F \ A) (sdiff_ssubset hA.sub hA.nonempty) (fun B hB => hO B (hB.trans sdiff_subset))
  have hsplit := (R.lemma_4_4 hA.sub hA.attains).2
  have hP : (R.maxDef F = 0 ∨ ∀ i ∈ A, R.satVia O (A.erase i) = true) ↔
      ∀ i ∈ A, R.Satisfiable (A.erase i) := by
    constructor
    · rintro (h0 | hall) i hi
      · exact R.strict_satisfiable (hA.strict_erase h0 hi)
      · exact (hdel i hi).1 (hall i hi)
    · intro hall; exact Or.inr fun i hi => (hdel i hi).2 (hall i hi)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rw [hP, hH, hsplit]
  by_cases hall : ∀ i ∈ A, R.Satisfiable (A.erase i)
  · have hOA := hO A hA.sub hA.nonempty hA.defi_eq_maxDef hall
    have : O A = false ↔ R.Satisfiable A := by
      rw [← not_iff_not, Bool.not_eq_false, hOA]
    rw [this]
    tauto
  · simp only [hall, false_and, false_iff, not_and]
    intro hAs _
    push Not at hall
    obtain ⟨i, hi, hns⟩ := hall
    exact hns (R.satisfiable_mono (erase_subset i A) hAs)

/-- **Theorem 4.5, `(1) ⇒ (3)`**: an oracle recognizing minimal unsatisfiability (needed only on
subfamilies `A ⊆ F` with `δ(A) = δ*(A)`, hence at whole-family deficiency `≤ δ*(F)`) decides
full satisfiability. -/
theorem satVia_correct_minimalUnsat (O : Finset ι → Bool) (F : Finset ι)
    (hO : ∀ A ⊆ F, A.Nonempty → R.defi A = R.maxDef A → (O A = true ↔ R.MinimalUnsat A)) :
    R.satVia O F = true ↔ R.Satisfiable F :=
  R.satVia_correct O F fun A hA hne hd hdel => by
    rw [hO A hA hne hd]; exact ((R.not_satisfiable_iff_of_deletions hne hdel).1).symm

/-- **Theorem 4.5, `(2) ⇒ (3)`**: an oracle recognizing balanced leanness (needed only on
subfamilies `A ⊆ F` with `δ(A) = δ*(A)`) decides full satisfiability. -/
theorem satVia_correct_balancedLean (O : Finset ι → Bool) (F : Finset ι)
    (hO : ∀ A ⊆ F, A.Nonempty → R.defi A = R.maxDef A → (O A = true ↔ R.BalancedLean A)) :
    R.satVia O F = true ↔ R.Satisfiable F :=
  R.satVia_correct O F fun A hA hne hd hdel => by
    rw [hO A hA hne hd]; exact ((R.not_satisfiable_iff_of_deletions hne hdel).2).symm

/-- The oracle queries are at parameters at most the input bound: every queried `A`
satisfies `0 ≤ δ(A) = δ*(A) ≤ δ*(F)`. -/
lemma query_level {F A : Finset ι} (hA : A ⊆ F) (hd : R.defi A = R.maxDef A) :
    0 ≤ R.defi A ∧ R.defi A ≤ R.maxDef F :=
  ⟨hd ▸ R.maxDef_nonneg A, R.defi_le_maxDef hA⟩

end Rows

end Autarkies
