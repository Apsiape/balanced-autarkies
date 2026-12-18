import Autarkies.Deletion
import Autarkies.LeanFamilies

/-!
# Recognition from a quasi-maximal autarky

Section 4, "Quasi-maximality and support" and "Two recognition consequences".  These are the reductions `(4) ⇒ (1), (2), (3)` of Theorem 4.5
: an oracle returning a quasi-maximal balanced autarky decides full
satisfiability, balanced leanness and minimal unsatisfiability, and gives maximum support.
Each reduction is stated as a correctness statement; the oracle is only assumed correct on
families whose maximum deficiency is at most the input parameter.
-/

namespace Autarkies

open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

namespace Rows

variable (R : Rows ι V)

/-- The rows of `F` not touched by the partial assignment `α`. -/
def untouched (F : Finset ι) (α : V → Option (ZMod 2)) : Finset ι :=
  F.filter fun i => ∀ v ∈ R.vars i, α v = none

lemma untouched_subset (F : Finset ι) (α : V → Option (ZMod 2)) : R.untouched F α ⊆ F :=
  filter_subset _ _

/-- **Quasi-maximal** balanced autarky: a balanced autarky such that deleting
the rows it touches leaves a balanced-lean family. -/
def IsQuasiMaximal (F : Finset ι) (α : V → Option (ZMod 2)) : Prop :=
  R.IsBalancedAutarky F α ∧ R.BalancedLean (R.untouched F α)

/-- A total assignment, viewed as a partial assignment assigning every variable. -/
def total (x : V → ZMod 2) : V → Option (ZMod 2) := fun v => some (x v)

lemma isBalancedAutarky_total {F : Finset ι} {x : V → ZMod 2} (hx : R.IsModel F x) :
    R.IsBalancedAutarky F (total x) := by
  intro i hi _
  obtain ⟨u, hu, w, hw, hne⟩ := hx i hi
  exact ⟨u, hu, w, hw, x u, x w, rfl, rfl, hne⟩

/-- A balanced-lean family with a full model has no variables. -/
lemma BalancedLean.varsOf_eq_empty {F : Finset ι} (hF : R.BalancedLean F) {x : V → ZMod 2}
    (hx : R.IsModel F x) : R.varsOf F = ∅ := by
  have h := hF _ (R.isBalancedAutarky_total hx)
  simpa [support, total] using h

/-- A nonempty balanced-lean family has no full model. -/
lemma BalancedLean.not_satisfiable {F : Finset ι} (hF : R.BalancedLean F) (hne : F.Nonempty) :
    ¬ R.Satisfiable F := by
  rintro ⟨x, hx⟩
  obtain ⟨i, hi⟩ := hne
  obtain ⟨u, hu, -⟩ := hx i hi
  have := R.vars_subset_varsOf hi hu
  rw [hF.varsOf_eq_empty R hx] at this
  exact notMem_empty _ this

variable {R}

/-- Recognition of full satisfiability: a quasi-maximal autarky decides full
satisfiability by whether it touches every row.  No separate empty-row check is needed, since
an empty row is never touched. -/
theorem IsQuasiMaximal.satisfiable_iff {F : Finset ι} {α : V → Option (ZMod 2)}
    (h : R.IsQuasiMaximal F α) : R.Satisfiable F ↔ R.untouched F α = ∅ := by
  constructor
  · intro hs
    by_contra hne
    exact h.2.not_satisfiable R (nonempty_iff_ne_empty.2 hne)
      (R.satisfiable_mono (R.untouched_subset F α) hs)
  · intro he
    refine ⟨complete α 0, R.isModel_complete h.1 ?_⟩
    change R.IsModel (R.untouched F α) 0
    rw [he]
    intro i hi
    exact absurd hi (notMem_empty i)

/-- Recognition of balanced leanness: a quasi-maximal autarky has empty support
exactly when the family is balanced-lean. -/
theorem IsQuasiMaximal.balancedLean_iff {F : Finset ι} {α : V → Option (ZMod 2)}
    (h : R.IsQuasiMaximal F α) : R.BalancedLean F ↔ R.support F α = ∅ := by
  constructor
  · intro hF; exact hF α h.1
  · intro hs
    have hU : R.untouched F α = F := by
      refine filter_true_of_mem fun i hi v hv => ?_
      by_contra hne
      have : v ∈ R.support F α :=
        mem_filter.2 ⟨R.vars_subset_varsOf hi hv, by simpa [Option.isSome_iff_ne_none] using hne⟩
      rw [hs] at this
      exact notMem_empty v this
    have := h.2
    rwa [hU] at this

/-- **Maximum support from a quasi-maximal autarky**.  No balanced autarky uses
a variable still occurring in the untouched remainder; assigning all other occurring variables
(the unused ones arbitrarily) gives a balanced autarky of maximum support. -/
theorem IsQuasiMaximal.maxSupport {F : Finset ι} {α : V → Option (ZMod 2)}
    (h : R.IsQuasiMaximal F α) (y : V → ZMod 2) :
    let U := R.varsOf F \ R.varsOf (R.untouched F α)
    let α' : V → Option (ZMod 2) := fun v => if v ∈ U then some (complete α y v) else none
    R.IsBalancedAutarky F α' ∧ R.support F α' = U ∧
      ∀ β, R.IsBalancedAutarky F β → R.support F β ⊆ U := by
  intro U α'
  refine ⟨?_, ?_, ?_⟩
  · intro i hi ht
    obtain ⟨v, hv, hvs⟩ := ht
    -- `i` is touched by `α`, since it has a variable outside the remainder
    have hiT : ∃ v ∈ R.vars i, (α v).isSome := by
      by_contra hno
      push Not at hno
      have hiU : i ∈ R.untouched F α :=
        mem_filter.2 ⟨hi, fun w hw => by simpa using hno w hw⟩
      have hvU : v ∈ U := by
        by_contra hvU; simp [α', hvU] at hvs
      exact (mem_sdiff.1 hvU).2 (R.vars_subset_varsOf hiU hv)
    obtain ⟨u, hu, w, hw, a, b, ha, hb, hne⟩ := h.1 i hi hiT
    have hmem : ∀ z ∈ R.vars i, (α z).isSome → z ∈ U := by
      intro z hz hzs
      refine mem_sdiff.2 ⟨R.vars_subset_varsOf hi hz, fun hzR => ?_⟩
      obtain ⟨j, hj, hzj⟩ := (R.mem_varsOf).1 hzR
      have := (mem_filter.1 hj).2 z hzj
      simp [this] at hzs
    refine ⟨u, hu, w, hw, a, b, ?_, ?_, hne⟩
    · simp [α', hmem u hu (by simp [ha]), complete, ha]
    · simp [α', hmem w hw (by simp [hb]), complete, hb]
  · ext v
    simp only [support, mem_filter]
    constructor
    · rintro ⟨-, hs⟩; by_contra hvU; simp [α', hvU] at hs
    · intro hv; exact ⟨(mem_sdiff.1 hv).1, by simp [α', hv]⟩
  · intro β hβ v hv
    simp only [support, mem_filter] at hv
    refine mem_sdiff.2 ⟨hv.1, fun hvR => ?_⟩
    have := h.2.untouched R (R.untouched_subset F α) hβ v hvR
    simp [this] at hv

variable (R)

/-- Minimal unsatisfiability, reduced to satisfiability at no larger maximum deficiency
: it is impossible when `δ*(F) ≠ δ(F)` (Lemma 4.1), and otherwise it is decided
by the family and its single-row deletions, all of maximum deficiency at most `δ(F)`. -/
theorem minimalUnsat_iff (F : Finset ι) :
    R.MinimalUnsat F ↔ R.maxDef F = R.defi F ∧ ¬ R.Satisfiable F ∧
      ∀ i ∈ F, R.Satisfiable (F.erase i) := by
  constructor
  · intro h; exact ⟨(h.defi_eq_maxDef R).symm, h.1, h.2⟩
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩

/-- **Theorem 4.5, `(4) ⇒ (1), (2), (3)`**.  Let `qm` be an oracle that
returns a quasi-maximal balanced autarky on every subfamily `G ⊆ F` with `δ*(G) ≤ k`.
* If `δ*(F) ≤ k`, full satisfiability of `F` is decided by whether `qm F` touches every row.
* If `δ(F) ≤ k` (whole-family deficiency), balanced leanness of `F` holds iff `δ*(F) = δ(F)`
  and `qm F` has empty support; minimal unsatisfiability holds iff `δ*(F) = δ(F)`, `qm F`
  leaves a row untouched and every `qm (F.erase i)` touches every row.  In both cases the oracle
  is only consulted when `δ*(F) = δ(F) ≤ k`, which the statement reflects by the conjunct
  `δ*(F) = δ(F)` (a false conjunct means "answer no without any call"). -/
theorem theorem_4_5_from_qm (k : ℤ) (F : Finset ι) (qm : Finset ι → V → Option (ZMod 2))
    (hqm : ∀ G ⊆ F, R.maxDef G ≤ k → R.IsQuasiMaximal G (qm G)) :
    (R.maxDef F ≤ k → (R.Satisfiable F ↔ R.untouched F (qm F) = ∅)) ∧
    (R.defi F ≤ k → (R.BalancedLean F ↔
      R.maxDef F = R.defi F ∧ R.support F (qm F) = ∅)) ∧
    (R.defi F ≤ k → (R.MinimalUnsat F ↔ R.maxDef F = R.defi F ∧
      R.untouched F (qm F) ≠ ∅ ∧ ∀ i ∈ F, R.untouched (F.erase i) (qm (F.erase i)) = ∅)) := by
  refine ⟨fun hk => (hqm F subset_rfl hk).satisfiable_iff, fun hk => ?_, fun hk => ?_⟩
  · constructor
    · intro hF
      have he := (R.defi_eq_maxDef_of_balancedLean hF).symm
      exact ⟨he, ((hqm F subset_rfl (he ▸ hk)).balancedLean_iff).1 hF⟩
    · rintro ⟨he, hs⟩
      exact ((hqm F subset_rfl (he ▸ hk)).balancedLean_iff).2 hs
  · rw [R.minimalUnsat_iff]
    constructor
    · rintro ⟨he, hns, hdel⟩
      have hkF : R.maxDef F ≤ k := he ▸ hk
      refine ⟨he, fun h => hns (((hqm F subset_rfl hkF).satisfiable_iff).2 h), fun i hi => ?_⟩
      exact ((hqm _ (erase_subset i F)
        ((R.maxDef_mono (erase_subset i F)).trans hkF)).satisfiable_iff).1 (hdel i hi)
    · rintro ⟨he, hns, hdel⟩
      have hkF : R.maxDef F ≤ k := he ▸ hk
      refine ⟨he, fun h => hns (((hqm F subset_rfl hkF).satisfiable_iff).1 h), fun i hi => ?_⟩
      exact ((hqm _ (erase_subset i F)
        ((R.maxDef_mono (erase_subset i F)).trans hkF)).satisfiable_iff).2 (hdel i hi)

end Rows

end Autarkies
