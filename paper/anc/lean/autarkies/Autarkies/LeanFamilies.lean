import Autarkies.Strict

/-!
# Balanced-lean families and Lemma 4.1

Section 4.
-/

namespace Autarkies

open Finset

variable {ι V : Type*}

namespace Rows

variable (R : Rows ι V)

/-- Minimal NAE-unsatisfiability: `C` has no full model but every single-row deletion has one.  By heredity of satisfiability this is the same as every proper subfamily being
satisfiable (`MinimalUnsat.satisfiable_of_ssubset`). -/
def MinimalUnsat [DecidableEq ι] (C : Finset ι) : Prop :=
  ¬ R.Satisfiable C ∧ ∀ i ∈ C, R.Satisfiable (C.erase i)

lemma MinimalUnsat.satisfiable_of_ssubset [DecidableEq ι] {C C' : Finset ι}
    (h : R.MinimalUnsat C) (hC' : C' ⊂ C) : R.Satisfiable C' := by
  obtain ⟨i, hiC, hiC'⟩ := exists_of_ssubset hC'
  exact R.satisfiable_mono (subset_erase.2 ⟨hC'.1, hiC'⟩) (h.2 i hiC)

/-- Balanced autarkies restrict to subfamilies. -/
lemma IsBalancedAutarky.mono {F F' : Finset ι} {α : V → Option (ZMod 2)}
    (h : R.IsBalancedAutarky F' α) (hF : F ⊆ F') : R.IsBalancedAutarky F α :=
  fun i hi => h i (hF hi)

/-- The value of a partial assignment, completed by a total assignment `y`. -/
def complete (α : V → Option (ZMod 2)) (y : V → ZMod 2) : V → ZMod 2 :=
  fun v => (α v).getD (y v)

/-- Combining a balanced autarky with a model of the untouched rows gives a model. -/
lemma isModel_complete {F : Finset ι} {α : V → Option (ZMod 2)} (hα : R.IsBalancedAutarky F α)
    {y : V → ZMod 2} (hy : R.IsModel (F.filter fun i => ∀ v ∈ R.vars i, α v = none) y) :
    R.IsModel F (complete α y) := by
  intro i hi
  by_cases ht : ∃ v ∈ R.vars i, (α v).isSome
  · obtain ⟨u, hu, v, hv, a, b, hau, hbv, hne⟩ := hα i hi ht
    exact ⟨u, hu, v, hv, by simpa [lit, complete, hau, hbv] using hne⟩
  · push Not at ht
    have hnone : ∀ v ∈ R.vars i, α v = none := fun v hv => by
      simpa using ht v hv
    obtain ⟨u, hu, v, hv, hne⟩ := hy i (mem_filter.2 ⟨hi, hnone⟩)
    exact ⟨u, hu, v, hv, by simpa [lit, complete, hnone u hu, hnone v hv] using hne⟩

variable [DecidableEq V]

/-- A minimal unsatisfiable family is balanced-lean. -/
theorem MinimalUnsat.balancedLean [DecidableEq ι] {C : Finset ι} (h : R.MinimalUnsat C) :
    R.BalancedLean C := by
  intro α hα
  by_contra hne
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 hne
  simp only [support, mem_filter] at hv
  obtain ⟨i, hi, hvi⟩ := (R.mem_varsOf).1 hv.1
  have hsub : (C.filter fun i => ∀ v ∈ R.vars i, α v = none) ⊂ C := by
    refine ⟨filter_subset _ _, fun hsub => ?_⟩
    have := (mem_filter.1 (hsub hi)).2 v hvi
    simp [this] at hv
  obtain ⟨y, hy⟩ := h.satisfiable_of_ssubset R hsub
  exact h.1 ⟨_, R.isModel_complete hα hy⟩

/-- A balanced-lean family cannot be touched by any balanced autarky of a larger family. -/
lemma BalancedLean.untouched {F C : Finset ι} (hC : R.BalancedLean C) (hCF : C ⊆ F)
    {α : V → Option (ZMod 2)} (hα : R.IsBalancedAutarky F α) :
    ∀ v ∈ R.varsOf C, α v = none := by
  intro v hv
  have := hC α (hα.mono R hCF)
  by_contra hne
  have : v ∈ R.support C α := mem_filter.2 ⟨hv, by simpa [Option.isSome_iff_ne_none] using hne⟩
  simp_all

/-- **Lemma 4.1**: for every balanced-lean family `C`, `δ(C) = δ*(C)`. -/
theorem defi_eq_maxDef_of_balancedLean [DecidableEq ι] {C : Finset ι} (hC : R.BalancedLean C) :
    R.defi C = R.maxDef C := by
  -- an inclusion-maximal (here: maximum-cardinality) maximizer `A`
  obtain ⟨A, hAmem, hAmax⟩ := exists_max_image
    (C.powerset.filter fun A => R.defi A = R.maxDef C) card
    (by obtain ⟨J, hJ, h⟩ := R.exists_maxDef C; exact ⟨J, mem_filter.2 ⟨mem_powerset.2 hJ, h⟩⟩)
  obtain ⟨hAC, hAdef⟩ := mem_filter.1 hAmem
  rw [mem_powerset] at hAC
  by_cases hAeq : A = C
  · subst hAeq; exact hAdef
  exfalso
  set D := C \ A
  have hDne : D.Nonempty := sdiff_nonempty.2 fun h => hAeq (subset_antisymm hAC h)
  obtain ⟨W, hW⟩ : ∃ W, W = R.varsOf A := ⟨_, rfl⟩
  have hstrict : (R.erase W).Strict D := by
    intro J hJD hJne
    have hdisj : Disjoint A J := disjoint_of_subset_right hJD disjoint_sdiff
    have hAJC : A ∪ J ⊆ C := union_subset hAC (hJD.trans sdiff_subset)
    have hle := R.defi_le_maxDef hAJC
    have hne : R.defi (A ∪ J) ≠ R.maxDef C := by
      intro h
      have := hAmax (A ∪ J) (mem_filter.2 ⟨mem_powerset.2 hAJC, h⟩)
      rw [card_union_of_disjoint hdisj] at this
      have := hJne.card_pos; omega
    have hlt : R.defi (A ∪ J) < R.defi A := by rw [hAdef]; exact lt_of_le_of_ne hle hne
    rw [R.varsOf_erase]
    have hvU : R.varsOf (A ∪ J) = W ∪ R.varsOf J := hW ▸ R.varsOf_union A J
    have hc : (R.varsOf J \ W).card + W.card = (W ∪ R.varsOf J).card := by
      rw [union_comm, card_sdiff_add_card]
    simp only [defi, hvU, card_union_of_disjoint hdisj, ← hW] at hlt
    push_cast at hlt
    omega
  obtain ⟨y, hy⟩ := (R.erase W).strict_satisfiable hstrict
  -- the resulting nonempty balanced autarky
  obtain ⟨S, hS⟩ : ∃ S, S = R.varsOf D \ W := ⟨_, rfl⟩
  let α : V → Option (ZMod 2) := fun v => if v ∈ S then some (y v) else none
  have hα : R.IsBalancedAutarky C α := by
    intro i hiC ⟨v, hvi, hvs⟩
    have hvS : v ∈ S := by by_contra h; simp [α, h] at hvs
    have hiD : i ∈ D := by
      refine mem_sdiff.2 ⟨hiC, fun hiA => ?_⟩
      rw [hS] at hvS
      exact (mem_sdiff.1 hvS).2 (hW ▸ R.vars_subset_varsOf hiA hvi)
    obtain ⟨u, hu, w, hw, hne⟩ := hy i hiD
    rw [erase_vars, mem_sdiff] at hu hw
    have huS : u ∈ S := hS ▸ mem_sdiff.2 ⟨R.vars_subset_varsOf hiD hu.1, hu.2⟩
    have hwS : w ∈ S := hS ▸ mem_sdiff.2 ⟨R.vars_subset_varsOf hiD hw.1, hw.2⟩
    exact ⟨u, hu.1, w, hw.1, y u, y w, by simp [α, huS], by simp [α, hwS],
      by simpa [lit] using hne⟩
  have hsupp := hC α hα
  have hSne : S.Nonempty := by
    have := hstrict D subset_rfl hDne
    rw [R.varsOf_erase, ← hS] at this
    exact card_pos.1 (by omega)
  obtain ⟨v, hv⟩ := hSne
  have : v ∈ R.support C α := by
    refine mem_filter.2 ⟨R.varsOf_mono (sdiff_subset : C \ A ⊆ C) ?_, by simp [α, hv]⟩
    rw [hS] at hv; exact (mem_sdiff.1 hv).1
  rw [hsupp] at this; simp at this

/-- In particular a minimal unsatisfiable family has nonnegative deficiency. -/
theorem MinimalUnsat.defi_eq_maxDef [DecidableEq ι] {C : Finset ι} (h : R.MinimalUnsat C) :
    R.defi C = R.maxDef C :=
  R.defi_eq_maxDef_of_balancedLean (h.balancedLean R)

theorem MinimalUnsat.defi_nonneg [DecidableEq ι] {C : Finset ι} (h : R.MinimalUnsat C) :
    0 ≤ R.defi C := by
  rw [h.defi_eq_maxDef R]; exact R.maxDef_nonneg C

end Rows

end Autarkies
