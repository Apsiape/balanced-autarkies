import Autarkies.Basic
import Mathlib.Combinatorics.Hall.Finite

/-!
# The defect form of Hall's theorem: `δ*(F) = |F| - ν`

Section 2.  "Hall's theorem, with extra variables adjacent to every row, gives
`δ*(F) = |F| - ν`."  Here `ν` (`Rows.matchingNumber`) is the maximum number of rows of `F`
that can be matched to distinct variables of their own rows.
-/

namespace Autarkies

open Finset

variable {ι V : Type*}

namespace Rows

variable (R : Rows ι V)

lemma matchable_empty : R.Matchable (∅ : Finset ι) :=
  ⟨fun i => absurd i.2 (notMem_empty _), fun i => absurd i.2 (notMem_empty _),
    fun i => absurd i.2 (notMem_empty _)⟩

lemma exists_matchable_card (F : Finset ι) :
    ∃ M ⊆ F, R.Matchable M ∧ M.card = R.matchingNumber F := by
  classical
  obtain ⟨M, hM, h⟩ := exists_mem_eq_sup (F.powerset.filter R.Matchable)
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset F, R.matchable_empty⟩⟩ card
  obtain ⟨hMF, hMm⟩ := mem_filter.1 hM
  refine ⟨M, mem_powerset.1 hMF, hMm, ?_⟩
  rw [← h, matchingNumber]

lemma card_le_matchingNumber {F M : Finset ι} (hMF : M ⊆ F) (hM : R.Matchable M) :
    M.card ≤ R.matchingNumber F := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hMF, hM⟩)

variable [DecidableEq V]

/-- Every subfamily has deficiency at most `|F| - ν`. -/
lemma defi_le_card_sub_matchingNumber {F J : Finset ι} (hJ : J ⊆ F) :
    R.defi J ≤ F.card - R.matchingNumber F := by
  classical
  obtain ⟨M, hMF, ⟨f, hf, hfv⟩, hMc⟩ := R.exists_matchable_card F
  -- `M ∩ J` is matched injectively into `V(J)`
  have h1 : (M ∩ J).card ≤ (R.varsOf J).card := by
    rw [← card_attach]
    refine card_le_card_of_injOn (fun i => f ⟨i.1, (mem_inter.1 i.2).1⟩) ?_ ?_
    · intro i _
      exact R.vars_subset_varsOf (mem_inter.1 i.2).2 (hfv _)
    · intro i _ j _ hij
      have := hf hij
      exact Subtype.ext (by simpa using congrArg Subtype.val this)
  have h2 : M ⊆ (M ∩ J) ∪ (F \ J) := by
    intro i hi
    by_cases hiJ : i ∈ J
    · exact mem_union_left _ (mem_inter.2 ⟨hi, hiJ⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨hMF hi, hiJ⟩)
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have h4 : (F \ J).card + J.card = F.card := card_sdiff_add_card_eq_card hJ
  simp only [defi]
  omega

/-- **The defect form of Hall's theorem**: `δ*(F) = |F| - ν`. -/
theorem maxDef_eq_card_sub_matchingNumber (F : Finset ι) :
    R.maxDef F = F.card - R.matchingNumber F := by
  classical
  apply le_antisymm
  · exact R.maxDef_le_iff.2 fun J hJ => R.defi_le_card_sub_matchingNumber hJ
  -- Hall with `k` extra variables adjacent to every row
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = R.maxDef F := ⟨_, Int.toNat_of_nonneg (R.maxDef_nonneg F)⟩
  let t : F → Finset (V ⊕ Fin k) := fun i => (R.vars i).disjSum univ
  have hall : ∀ s : Finset F, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hb : s.biUnion t = (R.varsOf (s.map (Function.Embedding.subtype _))).disjSum univ := by
      ext x
      rcases x with v | j
      · simp [t, mem_varsOf]
      · simp [t, hs.exists_mem]
    rw [hb, card_disjSum, card_univ, Fintype.card_fin]
    have := R.defi_le_maxDef (J := s.map (Function.Embedding.subtype _)) (F := F)
      (by intro i hi; obtain ⟨j, _, rfl⟩ := mem_map.1 hi; exact j.2)
    simp only [defi, card_map] at this
    omega
  obtain ⟨g, hg, hgt⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).1 hall
  let M := F.filter (fun i => ∃ h : i ∈ F, (g ⟨i, h⟩).isLeft = true)
  have hmem : ∀ i : M, ∃ h : (i : ι) ∈ F, (g ⟨i, h⟩).isLeft = true :=
    fun i => (mem_filter.1 i.2).2
  have hM : R.Matchable M := by
    refine ⟨fun i => (g ⟨i.1, (hmem i).1⟩).getLeft (hmem i).2, ?_, ?_⟩
    · intro a b hab
      have h1 := Sum.inl_getLeft (g ⟨a.1, (hmem a).1⟩) (hmem a).2
      have h2 := Sum.inl_getLeft (g ⟨b.1, (hmem b).1⟩) (hmem b).2
      have : g ⟨a.1, (hmem a).1⟩ = g ⟨b.1, (hmem b).1⟩ := by
        rw [← h1, ← h2]; exact congrArg Sum.inl hab
      have := hg this; simp only [Subtype.mk.injEq] at this; exact Subtype.ext this
    · intro i
      have h1 := Sum.inl_getLeft (g ⟨i.1, (hmem i).1⟩) (hmem i).2
      have h3 := hgt ⟨i.1, (hmem i).1⟩
      rw [← h1] at h3
      exact Finset.inl_mem_disjSum.1 h3
  have hcard : (F \ M).card ≤ k := by
    have hr : ∀ i : (F \ M : Finset ι), ∃ h : (i : ι) ∈ F, (g ⟨i, h⟩).isRight = true := by
      intro i
      obtain ⟨hiF, hiM⟩ := mem_sdiff.1 i.2
      refine ⟨hiF, ?_⟩
      have : ¬ (g ⟨i, hiF⟩).isLeft = true := fun h => hiM (mem_filter.2 ⟨hiF, hiF, h⟩)
      simpa using this
    rw [← card_attach]
    calc (F \ M).attach.card ≤ (univ : Finset (Fin k)).card := by
          refine card_le_card_of_injOn (fun i => (g ⟨i.1, (hr i).1⟩).getRight (hr i).2)
            (fun _ _ => mem_coe.2 (mem_univ _)) ?_
          intro a _ b _ hab
          have h1 := Sum.inr_getRight (g ⟨a.1, (hr a).1⟩) (hr a).2
          have h2 := Sum.inr_getRight (g ⟨b.1, (hr b).1⟩) (hr b).2
          have : g ⟨a.1, (hr a).1⟩ = g ⟨b.1, (hr b).1⟩ := by
            rw [← h1, ← h2]; exact congrArg Sum.inr hab
          have := hg this; simp only [Subtype.mk.injEq] at this; exact Subtype.ext this
      _ = k := by simp
  have h1 : M.card ≤ R.matchingNumber F := R.card_le_matchingNumber (filter_subset _ F) hM
  have h2 : (F \ M).card + M.card = F.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

end Rows

end Autarkies
