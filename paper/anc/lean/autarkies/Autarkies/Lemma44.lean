import Autarkies.LeanFamilies
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Ring

/-!
# Lemma 4.4: splitting at a maximum

"Let `A ⊆ F` attain `δ*(F)` and put `H = F \ A`.  Then `δ*(H) = 0`, and `F` has a full
model if and only if `A` and `H` each have a full model."

The combination step is proved by induction on the rows of `H` (`extend_model`), where a row of `H` meeting the already fixed variables is
satisfied by setting its owner (a distinct variable outside the fixed set, from Hall's theorem)
opposite to a fixed literal; then the owner joins the fixed set.  Rows meeting no fixed variable
keep the values of the model of `H`.
-/

namespace Autarkies

open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

namespace Rows

variable (R : Rows ι V)

/-- Extension of fixed values to a model of `H`, given distinct owners outside the fixed set. -/
theorem extend_model (xH : V → ZMod 2) :
    ∀ (H : Finset ι), R.IsModel H xH → ∀ (W : Finset V) (y : V → ZMod 2) (f : ι → V),
      Set.InjOn f H → (∀ r ∈ H, f r ∈ R.vars r ∧ f r ∉ W) →
        ∃ z : V → ZMod 2, (∀ v ∈ W, z v = y v) ∧ R.IsModel H z := by
  intro H
  induction H using Finset.strongInduction with
  | H H ih =>
  intro hxH W y f hinj hf
  by_cases hmeet : ∃ r ∈ H, (R.vars r ∩ W).Nonempty
  · obtain ⟨r, hr, w, hw⟩ := hmeet
    rw [mem_inter] at hw
    set u := f r
    have hu : u ∈ R.vars r ∧ u ∉ W := hf r hr
    let y' := Function.update y u (y w + R.sign r w + R.sign r u + 1)
    obtain ⟨z, hzW, hz⟩ := ih (H.erase r) (erase_ssubset hr)
      (fun i hi => hxH i (mem_of_mem_erase hi)) (insert u W) y' f
      (hinj.mono (by simp)) (by
        intro r' hr'
        obtain ⟨h1, h2⟩ := hf r' (mem_of_mem_erase hr')
        refine ⟨h1, ?_⟩
        rw [mem_insert, not_or]
        refine ⟨fun h => ?_, h2⟩
        exact ne_of_mem_erase hr' (hinj (mem_of_mem_erase hr') hr h))
    refine ⟨z, fun v hv => ?_, fun i hi => ?_⟩
    · rw [hzW v (mem_insert_of_mem hv)]
      have : v ≠ u := fun h => hu.2 (h ▸ hv)
      simp [y', this]
    · by_cases hir : i = r
      · subst hir
        refine ⟨u, hu.1, w, hw.1, ?_⟩
        have hzu : z u = y w + R.sign i w + R.sign i u + 1 := by
          rw [hzW u (mem_insert_self _ _)]; simp [y']
        have hzw : z w = y w := by
          rw [hzW w (mem_insert_of_mem hw.2)]
          have : w ≠ u := fun h => hu.2 (h ▸ hw.2)
          simp [y', this]
        simp only [lit, hzu, hzw]
        intro h
        have key : ∀ a b c : ZMod 2, a + b + c + 1 + c ≠ a + b := by decide
        exact key _ _ _ h
      · exact hz i (mem_erase.2 ⟨hir, hi⟩)
  · refine ⟨fun v => if v ∈ W then y v else xH v, fun v hv => by simp [hv], fun i hi => ?_⟩
    obtain ⟨u, hu, w, hw, hne⟩ := hxH i hi
    have hdisj : ∀ v ∈ R.vars i, v ∉ W := fun v hv hvW =>
      hmeet ⟨i, hi, v, mem_inter.2 ⟨hv, hvW⟩⟩
    refine ⟨u, hu, w, hw, ?_⟩
    simp only [lit, hdisj u hu, hdisj w hw, ite_false]
    exact hne

lemma bothValues_congr' {i : ι} {x y : V → ZMod 2} (h : ∀ v ∈ R.vars i, x v = y v) :
    R.BothValues i x ↔ R.BothValues i y := by
  unfold Rows.BothValues Rows.lit
  constructor
  · rintro ⟨u, hu, w, hw, hne⟩; exact ⟨u, hu, w, hw, by rwa [← h u hu, ← h w hw]⟩
  · rintro ⟨u, hu, w, hw, hne⟩; exact ⟨u, hu, w, hw, by rwa [h u hu, h w hw]⟩

/-- The key inequality of Lemma 4.4: rows outside a maximizer `A` have at least as many
variables outside `V(A)` as rows. -/
lemma card_le_varsOf_sdiff {F A J : Finset ι} (hAF : A ⊆ F) (hmax : R.defi A = R.maxDef F)
    (hJ : J ⊆ F \ A) : J.card ≤ (R.varsOf J \ R.varsOf A).card := by
  have hdisj : Disjoint A J := disjoint_of_subset_right hJ disjoint_sdiff
  have h1 := R.defi_le_maxDef (union_subset hAF (hJ.trans sdiff_subset) : A ∪ J ⊆ F)
  rw [← hmax] at h1
  have hc : (R.varsOf J \ R.varsOf A).card + (R.varsOf A).card =
      (R.varsOf A ∪ R.varsOf J).card := by rw [union_comm, card_sdiff_add_card]
  simp only [defi, R.varsOf_union, card_union_of_disjoint hdisj] at h1
  push_cast at h1
  omega

/-- **Lemma 4.4 (splitting at a maximum)**.  If a nonempty `A ⊆ F` attains
`δ*(F)` and `H = F \ A`, then `δ*(H) = 0`, and `F` has a full model iff `A` and `H` do.
The case of the empty subfamily is included. The induction fixes one owner at a time. -/
theorem lemma_4_4 {F A : Finset ι} (hAF : A ⊆ F) (hmax : R.defi A = R.maxDef F) :
    R.maxDef (F \ A) = 0 ∧ (R.Satisfiable F ↔ R.Satisfiable A ∧ R.Satisfiable (F \ A)) := by
  classical
  refine ⟨le_antisymm (R.maxDef_le_iff.2 fun J hJ => ?_) (R.maxDef_nonneg _), ?_⟩
  · have := R.card_le_varsOf_sdiff hAF hmax hJ
    have h2 := card_le_card (sdiff_subset : R.varsOf J \ R.varsOf A ⊆ R.varsOf J)
    simp only [defi]; omega
  constructor
  · intro h; exact ⟨R.satisfiable_mono hAF h, R.satisfiable_mono sdiff_subset h⟩
  · rintro ⟨⟨xA, hxA⟩, ⟨xH, hxH⟩⟩
    set H := F \ A
    -- owners from Hall's theorem
    let t : H → Finset V := fun r => R.vars r \ R.varsOf A
    have hall : ∀ s : Finset H, s.card ≤ (s.biUnion t).card := by
      intro s
      have h := R.card_le_varsOf_sdiff hAF hmax (J := s.map (Function.Embedding.subtype _))
        (by intro i hi; obtain ⟨r, -, rfl⟩ := mem_map.1 hi; exact r.2)
      rw [card_map] at h
      refine h.trans (card_le_card ?_)
      intro v hv
      rw [mem_sdiff] at hv
      obtain ⟨i, hi, hvi⟩ := (R.mem_varsOf).1 hv.1
      obtain ⟨r, hr, rfl⟩ := mem_map.1 hi
      exact mem_biUnion.2 ⟨r, hr, mem_sdiff.2 ⟨hvi, hv.2⟩⟩
    obtain ⟨g, hg, hgt⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).1 hall
    by_cases hH : H = ∅
    · refine ⟨xA, fun i hi => ?_⟩
      have : i ∈ A := by
        by_contra hiA
        have : i ∈ H := mem_sdiff.2 ⟨hi, hiA⟩
        rw [hH] at this; exact notMem_empty i this
      exact hxA i this
    obtain ⟨r0, hr0⟩ := nonempty_iff_ne_empty.2 hH
    let f : ι → V := fun i => if h : i ∈ H then g ⟨i, h⟩ else g ⟨r0, hr0⟩
    have hfH : ∀ r (h : r ∈ H), f r = g ⟨r, h⟩ := fun r h => by simp [f, h]
    obtain ⟨z, hzA, hz⟩ := R.extend_model xH H hxH (R.varsOf A) xA f
      (by
        intro a ha b hb hab
        rw [hfH a ha, hfH b hb] at hab
        exact congrArg Subtype.val (hg hab))
      (by
        intro r hr
        rw [hfH r hr]
        have := hgt ⟨r, hr⟩
        exact ⟨(mem_sdiff.1 this).1, (mem_sdiff.1 this).2⟩)
    refine ⟨z, fun i hi => ?_⟩
    by_cases hiA : i ∈ A
    · exact (R.bothValues_congr' fun v hv => (hzA v (R.vars_subset_varsOf hiA hv)).symm).1
        (hxA i hiA)
    · exact hz i (mem_sdiff.2 ⟨hi, hiA⟩)

end Rows

end Autarkies
