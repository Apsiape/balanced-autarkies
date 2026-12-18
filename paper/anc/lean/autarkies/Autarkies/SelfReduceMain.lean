import Autarkies.SelfReduce
import Autarkies.Deletion

/-!
# Theorem 4.5, `(3) ⇒ (4)`: the shortening procedure and its correctness

`shortenStep` replaces row `r` by a candidate pair accepted by the
satisfiability test; `shortenAll` processes a list of rows.  Every trial family keeps the fixed
maximum matching, hence has maximum deficiency at most the original one (`trial_maxDef_le`), so
a test that is correct only at maximum deficiency `≤ k` suffices.  Combined with the deletion
procedure this yields a quasi-maximal balanced autarky of maximum support
(`theorem_4_5_from_sat`).
-/

namespace Autarkies

open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

namespace Rows

open Classical in
/-- One shortening step: replace row `r` by a candidate pair that the test
accepts (if none is accepted, which cannot happen on a correct history, keep the row). -/
noncomputable def shortenStep (test : SatTest ι V) (F : Finset ι) (own : ι → Option V)
    (R : Rows ι V) (r : ι) : Rows ι V :=
  if h : ∃ S ∈ R.candPairs own r, test (R.setVars r S) F = true then
    R.setVars r (Classical.choose h) else R

/-- Shorten the rows of a list, one at a time. -/
noncomputable def shortenAll (test : SatTest ι V) (F : Finset ι) (own : ι → Option V) :
    Rows ι V → List ι → Rows ι V
  | R, [] => R
  | R, r :: l => shortenAll test F own (shortenStep test F own R r) l

/-- The invariant of the shortening procedure, relative to the original rows `R0`. -/
structure ShortInv (R0 : Rows ι V) (F : Finset ι) (own : ι → Option V) (R : Rows ι V) :
    Prop where
  sign_eq : R.sign = R0.sign
  vars_sub : ∀ i, R.vars i ⊆ R0.vars i
  matching : R.IsMatchingOn F own
  sat : R.Satisfiable F

variable {R0 R : Rows ι V} {F : Finset ι} {own : ι → Option V}

/-- The matching survives every trial. -/
lemma IsMatchingOn.setVars (hm : R.IsMatchingOn F own) {r : ι} {S : Finset V}
    (hS : S ∈ R.candPairs own r) : (R.setVars r S).IsMatchingOn F own := by
  refine ⟨fun i hi v hv => ?_, hm.inj⟩
  by_cases hir : i = r
  · subst hir
    rw [setVars_vars_self]
    exact (mem_candPairs hS (hm.mem i hi)).2.2 v hv
  · rw [setVars_vars_ne R S hir]; exact hm.mem i hi v hv

/-- A family keeping the maximum matching of `R0` has maximum deficiency at most `δ*_{R0}(F)`. -/
lemma maxDef_le_of_matching (hmax : (matched F own).card = R0.matchingNumber F)
    (hm : R.IsMatchingOn F own) : R.maxDef F ≤ R0.maxDef F := by
  rw [R0.maxDef_eq_card_sub_matchingNumber, ← hmax]; exact hm.maxDef_le

/-- **Every query stays within the bound**: each trial family has maximum
deficiency at most that of the original family. -/
lemma trial_maxDef_le (hmax : (matched F own).card = R0.matchingNumber F)
    (hI : ShortInv R0 F own R) {r : ι} {S : Finset V} (hS : S ∈ R.candPairs own r) :
    (R.setVars r S).maxDef F ≤ R0.maxDef F :=
  maxDef_le_of_matching hmax (hI.matching.setVars hS)

lemma shortenStep_spec (test : SatTest ι V) (k : ℤ) (htest : test.CorrectUpTo k)
    (hk : R0.maxDef F ≤ k) (hmax : (matched F own).card = R0.matchingNumber F)
    (hI : ShortInv R0 F own R) {r : ι} (hr : r ∈ F) :
    ShortInv R0 F own (shortenStep test F own R r) ∧
      ((shortenStep test F own R r).vars r).card = 2 ∧
      ∀ i, i ≠ r → (shortenStep test F own R r).vars i = R.vars i := by
  have hm : ∀ m, own r = some m → m ∈ R.vars r := hI.matching.mem r hr
  obtain ⟨x, hx⟩ := hI.sat
  obtain ⟨S, hS, hSb⟩ := exists_candPair (hx r hr) hm
  have hex : ∃ S ∈ R.candPairs own r, test (R.setVars r S) F = true :=
    ⟨S, hS, (htest _ _ ((trial_maxDef_le hmax hI hS).trans hk)).2 ⟨x, setVars_isModel hx hSb⟩⟩
  unfold shortenStep
  rw [dif_pos hex]
  obtain ⟨hS', htS'⟩ := Classical.choose_spec hex
  obtain ⟨hsub, hcard, -⟩ := mem_candPairs hS' hm
  refine ⟨⟨hI.sign_eq, fun i => ?_, hI.matching.setVars hS',
    (htest _ _ ((trial_maxDef_le hmax hI hS').trans hk)).1 htS'⟩, ?_, fun i hi => ?_⟩
  · by_cases hir : i = r
    · subst hir; rw [setVars_vars_self]; exact hsub.trans (hI.vars_sub i)
    · rw [setVars_vars_ne R _ hir]; exact hI.vars_sub i
  · rw [setVars_vars_self]; exact hcard
  · exact setVars_vars_ne R _ hi

lemma shortenAll_spec (test : SatTest ι V) (k : ℤ) (htest : test.CorrectUpTo k)
    (hk : R0.maxDef F ≤ k) (hmax : (matched F own).card = R0.matchingNumber F) :
    ∀ (l : List ι) (R : Rows ι V), ShortInv R0 F own R → (∀ r ∈ l, r ∈ F) →
      ShortInv R0 F own (shortenAll test F own R l) ∧
      ∀ i, (i ∈ l ∨ (R.vars i).card = 2) → ((shortenAll test F own R l).vars i).card = 2
  | [], R, hI, _ => ⟨hI, fun i hi => by simpa [shortenAll] using hi⟩
  | r :: l, R, hI, hl => by
    obtain ⟨hI', hcard, hne⟩ :=
      shortenStep_spec test k htest hk hmax hI (hl r List.mem_cons_self)
    obtain ⟨h1, h2⟩ := shortenAll_spec test k htest hk hmax l _ hI'
      (fun r' hr' => hl r' (List.mem_cons_of_mem _ hr'))
    refine ⟨h1, fun i hi => h2 i ?_⟩
    by_cases hir : i = r
    · subst hir; exact Or.inr hcard
    · rcases hi with hi | hi
      · exact Or.inl ((List.mem_cons.1 hi).resolve_left hir)
      · exact Or.inr (by rw [hne i hir]; exact hi)

/-- **Model finding by shortening**.  Starting from a satisfiable family with
`δ* ≤ k` and a maximum matching, the shortened family is satisfiable, every row of `F` has become
a pair of its original variables, the maximum deficiency has not increased, and every solution
of the final pair equations (`bothValues_pair_iff`) is a model of the original family. -/
theorem shorten_correct (test : SatTest ι V) (k : ℤ) (htest : test.CorrectUpTo k)
    (R0 : Rows ι V) (F : Finset ι) (hk : R0.maxDef F ≤ k) (hsat : R0.Satisfiable F)
    (own : ι → Option V) (hown : R0.IsMatchingOn F own)
    (hmax : (matched F own).card = R0.matchingNumber F) :
    let R := shortenAll test F own R0 F.toList
    R.Satisfiable F ∧ R.maxDef F ≤ R0.maxDef F ∧ R.sign = R0.sign ∧
      (∀ i ∈ F, ∃ u w, u ≠ w ∧ R.vars i = {u, w} ∧ R.vars i ⊆ R0.vars i) ∧
      ∀ x, R.IsModel F x → R0.IsModel F x := by
  intro R
  obtain ⟨hI, hcard⟩ := shortenAll_spec test k htest hk hmax F.toList R0
    ⟨rfl, fun _ => subset_rfl, hown, hsat⟩ (fun r hr => mem_toList.1 hr)
  refine ⟨hI.sat, maxDef_le_of_matching hmax hI.matching, hI.sign_eq, fun i hi => ?_,
    fun x hx => isModel_of_vars_subset (fun i _ => hI.vars_sub i) hI.sign_eq hx⟩
  obtain ⟨u, w, huw, he⟩ := card_eq_two.1 (hcard i (Or.inl (mem_toList.2 hi)))
  exact ⟨u, w, huw, he, hI.vars_sub i⟩

/-- **Theorem 4.5, `(3) ⇒ (4)`**.  Given a satisfiability test correct at maximum
deficiency `≤ k` and a family with `δ*(F0) ≤ k`: run the deletion procedure, fix a maximum
matching of its final family `C`, and shorten `C` to pairs.  The pair family is satisfiable, and
for every solution `x` the output autarky is a quasi-maximal balanced autarky of `F0` whose
support is the maximum support. -/
theorem theorem_4_5_from_sat (test : SatTest ι V) (k : ℤ) (htest : test.CorrectUpTo k)
    (R0 : Rows ι V) (F0 : Finset ι) (hk : R0.maxDef F0 ≤ k) (own : ι → Option V)
    (hown : (deletion test R0 F0).1.IsMatchingOn (deletion test R0 F0).2.1 own)
    (hmax : (matched (deletion test R0 F0).2.1 own).card =
      (deletion test R0 F0).1.matchingNumber (deletion test R0 F0).2.1) :
    let C := (deletion test R0 F0).2.1
    let R := shortenAll test C own (deletion test R0 F0).1 C.toList
    R.Satisfiable C ∧ (∀ i ∈ C, (R.vars i).card = 2) ∧
    ∀ x, R.IsModel C x →
      R0.IsQuasiMaximal F0 (outputAutarky (deletionSupport test R0 F0) x) ∧
      R0.support F0 (outputAutarky (deletionSupport test R0 F0) x) =
        deletionSupport test R0 F0 ∧
      ∀ β, R0.IsBalancedAutarky F0 β → R0.support F0 β ⊆ deletionSupport test R0 F0 := by
  intro C R
  obtain ⟨hinv, hfin⟩ := delLoop_spec test k htest (F0.card + 1) R0 F0 ∅
    (delInv_init R0 F0 k hk) (by omega)
  have hkC : (deletion test R0 F0).1.maxDef C ≤ k := hinv.maxDef_le
  have hsatC : (deletion test R0 F0).1.Satisfiable C := (htest _ _ hkC).1 hfin
  obtain ⟨hs, -, -, hpairs, hmod⟩ :=
    shorten_correct test k htest _ C hkC hsatC own hown hmax
  refine ⟨hs, fun i hi => ?_, fun x hx => ?_⟩
  · obtain ⟨u, w, huw, he, -⟩ := hpairs i hi
    rw [he, card_pair huw]
  · have hxC := hmod x hx
    obtain ⟨-, h2, h3⟩ := deletion_correct test k htest R0 F0 hk
    exact ⟨⟨(h2 x hxC).1, deletion_quasiMaximal test k htest R0 F0 hk x hxC⟩, (h2 x hxC).2, h3⟩

end Rows

end Autarkies
