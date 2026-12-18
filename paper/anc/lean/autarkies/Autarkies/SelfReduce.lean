import Autarkies.Recognition
import Autarkies.Matching
import Autarkies.Strict

/-!
# Theorem 4.5, `(3) ⇒ (4)`: finding a model by shortening rows to pairs

Proof of Theorem 4.5.  Fix a maximum incidence matching.  Shorten one row at a
time to a pair of literals while preserving feasibility, trying only pairs containing its
matched variable if there is one.  Some pair works, and the matching survives every trial, so
the maximum deficiency never increases (all queries stay within the bound).  At the end the
family consists of pairs; a solution of the pair equations is a model of the original family.
The deletion procedure then gives maximum support and quasi-maximality.

The satisfiability oracle is a `SatTest` (Boolean) that is only assumed correct at maximum
deficiency `≤ k`.  The choice among working pairs is made by `Classical.choose`; any working
pair is fine.  Solving the final pair equations "by propagation" is not formalized as
an algorithm: we prove that the pair system is solvable and that each solution is a model.
-/

namespace Autarkies

open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

namespace Rows

/-- A matching of rows of `F` to variables, given by owners `own i = some v`. -/
structure IsMatchingOn (R : Rows ι V) (F : Finset ι) (own : ι → Option V) : Prop where
  mem : ∀ i ∈ F, ∀ v, own i = some v → v ∈ R.vars i
  inj : ∀ i ∈ F, ∀ j ∈ F, ∀ v, own i = some v → own j = some v → i = j

/-- The matched rows. -/
def matched (F : Finset ι) (own : ι → Option V) : Finset ι := F.filter fun i => (own i).isSome

variable {R : Rows ι V}

lemma IsMatchingOn.matchable {F : Finset ι} {own : ι → Option V} (h : R.IsMatchingOn F own) :
    R.Matchable (matched F own) := by
  have hs : ∀ i : matched F own, (own i).isSome := fun i => (mem_filter.1 i.2).2
  have hF : ∀ i : matched F own, (i : ι) ∈ F := fun i => (mem_filter.1 i.2).1
  refine ⟨fun i => (own i).get (hs i), fun i j hij => ?_, fun i => ?_⟩
  · have hij' : (own i).get (hs i) = (own j).get (hs j) := hij
    exact Subtype.ext (h.inj i (hF i) j (hF j) _ (Option.some_get (hs i)).symm
      (by rw [hij']; exact (Option.some_get (hs j)).symm))
  · exact h.mem i (hF i) _ (Option.some_get (hs i)).symm

/-- A matching bounds the maximum deficiency: `δ*(F) ≤ |F| - |matched|`. -/
lemma IsMatchingOn.maxDef_le {F : Finset ι} {own : ι → Option V} (h : R.IsMatchingOn F own) :
    R.maxDef F ≤ F.card - (matched F own).card := by
  rw [R.maxDef_eq_card_sub_matchingNumber]
  have : (matched F own).card ≤ R.matchingNumber F :=
    R.card_le_matchingNumber (filter_subset _ _ : matched F own ⊆ F) h.matchable
  omega

variable (R)

/-- A maximum matching exists. -/
lemma exists_maxMatching (F : Finset ι) :
    ∃ own, R.IsMatchingOn F own ∧ (matched F own).card = R.matchingNumber F := by
  obtain ⟨M, hMF, ⟨f, hf, hfv⟩, hcard⟩ := R.exists_matchable_card F
  let own : ι → Option V := fun i => if h : i ∈ M then some (f ⟨i, h⟩) else none
  have hmatched : matched F own = M := by
    ext i
    simp only [matched, mem_filter, own]
    constructor
    · rintro ⟨-, h⟩; by_contra hi; simp [hi] at h
    · intro hi; exact ⟨hMF hi, by simp [hi]⟩
  refine ⟨own, ⟨fun i _ v hv => ?_, fun i _ j _ v hi hj => ?_⟩, by rw [hmatched, hcard]⟩
  · by_cases hiM : i ∈ M
    · simp only [own, hiM, dite_true, Option.some.injEq] at hv
      rw [← hv]; exact hfv ⟨i, hiM⟩
    · simp [own, hiM] at hv
  · by_cases hiM : i ∈ M
    · by_cases hjM : j ∈ M
      · simp only [own, hiM, hjM, dite_true, Option.some.injEq] at hi hj
        exact congrArg Subtype.val (hf (hi.trans hj.symm))
      · simp [own, hjM] at hj
    · simp [own, hiM] at hi

/-- Candidate pairs for row `r`: pairs containing its matched variable if
there is one, otherwise all pairs. -/
def candPairs (own : ι → Option V) (r : ι) : Finset (Finset V) :=
  match own r with
  | some m => ((R.vars r).erase m).image fun w => {m, w}
  | none => (R.vars r).powersetCard 2

variable {R}

lemma mem_candPairs {own : ι → Option V} {r : ι} {S : Finset V} (h : S ∈ R.candPairs own r)
    (hm : ∀ m, own r = some m → m ∈ R.vars r) :
    S ⊆ R.vars r ∧ S.card = 2 ∧ ∀ m, own r = some m → m ∈ S := by
  unfold candPairs at h
  cases hr : own r with
  | none =>
    rw [hr] at h
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 h
    exact ⟨h1, h2, fun m hm' => by simp at hm'⟩
  | some m =>
    rw [hr] at h
    obtain ⟨w, hw, rfl⟩ := mem_image.1 h
    have hmr := hm m hr
    refine ⟨insert_subset hmr (singleton_subset_iff.2 (mem_of_mem_erase hw)), ?_, ?_⟩
    · rw [card_pair (ne_of_mem_erase hw).symm]
    · intro m' hm'; cases hm'; exact mem_insert_self _ _

omit [DecidableEq V] in
lemma setVars_vars_ne (R : Rows ι V) {r i : ι} (S : Finset V) (h : i ≠ r) :
    (R.setVars r S).vars i = R.vars i := by
  simp [setVars, h]

omit [DecidableEq V] in
lemma setVars_vars_self (R : Rows ι V) (r : ι) (S : Finset V) : (R.setVars r S).vars r = S := by
  simp [setVars]

omit [DecidableEq V] in
lemma setVars_isModel {F : Finset ι} {r : ι} {S : Finset V} {x : V → ZMod 2}
    (hx : R.IsModel F x) (hS : (R.setVars r S).BothValues r x) :
    (R.setVars r S).IsModel F x := by
  intro i hi
  by_cases hir : i = r
  · subst hir; exact hS
  · obtain ⟨u, hu, w, hw, hne⟩ := hx i hi
    exact ⟨u, by rwa [setVars_vars_ne R S hir], w, by rwa [setVars_vars_ne R S hir], hne⟩

/-- Some pair works: in any model the matched literal has an opposite literal,
and in an unmatched row any disagreeing pair works. -/
lemma exists_candPair {own : ι → Option V} {r : ι} {x : V → ZMod 2} (hx : R.BothValues r x)
    (hm : ∀ m, own r = some m → m ∈ R.vars r) :
    ∃ S ∈ R.candPairs own r, (R.setVars r S).BothValues r x := by
  obtain ⟨u, hu, w, hw, hne⟩ := hx
  unfold candPairs
  cases hr : own r with
  | none =>
    have huw : u ≠ w := by rintro rfl; exact hne rfl
    refine ⟨{u, w}, mem_powersetCard.2 ⟨insert_subset hu (singleton_subset_iff.2 hw),
      card_pair huw⟩, u, ?_, w, ?_, hne⟩ <;> simp [setVars_vars_self]
  | some m =>
    have hmr := hm m hr
    -- the literal of `m` disagrees with that of `u` or of `w`
    obtain ⟨z, hz, hzne⟩ : ∃ z ∈ R.vars r, R.lit r m x ≠ R.lit r z x := by
      by_cases h : R.lit r m x = R.lit r u x
      · exact ⟨w, hw, by rwa [h]⟩
      · exact ⟨u, hu, h⟩
    have hzm : z ≠ m := by rintro rfl; exact hzne rfl
    refine ⟨{m, z}, mem_image.2 ⟨z, mem_erase.2 ⟨hzm, hz⟩, rfl⟩, m, ?_, z, ?_, ?_⟩
    · simp [setVars_vars_self]
    · simp [setVars_vars_self]
    · simpa [lit, setVars] using hzne

/-- Models of a family with shortened rows are models of the original family. -/
lemma isModel_of_vars_subset {R' : Rows ι V} {F : Finset ι} {x : V → ZMod 2}
    (hsub : ∀ i ∈ F, R'.vars i ⊆ R.vars i) (hsign : R'.sign = R.sign) (hx : R'.IsModel F x) :
    R.IsModel F x := by
  intro i hi
  obtain ⟨u, hu, w, hw, hne⟩ := hx i hi
  exact ⟨u, hsub i hi hu, w, hsub i hi hw, by simpa [lit, hsign] using hne⟩

/-- The pair equation: a row `{u, w}` has both values iff
`x_u + x_w = s_u + s_w + 1`. -/
lemma bothValues_pair_iff {r : ι} {u w : V} (hrw : R.vars r = {u, w}) (x : V → ZMod 2) :
    R.BothValues r x ↔ x u + x w = R.sign r u + R.sign r w + 1 := by
  have key2 : ∀ a b c d : ZMod 2, a + c ≠ b + d ↔ a + b = c + d + 1 := by decide
  have key3 : ∀ a b c d : ZMod 2, a + c ≠ b + d ↔ b + a = d + c + 1 := by decide
  unfold BothValues lit
  rw [hrw]
  constructor
  · rintro ⟨a, ha, b, hb, hne⟩
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · exact (key2 _ _ _ _).1 hne
    · exact (key3 _ _ _ _).1 hne
    · exact absurd rfl hne
  · intro h
    exact ⟨u, by simp, w, by simp, (key2 _ _ _ _).2 h⟩

end Rows

end Autarkies
