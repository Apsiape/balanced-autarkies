import Autarkies.LeanFamilies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The deletion procedure (Section 4.1)

Given a test for full NAE satisfiability that is correct on all families of maximum deficiency
at most `k`, the deletion procedure computes the set of all variables that can occur in a
balanced autarky (the maximum support), together with a balanced autarky attaining it.

In Section 4.1, while the current family is unsatisfiable, shrink a copy by
single-row deletions to a minimal unsatisfiable subfamily `C` (one pass), permanently
exclude `V(C)`, delete `C`, erase `V(C)` from the other rows and ignore newly empty rows.
-/

namespace Autarkies

open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- A satisfiability test: a Boolean answer for every family `(R, F)`. -/
abbrev SatTest (ι V : Type*) := Rows ι V → Finset ι → Bool

/-- The test is correct on every family of maximum deficiency at most `k`. -/
def SatTest.CorrectUpTo (test : SatTest ι V) (k : ℤ) : Prop :=
  ∀ (R : Rows ι V) (F : Finset ι), R.maxDef F ≤ k → (test R F = true ↔ R.Satisfiable F)

/-- One pass of single-row deletions: process the labels in the order of
the list, deleting a row whenever the rest stays unsatisfiable. -/
def shrink (test : SatTest ι V) (R : Rows ι V) : Finset ι → List ι → Finset ι
  | C, [] => C
  | C, i :: l => if test R (C.erase i) then shrink test R C l else shrink test R (C.erase i) l

/-- One round of the deletion procedure: returns the shortened rows, the remaining labels, and
the newly excluded variables `V(C)`. -/
noncomputable def delRound (test : SatTest ι V) (R : Rows ι V) (F : Finset ι) :
    Rows ι V × Finset ι × Finset V :=
  let C := shrink test R F F.toList
  let W := R.varsOf C
  (R.erase W, (F \ C).filter fun i => (R.vars i \ W).Nonempty, W)

/-- The deletion procedure with a fuel parameter; returns the final rows, the final family and
the set of excluded variables. -/
noncomputable def delLoop (test : SatTest ι V) :
    ℕ → Rows ι V → Finset ι → Finset V → Rows ι V × Finset ι × Finset V
  | 0, R, F, X => (R, F, X)
  | n + 1, R, F, X =>
    if test R F then (R, F, X) else
      let r := delRound test R F
      delLoop test n r.1 r.2.1 (X ∪ r.2.2)

/-- The number of calls to the test made by `delLoop`: one initial test per round and one per
trial deletion. -/
noncomputable def delCalls (test : SatTest ι V) : ℕ → Rows ι V → Finset ι → ℕ
  | 0, _, _ => 0
  | n + 1, R, F =>
    if test R F then 1 else
      let r := delRound test R F
      1 + F.card + delCalls test n r.1 r.2.1

/-- The deletion procedure, run with fuel `|F| + 1`. -/
noncomputable def deletion (test : SatTest ι V) (R : Rows ι V) (F : Finset ι) :
    Rows ι V × Finset ι × Finset V :=
  delLoop test (F.card + 1) R F ∅

/-- The output support of the deletion procedure: all occurring variables not excluded. -/
noncomputable def deletionSupport (test : SatTest ι V) (R : Rows ι V) (F : Finset ι) :
    Finset V :=
  R.varsOf F \ (deletion test R F).2.2

/-- The output autarky: the support assigned by a total assignment `x` (a model of the final
family, isolated variables arbitrary). -/
def outputAutarky (U : Finset V) (x : V → ZMod 2) : V → Option (ZMod 2) :=
  fun v => if v ∈ U then some (x v) else none

/-! ### Shrinking -/

lemma shrink_spec (test : SatTest ι V) (R : Rows ι V) (k : ℤ) (htest : test.CorrectUpTo k)
    (F : Finset ι) (hF : R.maxDef F ≤ k) :
    ∀ (l : List ι) (C : Finset ι), C ⊆ F → ¬ R.Satisfiable C →
      shrink test R C l ⊆ C ∧ ¬ R.Satisfiable (shrink test R C l) ∧
        ∀ i ∈ shrink test R C l, i ∈ l → R.Satisfiable ((shrink test R C l).erase i) := by
  intro l
  induction l with
  | nil => intro C _ hC; exact ⟨subset_rfl, hC, fun _ _ h => by simp at h⟩
  | cons j l ih =>
    intro C hCF hC
    have hq : R.maxDef (C.erase j) ≤ k :=
      (R.maxDef_mono ((erase_subset _ _).trans hCF)).trans hF
    by_cases hj : test R (C.erase j) = true
    · have hsat := (htest R _ hq).1 hj
      simp only [shrink, hj, ite_true]
      obtain ⟨h1, h2, h3⟩ := ih C hCF hC
      refine ⟨h1, h2, fun i hi hil => ?_⟩
      rcases List.mem_cons.1 hil with rfl | hil
      · exact R.satisfiable_mono (erase_subset_erase _ h1) hsat
      · exact h3 i hi hil
    · have hunsat : ¬ R.Satisfiable (C.erase j) := fun h => hj ((htest R _ hq).2 h)
      simp only [shrink, hj]
      obtain ⟨h1, h2, h3⟩ := ih (C.erase j) ((erase_subset _ _).trans hCF) hunsat
      refine ⟨h1.trans (erase_subset _ _), h2, fun i hi hil => ?_⟩
      rcases List.mem_cons.1 hil with rfl | hil
      · exact absurd (h1 hi) (notMem_erase _ _)
      · exact h3 i hi hil

/-- The shrinking pass returns a minimal unsatisfiable subfamily. -/
lemma shrink_minimalUnsat (test : SatTest ι V) (R : Rows ι V) (k : ℤ)
    (htest : test.CorrectUpTo k) (F : Finset ι) (hF : R.maxDef F ≤ k)
    (hunsat : ¬ R.Satisfiable F) :
    shrink test R F F.toList ⊆ F ∧ R.MinimalUnsat (shrink test R F F.toList) := by
  obtain ⟨h1, h2, h3⟩ := shrink_spec test R k htest F hF F.toList F subset_rfl hunsat
  exact ⟨h1, h2, fun i hi => h3 i hi (mem_toList.2 (h1 hi))⟩

/-! ### One round -/

/-- Erasing the variables of a minimal unsatisfiable subfamily does not increase the maximum
deficiency: `δ_new(J) = δ(C ∪ J) - δ(C) ≤ k` by Lemma 4.1. -/
lemma maxDef_erase_le {R : Rows ι V} {F C F' : Finset ι} (hCF : C ⊆ F)
    (hC : R.MinimalUnsat C) (hF' : F' ⊆ F \ C) :
    (R.erase (R.varsOf C)).maxDef F' ≤ R.maxDef F := by
  rw [Rows.maxDef_le_iff]
  intro J hJ
  have hJC : Disjoint J C := disjoint_of_subset_left (hJ.trans hF') disjoint_sdiff_self_left
  have h1 := R.defi_le_maxDef (union_subset ((hJ.trans hF').trans sdiff_subset) hCF)
  have h2 := hC.defi_nonneg R
  have hu : R.varsOf (J ∪ C) = R.varsOf C ∪ R.varsOf J := by rw [R.varsOf_union, union_comm]
  have hc : (R.varsOf J \ R.varsOf C).card + (R.varsOf C).card =
      (R.varsOf C ∪ R.varsOf J).card := by rw [union_comm, card_sdiff_add_card]
  simp only [Rows.defi, Rows.varsOf_erase, hu, card_union_of_disjoint hJC] at h1 h2 ⊢
  push_cast at h1
  omega

/-- Balanced autarkies avoiding `W` survive erasure of `W` (Section 4.1). -/
lemma isBalancedAutarky_erase {R : Rows ι V} {F F' : Finset ι} {W : Finset V}
    {β : V → Option (ZMod 2)} (hβ : R.IsBalancedAutarky F β) (hW : ∀ v ∈ W, β v = none)
    (hF' : F' ⊆ F) : (R.erase W).IsBalancedAutarky F' β := by
  intro i hi ⟨v, hv, hvs⟩
  rw [Rows.erase_vars, mem_sdiff] at hv
  obtain ⟨u, hu, w, hw, a, b, ha, hb, hne⟩ := hβ i (hF' hi) ⟨v, hv.1, hvs⟩
  have hu' : u ∉ W := fun h => by simp [hW u h] at ha
  have hw' : w ∉ W := fun h => by simp [hW w h] at hb
  exact ⟨u, by simp [hu, hu'], w, by simp [hw, hw'], a, b, ha, hb, hne⟩

/-! ### The loop invariant -/

/-- Invariant of the deletion procedure, relative to the original family `(R0, F0)`. -/
structure DelInv (R0 : Rows ι V) (F0 : Finset ι) (k : ℤ) (R : Rows ι V) (F : Finset ι)
    (X : Finset V) : Prop where
  maxDef_le : R.maxDef F ≤ k
  vars_eq : ∀ i, R.vars i = R0.vars i \ X
  sign_eq : R.sign = R0.sign
  sub : F ⊆ F0
  dropped : ∀ i ∈ F0, i ∉ F → R0.vars i ⊆ X
  X_sub : X ⊆ R0.varsOf F0
  ba : ∀ β, R0.IsBalancedAutarky F0 β → R.IsBalancedAutarky F β ∧ ∀ v ∈ X, β v = none

lemma delInv_init (R0 : Rows ι V) (F0 : Finset ι) (k : ℤ) (hk : R0.maxDef F0 ≤ k) :
    DelInv R0 F0 k R0 F0 ∅ :=
  ⟨hk, fun i => by simp, rfl, subset_rfl, fun i hi h => absurd hi h, by simp,
    fun β hβ => ⟨hβ, by simp⟩⟩

lemma delInv_step (test : SatTest ι V) (k : ℤ) (htest : test.CorrectUpTo k)
    {R0 : Rows ι V} {F0 : Finset ι} {R : Rows ι V} {F : Finset ι} {X : Finset V}
    (h : DelInv R0 F0 k R F X) (hf : test R F = false) :
    DelInv R0 F0 k (delRound test R F).1 (delRound test R F).2.1 (X ∪ (delRound test R F).2.2) ∧
      (delRound test R F).2.1.card < F.card := by
  have hunsat : ¬ R.Satisfiable F := fun hs => by
    rw [(htest R F h.maxDef_le).2 hs] at hf; exact Bool.noConfusion hf
  obtain ⟨hCF, hC⟩ := shrink_minimalUnsat test R k htest F h.maxDef_le hunsat
  set C := shrink test R F F.toList with hCdef
  have hF'sub : (F \ C).filter (fun i => (R.vars i \ R.varsOf C).Nonempty) ⊆ F \ C :=
    filter_subset _ _
  have hCne : C.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    exact hC.1 (hne ▸ ⟨0, fun i hi => by simp at hi⟩)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (maxDef_erase_le hCF hC hF'sub).trans h.maxDef_le
  · intro i; simp [delRound, h.vars_eq, sdiff_sdiff_left, ← hCdef]
  · simp [delRound, h.sign_eq]
  · exact (hF'sub.trans sdiff_subset).trans h.sub
  · intro i hi0 hi
    simp only [delRound, ← hCdef] at hi ⊢
    by_cases hiF : i ∈ F
    · intro v hv
      by_cases hvX : v ∈ X
      · exact mem_union_left _ hvX
      · have hvR : v ∈ R.vars i := by rw [h.vars_eq]; exact mem_sdiff.2 ⟨hv, hvX⟩
        refine mem_union_right _ ?_
        by_cases hiC : i ∈ C
        · exact R.vars_subset_varsOf hiC hvR
        · by_contra hvW
          exact hi (mem_filter.2 ⟨mem_sdiff.2 ⟨hiF, hiC⟩, ⟨v, mem_sdiff.2 ⟨hvR, hvW⟩⟩⟩)
    · exact (h.dropped i hi0 hiF).trans subset_union_left
  · refine union_subset h.X_sub ?_
    simp only [delRound, ← hCdef]
    intro v hv
    obtain ⟨i, hi, hvi⟩ := (R.mem_varsOf).1 hv
    rw [h.vars_eq] at hvi
    exact (R0.mem_varsOf).2 ⟨i, h.sub (hCF hi), (mem_sdiff.1 hvi).1⟩
  · intro β hβ
    obtain ⟨hβR, hβX⟩ := h.ba β hβ
    have hW : ∀ v ∈ R.varsOf C, β v = none :=
      (hC.balancedLean R).untouched R hCF hβR
    refine ⟨isBalancedAutarky_erase hβR hW (hF'sub.trans sdiff_subset), fun v hv => ?_⟩
    rcases mem_union.1 hv with hv | hv
    · exact hβX v hv
    · exact hW v (by simpa [delRound, ← hCdef] using hv)
  · simp only [delRound, ← hCdef]
    refine card_lt_card ⟨hF'sub.trans sdiff_subset, fun hsub => ?_⟩
    obtain ⟨i, hi⟩ := hCne
    exact (mem_sdiff.1 (hF'sub (hsub (hCF hi)))).2 hi

lemma delLoop_spec (test : SatTest ι V) (k : ℤ) (htest : test.CorrectUpTo k)
    {R0 : Rows ι V} {F0 : Finset ι} :
    ∀ (n : ℕ) (R : Rows ι V) (F : Finset ι) (X : Finset V), DelInv R0 F0 k R F X →
      F.card < n →
      DelInv R0 F0 k (delLoop test n R F X).1 (delLoop test n R F X).2.1
        (delLoop test n R F X).2.2 ∧
      test (delLoop test n R F X).1 (delLoop test n R F X).2.1 = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro R F X hinv hn
    by_cases ht : test R F = true
    · simp only [delLoop, ht, ite_true]; exact ⟨hinv, trivial⟩
    · have hf : test R F = false := by simpa using ht
      obtain ⟨hinv', hlt⟩ := delInv_step test k htest hinv hf
      simp only [delLoop, hf]
      exact ih _ _ _ hinv' (by omega)

/-- **Correctness of the deletion procedure** (proof of Theorem A from a correct satisfiability
test).  Assume the test is correct on all families of maximum deficiency at most
`k`, and `δ*(F0) ≤ k`.  Let `U = V(F0) \ X` be the output support.  Then
1. the final family is satisfiable (so a full model `x` of it exists);
2. for every model `x` of the final family, the output partial assignment (assigning `x` on
   `U`) is a balanced autarky of `F0` with support exactly `U`;
3. every balanced autarky of `F0` has support contained in `U` (so `U` is the maximum support,
   the union of all supports). -/
theorem deletion_correct (test : SatTest ι V) (k : ℤ) (htest : test.CorrectUpTo k)
    (R0 : Rows ι V) (F0 : Finset ι) (hk : R0.maxDef F0 ≤ k) :
    (deletion test R0 F0).1.Satisfiable (deletion test R0 F0).2.1 ∧
    (∀ x, (deletion test R0 F0).1.IsModel (deletion test R0 F0).2.1 x →
      R0.IsBalancedAutarky F0 (outputAutarky (deletionSupport test R0 F0) x) ∧
      R0.support F0 (outputAutarky (deletionSupport test R0 F0) x) =
        deletionSupport test R0 F0) ∧
    (∀ β, R0.IsBalancedAutarky F0 β → R0.support F0 β ⊆ deletionSupport test R0 F0) := by
  obtain ⟨hinv, hfin⟩ := delLoop_spec test k htest (F0.card + 1) R0 F0 ∅
    (delInv_init R0 F0 k hk) (by omega)
  set out := delLoop test (F0.card + 1) R0 F0 ∅ with hout
  have hdel : deletion test R0 F0 = out := rfl
  have hU : deletionSupport test R0 F0 = R0.varsOf F0 \ out.2.2 := rfl
  rw [hdel, hU]
  refine ⟨(htest _ _ hinv.maxDef_le).1 hfin, fun x hx => ⟨?_, ?_⟩, fun β hβ => ?_⟩
  · intro i hi _
    by_cases hiF : i ∈ out.2.1
    · obtain ⟨u, hu, w, hw, hne⟩ := hx i hiF
      rw [hinv.vars_eq] at hu hw
      have huU : u ∈ R0.varsOf F0 \ out.2.2 :=
        mem_sdiff.2 ⟨R0.vars_subset_varsOf hi (mem_sdiff.1 hu).1, (mem_sdiff.1 hu).2⟩
      have hwU : w ∈ R0.varsOf F0 \ out.2.2 :=
        mem_sdiff.2 ⟨R0.vars_subset_varsOf hi (mem_sdiff.1 hw).1, (mem_sdiff.1 hw).2⟩
      refine ⟨u, (mem_sdiff.1 hu).1, w, (mem_sdiff.1 hw).1, x u, x w,
        by simp [outputAutarky, huU], by simp [outputAutarky, hwU], ?_⟩
      simpa [Rows.lit, hinv.sign_eq] using hne
    · rename_i ht
      exfalso
      obtain ⟨v, hv, hvs⟩ := ht
      have hvX := hinv.dropped i hi hiF hv
      simp [outputAutarky, hvX] at hvs
  · ext v
    unfold Rows.support
    rw [mem_filter]
    constructor
    · rintro ⟨hv, hs⟩; by_contra h; simp [outputAutarky, h] at hs
    · intro h; exact ⟨(mem_sdiff.1 h).1, by simp [outputAutarky, h]⟩
  · intro v hv
    simp only [Rows.support, mem_filter] at hv
    refine mem_sdiff.2 ⟨hv.1, fun hvX => ?_⟩
    have := (hinv.ba β hβ).2 v hvX
    simp [this] at hv

/-- **Quasi-maximality**: deleting the rows touched by the output autarky
leaves a balanced-lean family. -/
theorem deletion_quasiMaximal (test : SatTest ι V) (k : ℤ) (htest : test.CorrectUpTo k)
    (R0 : Rows ι V) (F0 : Finset ι) (hk : R0.maxDef F0 ≤ k) (x : V → ZMod 2)
    (hx : (deletion test R0 F0).1.IsModel (deletion test R0 F0).2.1 x) :
    R0.BalancedLean (F0.filter fun i =>
      ∀ v ∈ R0.vars i, outputAutarky (deletionSupport test R0 F0) x v = none) := by
  obtain ⟨_, h2, h3⟩ := deletion_correct test k htest R0 F0 hk
  obtain ⟨hα, hsupp⟩ := h2 x hx
  set U := deletionSupport test R0 F0
  set α := outputAutarky U x
  intro β hβ
  by_contra hne
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 hne
  simp only [Rows.support, mem_filter] at hv
  -- append `β` to `α`
  let γ : V → Option (ZMod 2) := fun w => if (α w).isSome then α w else β w
  have hγ : R0.IsBalancedAutarky F0 γ := by
    intro i hi ht
    by_cases hut : ∀ w ∈ R0.vars i, α w = none
    · obtain ⟨u, hu, w, hw, a, b, ha, hb, hne⟩ :=
        hβ i (mem_filter.2 ⟨hi, hut⟩) (by
          obtain ⟨w, hw, hws⟩ := ht
          refine ⟨w, hw, ?_⟩
          simpa [γ, hut w hw] using hws)
      exact ⟨u, hu, w, hw, a, b, by simp [γ, hut u hu, ha], by simp [γ, hut w hw, hb], hne⟩
    · push Not at hut
      obtain ⟨w, hw, hws⟩ := hut
      obtain ⟨u, hu, w', hw', a, b, ha, hb, hne⟩ :=
        hα i hi ⟨w, hw, by simpa [Option.isSome_iff_ne_none] using hws⟩
      exact ⟨u, hu, w', hw', a, b, by simp [γ, ha], by simp [γ, hb], hne⟩
  -- `v` is assigned by `γ` but lies outside `U`
  obtain ⟨i, hi, hvi⟩ := (R0.mem_varsOf).1 hv.1
  have hiF := (mem_filter.1 hi)
  have hvU : v ∉ U := by
    intro hvU; have := hiF.2 v hvi; simp [α, outputAutarky, hvU] at this
  have hvs : v ∈ R0.support F0 γ := by
    refine mem_filter.2 ⟨R0.vars_subset_varsOf hiF.1 hvi, ?_⟩
    have : α v = none := hiF.2 v hvi
    simpa [γ, this] using hv.2
  exact hvU (h3 γ hγ hvs)

/-! ### Counting the calls -/

lemma delRound_card_le (test : SatTest ι V) (R : Rows ι V) (F : Finset ι) :
    (delRound test R F).2.1.card ≤ F.card :=
  card_le_card ((filter_subset _ _).trans sdiff_subset)

lemma delCalls_le (test : SatTest ι V) :
    ∀ (n : ℕ) (R : Rows ι V) (F : Finset ι), delCalls test n R F ≤ n * (F.card + 1) := by
  intro n
  induction n with
  | zero => intro R F; simp [delCalls]
  | succ n ih =>
    intro R F
    by_cases ht : test R F = true
    · simp only [delCalls, ht, ite_true]; nlinarith
    · simp only [delCalls, ht]
      have h1 := ih (delRound test R F).1 (delRound test R F).2.1
      have h2 := delRound_card_le test R F
      have h3 : n * ((delRound test R F).2.1.card + 1) ≤ n * (F.card + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [Bool.false_eq_true, ite_false]
      nlinarith

/-- **Call count**: the deletion procedure makes at most `(|F| + 1)^2`
calls to the test; in particular at most `(m + 2)^2` for `m = |F|` (the cap `B` of
Theorem 4.3). -/
theorem deletion_calls_le (test : SatTest ι V) (R : Rows ι V) (F : Finset ι) :
    delCalls test (F.card + 1) R F ≤ (F.card + 1) ^ 2 := by
  have := delCalls_le test (F.card + 1) R F; nlinarith

end Autarkies
