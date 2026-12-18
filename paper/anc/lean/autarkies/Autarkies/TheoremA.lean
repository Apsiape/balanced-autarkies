import Autarkies.BlockTest
import Autarkies.Merge
import Autarkies.Deletion

/-!
# Theorem A, assuming Theorem B

* `block_test_faithful`: for every block and **every** point faithful through order `L(2s)` for
  the matrix `D` of the block (such points exist by Theorem B), the block has a model iff `P` is
  nonzero at one of the test points `W_c(p + 𝟙_T)`.
* `theoremA_decision`: for `δ*(F) ≤ k` and no empty row, `F` has a full model iff every block of
  the Lemma 2.2 decomposition (at most `k + 1` surplus rows per block) passes this test.
* `theoremA_support`: the deletion procedure run with this deterministic test returns the
  maximum support (every variable occurring in some balanced autarky) and a balanced autarky
  attaining it, after at most `(|F| + 1)^2` tests, and the output is quasi-maximal.
-/

namespace Autarkies

open Finset MvPolynomial

/-- The matrix `D` of a block (Section 3.2), over `F_2`. -/
noncomputable def Block.Dmat {ι V : Type*} [DecidableEq ι] [DecidableEq V] {R : Rows ι V}
    (β : Block R) : Matrix (Fin β.nw) (Fin β.nw) (ZMod 2) :=
  (β.liftD).map (castZ2 (ZMod 2))

/-- A block passes the deterministic test at the center `p`: some test point gives a nonzero
evaluation of `P`. -/
def Block.PassesAt {ι V : Type*} [DecidableEq ι] [DecidableEq V] {R : Rows ι V} (β : Block R)
    (L : ℕ) {E : Type*} [Field E] [Algebra (ZMod 2) E] (p : Fin β.nw → E) : Prop :=
  ∃ x ∈ β.testPoints L,
    aeval (β.hweightAt (β.choiceFun x.1) (TB.hitPoint p x.2)) (blockPoly (ZMod 2) β) ≠ 0

/-- A block passes the deterministic test: at some center faithful through order `L` (Theorem B
asserts one can be constructed), some test point gives a nonzero evaluation. -/
def Block.Passes {ι V : Type*} [DecidableEq ι] [DecidableEq V] {R : Rows ι V} (β : Block R)
    (L : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E) (_ : Finite E) (p : Fin β.nw → E),
    TB.Faithful β.Dmat L p ∧ β.PassesAt L p

/-- **The block test is exact at every faithful center**, assuming
Theorem B: there is a computable `L` such that for every block, faithful centers through order
`L(2s)` exist, and at every such center the block has a model iff it passes. -/
theorem block_test_faithful (hB : TheoremB) :
    ∃ L : ℕ → ℕ, Computable L ∧
      ∀ {ι V : Type} [DecidableEq ι] [DecidableEq V] (R : Rows ι V) (β : Block R),
        (∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E) (_ : Finite E)
            (p : Fin β.nw → E), TB.Faithful β.Dmat (L (2 * β.surp.card)) p) ∧
        ∀ (E : Type) [Field E] [Algebra (ZMod 2) E] [Finite E] (p : Fin β.nw → E),
          TB.Faithful β.Dmat (L (2 * β.surp.card)) p →
            (β.HasModel ↔ β.PassesAt (L (2 * β.surp.card)) p) := by
  obtain ⟨L, hLc, hL⟩ := hB
  refine ⟨L, hLc, fun {ι V} _ _ R β => ?_⟩
  obtain ⟨hex, hhit⟩ := hL (2 * β.surp.card) (ZMod 2) β.nw β.Dmat
  refine ⟨hex, fun E _ _ _ p hp => ?_⟩
  rw [Block.PassesAt, ← β.exists_testPoint_iff]
  refine ⟨fun hm => ?_, fun ⟨c, _, T, _, hne⟩ => ?_⟩
  · obtain ⟨c, hc, hG⟩ := β.exists_Gc_ne_zero (F := ZMod 2) hm
    obtain ⟨T, hT, hval⟩ := hhit E p hp _ (β.Gc_mem_Vspace c hc) hG
    exact ⟨c, hc, T, hT, by rwa [β.aeval_Gc] at hval⟩
  · by_contra hm
    rw [blockPoly_eq_zero_of_not_hasModel (ZMod 2) β hm, map_zero] at hne
    exact hne rfl

lemma passes_iff (hB : TheoremB) :
    ∃ L : ℕ → ℕ, Computable L ∧
      ∀ {ι V : Type} [DecidableEq ι] [DecidableEq V] (R : Rows ι V) (β : Block R),
        (β.HasModel ↔ β.Passes (L (2 * β.surp.card))) := by
  obtain ⟨L, hLc, hL⟩ := block_test_faithful hB
  refine ⟨L, hLc, fun R β => ⟨fun hm => ?_, fun ⟨E, hE1, hE2, hE3, p, hp, hpass⟩ => ?_⟩⟩
  · obtain ⟨⟨E, hE1, hE2, hE3, p, hp⟩, h⟩ := hL R β
    exact ⟨E, hE1, hE2, hE3, p, hp, (@h E hE1 hE2 hE3 p hp).1 hm⟩
  · have h2 := (hL R β).2
    exact (@h2 E hE1 hE2 hE3 p hp).2 hpass

/-- **Theorem A, decision part**, assuming Theorem B.  For every family with no
empty row and `δ*(F) ≤ k`, the Lemma 2.2 decomposition has at most `k + 1` surplus rows per block,
and `F` has a full NAE model iff every block passes the deterministic hitting-set test.  Each
block test consists of `(∏_{surplus j} binom(|V(j)|, 2)) · ∑_{a ≤ L(2s)} binom(m, a)`
evaluations of `P` (`Block.card_testPoints`), with `s ≤ k + 1`. -/
theorem theoremA_decision (hB : TheoremB) :
    ∃ L : ℕ → ℕ, Computable L ∧
      ∀ {ι V : Type} [DecidableEq ι] [DecidableEq V] (k : ℕ) (R : Rows ι V) (F : Finset ι),
        (∀ i ∈ F, (R.vars i).Nonempty) → R.maxDef F ≤ k →
          ∃ d : BlockDecomp R F, (∀ P (hP : P ∈ d.parts), (d.blk P hP).surp.card ≤ k + 1) ∧
            (R.Satisfiable F ↔
              ∀ P (hP : P ∈ d.parts),
                (d.blk P hP).Passes (L (2 * (d.blk P hP).surp.card))) := by
  obtain ⟨L, hLc, hL⟩ := passes_iff hB
  refine ⟨L, hLc, fun {ι V} _ _ k R F hne hk => ?_⟩
  obtain ⟨d, hd⟩ := lemma_2_2 hne k hk
  refine ⟨d, fun P hP => by have := hd P hP; omega, ?_⟩
  rw [d.assembly]
  exact forall₂_congr fun P hP => hL R (d.blk P hP)

open Classical in
/-- The deterministic satisfiability test of Theorem A: reject families with an empty row;
otherwise run the block hitting-set test on the Lemma 2.2 decomposition. -/
noncomputable def hitTest (L : ℕ → ℕ) (k : ℕ) {ι V : Type} [DecidableEq ι] [DecidableEq V] :
    SatTest ι V := fun R F =>
  if h : (∀ i ∈ F, (R.vars i).Nonempty) ∧ R.maxDef F ≤ k then
    decide (∀ P (hP : P ∈ (Classical.choose (lemma_2_2 h.1 k h.2)).parts),
      ((Classical.choose (lemma_2_2 h.1 k h.2)).blk P hP).Passes
        (L (2 * ((Classical.choose (lemma_2_2 h.1 k h.2)).blk P hP).surp.card)))
  else false

/-- **Theorem A**, assuming Theorem B.  There is a
computable `L` such that, for every `k`, the deterministic hitting-set test `hitTest L k` decides
full NAE satisfiability on all families with `δ*(F) ≤ k`; consequently the deletion procedure run
with it, on any family with `δ*(F) ≤ k`, returns the maximum support `U` (containing the support
of every balanced autarky), a balanced autarky with support exactly `U` (from any model of the
final family, which exists), after at most `(|F| + 1)^2` tests; the output is quasi-maximal. -/
theorem theoremA_support (hB : TheoremB) :
    ∃ L : ℕ → ℕ, Computable L ∧
      ∀ {ι V : Type} [DecidableEq ι] [DecidableEq V] (k : ℕ),
        SatTest.CorrectUpTo (hitTest L k : SatTest ι V) (k : ℤ) ∧
        ∀ (R0 : Rows ι V) (F0 : Finset ι), R0.maxDef F0 ≤ k →
          (deletion (hitTest L k) R0 F0).1.Satisfiable (deletion (hitTest L k) R0 F0).2.1 ∧
          (∀ x, (deletion (hitTest L k) R0 F0).1.IsModel (deletion (hitTest L k) R0 F0).2.1 x →
            R0.IsBalancedAutarky F0 (outputAutarky (deletionSupport (hitTest L k) R0 F0) x) ∧
            R0.support F0 (outputAutarky (deletionSupport (hitTest L k) R0 F0) x) =
              deletionSupport (hitTest L k) R0 F0 ∧
            R0.BalancedLean (F0.filter fun i =>
              ∀ v ∈ R0.vars i,
                outputAutarky (deletionSupport (hitTest L k) R0 F0) x v = none)) ∧
          (∀ β, R0.IsBalancedAutarky F0 β →
            R0.support F0 β ⊆ deletionSupport (hitTest L k) R0 F0) ∧
          delCalls (hitTest L k) (F0.card + 1) R0 F0 ≤ (F0.card + 1) ^ 2 := by
  obtain ⟨L, hLc, hL⟩ := passes_iff hB
  refine ⟨L, hLc, fun {ι V} _ _ k => ?_⟩
  have hcorrect : SatTest.CorrectUpTo (hitTest L k : SatTest ι V) (k : ℤ) := by
    intro R F hk
    unfold hitTest
    by_cases hne : ∀ i ∈ F, (R.vars i).Nonempty
    · have h : (∀ i ∈ F, (R.vars i).Nonempty) ∧ R.maxDef F ≤ k := ⟨hne, hk⟩
      classical
      rw [dif_pos h, decide_eq_true_iff]
      set d := Classical.choose (lemma_2_2 h.1 k h.2)
      rw [d.assembly]
      exact (forall₂_congr fun P hP => hL R (d.blk P hP)).symm
    · have h : ¬ ((∀ i ∈ F, (R.vars i).Nonempty) ∧ R.maxDef F ≤ k) := fun h => hne h.1
      rw [dif_neg h]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨x, hx⟩
      push Not at hne
      obtain ⟨i, hi, hempty⟩ := hne
      obtain ⟨u, hu, _⟩ := hx i hi
      rw [hempty] at hu
      exact notMem_empty u hu
  refine ⟨hcorrect, fun R0 F0 hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := deletion_correct (hitTest L k) k hcorrect R0 F0 hk
  exact ⟨h1, fun x hx => ⟨(h2 x hx).1, (h2 x hx).2,
    deletion_quasiMaximal (hitTest L k) k hcorrect R0 F0 hk x hx⟩, h3,
    deletion_calls_le _ R0 F0⟩

end Autarkies
