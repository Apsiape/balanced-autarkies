import Autarkies.Reverse
import Autarkies.SelfReduceMain

/-!
# Theorem 4.5: summary and non-vacuity

Theorem 4.5 asserts that four tasks at fixed deficiency bound `k` are equivalent
under deterministic polynomial-time oracle reductions.  We formalize each reduction as a
correctness statement (the time bounds are out of scope):

* `(4) ⇒ (3), (2), (1)`: `Rows.theorem_4_5_from_qm` (file `Recognition.lean`);
* `(1) ⇒ (3)` and `(2) ⇒ (3)`: `Rows.satVia_correct_minimalUnsat`,
  `Rows.satVia_correct_balancedLean` (file `Reverse.lean`);
* `(3) ⇒ (4)`: `Rows.theorem_4_5_from_sat` (file `SelfReduceMain.lean`).

This file checks that the oracle hypotheses of these statements are satisfiable.
-/

namespace Autarkies

open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

namespace Rows

/-- The exact (classical) satisfiability test. -/
noncomputable def exactSat : SatTest ι V :=
  fun R F => @decide (R.Satisfiable F) (Classical.propDecidable _)

lemma exactSat_correct (k : ℤ) : (exactSat : SatTest ι V).CorrectUpTo k := by
  intro R F _; simp [exactSat]

/-- The hypotheses of `theorem_4_5_from_sat` can be met (exact test, maximum matching); as a
consequence every family has a quasi-maximal balanced autarky, so the oracle hypothesis of
`theorem_4_5_from_qm` is satisfiable too. -/
theorem exists_quasiMaximal (R0 : Rows ι V) (F0 : Finset ι) : ∃ α, R0.IsQuasiMaximal F0 α := by
  obtain ⟨own, hown, hmax⟩ :=
    (deletion exactSat R0 F0).1.exists_maxMatching (deletion exactSat R0 F0).2.1
  obtain ⟨⟨x, hx⟩, -, h⟩ :=
    theorem_4_5_from_sat exactSat _ (exactSat_correct _) R0 F0 le_rfl own hown hmax
  exact ⟨_, (h x hx).1⟩

/-- An exact quasi-maximal oracle meets the hypothesis of `theorem_4_5_from_qm`. -/
theorem theorem_4_5_from_qm_exact (R : Rows ι V) (k : ℤ) (F : Finset ι) :
    let qm := fun G => Classical.choose (R.exists_quasiMaximal G)
    (R.maxDef F ≤ k → (R.Satisfiable F ↔ R.untouched F (qm F) = ∅)) ∧
    (R.defi F ≤ k → (R.BalancedLean F ↔
      R.maxDef F = R.defi F ∧ R.support F (qm F) = ∅)) ∧
    (R.defi F ≤ k → (R.MinimalUnsat F ↔ R.maxDef F = R.defi F ∧
      R.untouched F (qm F) ≠ ∅ ∧ ∀ i ∈ F, R.untouched (F.erase i) (qm (F.erase i)) = ∅)) :=
  R.theorem_4_5_from_qm k F _ fun G _ _ => Classical.choose_spec (R.exists_quasiMaximal G)

/-- The exact minimal-unsatisfiability oracle meets the hypothesis of
`satVia_correct_minimalUnsat`. -/
example (R : Rows ι V) (F : Finset ι) :
    R.satVia (fun A => @decide (R.MinimalUnsat A) (Classical.propDecidable _)) F = true ↔
      R.Satisfiable F :=
  R.satVia_correct_minimalUnsat _ F fun A _ _ _ => by simp

/-- The exact balanced-leanness oracle meets the hypothesis of `satVia_correct_balancedLean`. -/
example (R : Rows ι V) (F : Finset ι) :
    R.satVia (fun A => @decide (R.BalancedLean A) (Classical.propDecidable _)) F = true ↔
      R.Satisfiable F :=
  R.satVia_correct_balancedLean _ F fun A _ _ _ => by simp

end Rows

end Autarkies
