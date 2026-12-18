import Autarkies.Block
import Autarkies.LeanFamilies
import Mathlib.Data.Fin.VecNotation

/-!
# Sanity examples (non-vacuity of the main definitions)

* The introductory example: `(a ∨ b ∨ c), (¬a ∨ ¬b ∨ d), (c ∨ e)`; setting
  `a = 0, b = 1` is a balanced autarky touching the first two clauses; it extends to a full model.
* A balanced-lean, minimal unsatisfiable family: `(x ∨ y)` and `(x ∨ ¬y)` as NAE rows.
* Deficiencies and strictness.
* A satisfiable block (`P ≠ 0`) and an unsatisfiable block (`P = 0`), via Lemma 3.1.
-/

namespace Autarkies.Examples

open Finset

/-- The introductory family on `a, b, c, d, e = 0, 1, 2, 3, 4`. -/
def introRows : Rows (Fin 3) (Fin 5) :=
  ⟨![{0, 1, 2}, {0, 1, 3}, {2, 4}], fun i v => if i = 1 ∧ (v = 0 ∨ v = 1) then 1 else 0⟩

/-- `a = 0`, `b = 1`, everything else unassigned. -/
def introAut : Fin 5 → Option (ZMod 2) := ![some 0, some 1, none, none, none]

example : introRows.IsBalancedAutarky univ introAut := by
  unfold Rows.IsBalancedAutarky introRows introAut; decide

example : introRows.support univ introAut = {0, 1} := by
  unfold Rows.support Rows.varsOf introRows introAut; decide

/-- The extension of the introductory example: `c = 0`, `e = 1`, `d` free (here `0`). -/
example : introRows.IsModel univ ![0, 1, 0, 0, 1] := by
  unfold Rows.IsModel Rows.BothValues Rows.lit introRows; decide

example : introRows.maxDef univ = 0 := by
  unfold Rows.maxDef Rows.defi Rows.varsOf introRows; decide

/-- Two NAE rows on `x, y`: `x ≠ y` and `x ≠ ¬y` (i.e. `x = y`). -/
def contraRows : Rows (Fin 2) (Fin 2) :=
  ⟨fun _ => {0, 1}, fun i v => if i = 1 ∧ v = 1 then 1 else 0⟩

example : ¬ contraRows.Satisfiable univ := by
  unfold Rows.Satisfiable Rows.IsModel Rows.BothValues Rows.lit contraRows; decide

example : contraRows.MinimalUnsat univ := by
  unfold Rows.MinimalUnsat Rows.Satisfiable Rows.IsModel Rows.BothValues Rows.lit contraRows
  decide

example : contraRows.BalancedLean univ :=
  Rows.MinimalUnsat.balancedLean _ (by
    unfold Rows.MinimalUnsat Rows.Satisfiable Rows.IsModel Rows.BothValues Rows.lit contraRows
    decide)

/-- Lemma 4.1 on this example: `δ = δ* = 0`. -/
example : contraRows.defi univ = 0 ∧ contraRows.maxDef univ = 0 := by
  unfold Rows.maxDef Rows.defi Rows.varsOf contraRows; decide

example : ¬ contraRows.Strict univ := by
  unfold Rows.Strict Rows.varsOf contraRows; decide

example : introRows.Strict {0, 2} := by
  unfold Rows.Strict Rows.varsOf introRows; decide

/-! ### Blocks -/

/-- The block on `{x, y}` with root `x`, primary row `0` (tree pair `{x, y}`) and surplus row
`1`, for the rows `rows`. -/
def twoBlock (R : Rows (Fin 2) (Fin 2)) (h0 : R.vars 0 = {0, 1}) (h1 : R.vars 1 = {0, 1}) :
    Block R where
  vars := {0, 1}
  root := 0
  root_mem := by decide
  prim := {0}
  surp := {1}
  disj := by decide
  internal := by
    intro i hi
    fin_cases i <;> simp [h0, h1]
  tree := fun _ => {0, 1}
  tree_sub := by intro i hi; simp at hi; subst hi; simp [h0]
  tree_card := by intro i hi; decide
  card_prim := by decide
  forest := by
    intro J hJ hne
    have : J = {0} := by
      rcases hne with ⟨j, hj⟩
      have := hJ hj; simp at this; subst this
      exact (eq_singleton_iff_unique_mem.2 ⟨hj, fun x hx => by simpa using hJ hx⟩)
    subst this; simp [Rows.varsOf]

/-- An unsatisfiable block: `P = 0` (Lemma 3.1). -/
example : blockPoly (ZMod 2) (twoBlock contraRows rfl rfl) = 0 := by
  apply blockPoly_eq_zero_of_not_hasModel
  unfold Block.HasModel Block.rows twoBlock Rows.Satisfiable Rows.IsModel Rows.BothValues
    Rows.lit contraRows
  decide

/-- Two equal positive rows on `x, y`: a satisfiable block. -/
def sameRows : Rows (Fin 2) (Fin 2) := ⟨fun _ => {0, 1}, fun _ _ => 0⟩

/-- A satisfiable block: `P ≠ 0` (Lemma 3.1). -/
example : blockPoly (ZMod 2) (twoBlock sameRows rfl rfl) ≠ 0 := by
  apply blockPoly_ne_zero_of_hasModel
  refine ⟨![0, 1], ?_⟩
  unfold Block.rows twoBlock Rows.IsModel Rows.BothValues Rows.lit sameRows
  decide

end Autarkies.Examples
