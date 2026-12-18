import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Fin.Basic

/-!
# Section 2: signed NAE rows, balanced autarkies, deficiency

Paper: "Deterministic polynomial-time algorithms for balanced autarkies of bounded maximum
deficiency", Section 2 and the introduction.

A family is a finite set `F : Finset ι` of row labels together with row data `R : Rows ι V`
(variable set and signs of every label).  Labels are kept even when rows coincide.
-/

namespace Autarkies

open Finset

/-- Signed not-all-equal rows: row `i` has variable set `vars i`, and the literal
of `v` in row `i` is `x v + sign i v`, where `sign i v = 1` denotes negation. -/
structure Rows (ι V : Type*) where
  /-- the variable set `V(i)` of row `i` -/
  vars : ι → Finset V
  /-- the sign `s_{iv}`; `1` denotes negation -/
  sign : ι → V → ZMod 2

variable {ι V : Type*}

namespace Rows

variable (R : Rows ι V)

/-- The literal value `ℓ_{iv} = x_v + s_{iv}`. -/
def lit (i : ι) (v : V) (x : V → ZMod 2) : ZMod 2 := x v + R.sign i v

/-- Row `i` contains both values under the total assignment `x`. -/
def BothValues (i : ι) (x : V → ZMod 2) : Prop :=
  ∃ u ∈ R.vars i, ∃ v ∈ R.vars i, R.lit i u x ≠ R.lit i v x

/-- A (full NAE) model of the family `F`: it gives both values in every row. -/
def IsModel (F : Finset ι) (x : V → ZMod 2) : Prop := ∀ i ∈ F, R.BothValues i x

/-- The family `F` has a full NAE model. -/
def Satisfiable (F : Finset ι) : Prop := ∃ x, R.IsModel F x

/-- A balanced autarky of `F`: a partial assignment such that every row of `F`
containing an assigned variable already has both a true and a false literal among its assigned
variables. -/
def IsBalancedAutarky (F : Finset ι) (α : V → Option (ZMod 2)) : Prop :=
  ∀ i ∈ F, (∃ v ∈ R.vars i, (α v).isSome) →
    ∃ u ∈ R.vars i, ∃ v ∈ R.vars i, ∃ a b : ZMod 2,
      α u = some a ∧ α v = some b ∧ a + R.sign i u ≠ b + R.sign i v

section DecEq

variable [DecidableEq V]

/-- `V(J)`, the variables occurring in the subfamily `J`. -/
def varsOf (J : Finset ι) : Finset V := J.biUnion R.vars

/-- The support of a partial assignment: the occurring variables assigned a value. -/
def support (F : Finset ι) (α : V → Option (ZMod 2)) : Finset V :=
  (R.varsOf F).filter fun v => (α v).isSome

/-- Balanced-lean: no nonempty balanced autarky on the occurring variables. -/
def BalancedLean (F : Finset ι) : Prop :=
  ∀ α, R.IsBalancedAutarky F α → R.support F α = ∅

/-- The deficiency `δ(J) = |J| - |V(J)|`. -/
def defi (J : Finset ι) : ℤ := (J.card : ℤ) - (R.varsOf J).card

/-- The maximum deficiency `δ*(F) = max_{J ⊆ F} (|J| - |V(J)|)`. -/
def maxDef (F : Finset ι) : ℤ := F.powerset.sup' (powerset_nonempty F) R.defi

/-- Strictness: `|V(J)| ≥ |J| + 1` for every nonempty `J ⊆ F`. -/
def Strict (F : Finset ι) : Prop :=
  ∀ J ⊆ F, J.Nonempty → J.card + 1 ≤ (R.varsOf J).card

/-- `J` can be matched into the variables: an injective choice of one variable per row
(a matching of the incidence bipartite graph covering `J`). -/
def Matchable (J : Finset ι) : Prop :=
  ∃ f : J → V, Function.Injective f ∧ ∀ i : J, f i ∈ R.vars i

open Classical in
/-- `ν`, the maximum matching size of the incidence bipartite graph: the largest
number of rows that can be matched to distinct variables. -/
noncomputable def matchingNumber (F : Finset ι) : ℕ :=
  (F.powerset.filter R.Matchable).sup card

/-- Erase a set `W` of variables from every row. -/
def erase (W : Finset V) : Rows ι V := ⟨fun i => R.vars i \ W, R.sign⟩

@[simp] lemma erase_vars (W : Finset V) (i : ι) : (R.erase W).vars i = R.vars i \ W := rfl
@[simp] lemma erase_sign (W : Finset V) : (R.erase W).sign = R.sign := rfl

lemma mem_varsOf {J : Finset ι} {v : V} : v ∈ R.varsOf J ↔ ∃ i ∈ J, v ∈ R.vars i := by
  simp [varsOf]

lemma varsOf_mono {J J' : Finset ι} (h : J ⊆ J') : R.varsOf J ⊆ R.varsOf J' :=
  biUnion_subset_biUnion_of_subset_left _ h

lemma varsOf_union (J J' : Finset ι) [DecidableEq ι] :
    R.varsOf (J ∪ J') = R.varsOf J ∪ R.varsOf J' := by
  ext v; simp [mem_varsOf, or_and_right, exists_or]

lemma vars_subset_varsOf {J : Finset ι} {i : ι} (hi : i ∈ J) : R.vars i ⊆ R.varsOf J :=
  subset_biUnion_of_mem _ hi

@[simp] lemma varsOf_empty : R.varsOf (∅ : Finset ι) = ∅ := by simp [varsOf]

lemma varsOf_erase (W : Finset V) (J : Finset ι) : (R.erase W).varsOf J = R.varsOf J \ W := by
  ext v; simp [mem_varsOf]; tauto

lemma defi_le_maxDef {F J : Finset ι} (h : J ⊆ F) : R.defi J ≤ R.maxDef F :=
  le_sup' R.defi (mem_powerset.2 h)

lemma maxDef_nonneg (F : Finset ι) : 0 ≤ R.maxDef F := by
  have := R.defi_le_maxDef (empty_subset F); simpa [defi] using this

lemma exists_maxDef (F : Finset ι) : ∃ J ⊆ F, R.defi J = R.maxDef F := by
  obtain ⟨J, hJ, h⟩ := exists_mem_eq_sup' (powerset_nonempty F) R.defi
  exact ⟨J, mem_powerset.1 hJ, h.symm⟩

lemma maxDef_le_iff {F : Finset ι} {k : ℤ} : R.maxDef F ≤ k ↔ ∀ J ⊆ F, R.defi J ≤ k := by
  unfold maxDef; rw [sup'_le_iff]; simp

lemma maxDef_mono {F F' : Finset ι} (h : F ⊆ F') : R.maxDef F ≤ R.maxDef F' :=
  R.maxDef_le_iff.2 fun _ hJ => R.defi_le_maxDef (hJ.trans h)

lemma strict_mono {F F' : Finset ι} (h : F ⊆ F') (hs : R.Strict F') : R.Strict F :=
  fun J hJ hne => hs J (hJ.trans h) hne

end DecEq

lemma satisfiable_mono {F F' : Finset ι} (h : F ⊆ F') (hs : R.Satisfiable F') :
    R.Satisfiable F := by
  obtain ⟨x, hx⟩ := hs; exact ⟨x, fun i hi => hx i (h hi)⟩

end Rows

end Autarkies
