import Autarkies.Block
import Autarkies.Grouping
import Autarkies.LiftAlg
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# From a block polynomial to the span of complementary minors: identity (C)

Sections 3.1-3.3.  Fix a block and one pair `c j` in every surplus row.
Index the non-tree pairs of the primary rows by `Fin m` (the non-tree indices in Section 3.2).
Substitute the *homogenized weights*: weight one on the chosen surplus pairs, and in a primary row
`i` with non-tree pairs `N_i`, weight `∏_{a ∈ N_i} t_a` on the tree pair and
`∏_{a' ∈ N_i \ a} t_{a'}` on the non-tree pair `a`.  These polynomial weights allow zero coordinates.

`Gc_eq_groupedCube`: this polynomial equals the cube sum of the columns of `B(t) = D + diag t`
and `s` surplus factors, where `D = R A` is the matrix of the tree coordinates (Section 3.2).
`Gc_mem_Vspace` (identity (C)): it lies in `𝒱_{2s}(D)`.
-/

namespace Autarkies

open Finset MvPolynomial

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

namespace Block

variable {R : Rows ι V} (β : Block R)

/-- The non-tree pairs of the primary rows (the indices a of Section 3.2). -/
def ntPairs : Finset (ι × Finset V) :=
  β.prim.biUnion fun i => ((pairs R i).erase (β.tree i)).image fun e => (i, e)

lemma mem_ntPairs {p : ι × Finset V} :
    p ∈ β.ntPairs ↔ p.1 ∈ β.prim ∧ p.2 ∈ pairs R p.1 ∧ p.2 ≠ β.tree p.1 := by
  rcases p with ⟨i, e⟩
  simp only [ntPairs, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', e', ⟨hne, he'⟩, rfl, rfl⟩; exact ⟨hi', he', hne⟩
  · rintro ⟨hi, he, hne⟩; exact ⟨i, hi, e, ⟨hne, he⟩, rfl, rfl⟩

/-- The number `m` of non-tree weights. -/
abbrev nw : ℕ := β.ntPairs.card

/-- An enumeration of the non-tree weights. -/
noncomputable def enum : Fin β.nw ≃ β.ntPairs := β.ntPairs.equivFin.symm

/-- The primary row of a non-tree weight. -/
noncomputable def blk (a : Fin β.nw) : ι := (β.enum a).1.1

/-- The pair of a non-tree weight. -/
noncomputable def pr (a : Fin β.nw) : Finset V := (β.enum a).1.2

lemma blk_mem (a : Fin β.nw) : β.blk a ∈ β.prim := (β.mem_ntPairs.1 (β.enum a).2).1
lemma pr_mem (a : Fin β.nw) : β.pr a ∈ pairs R (β.blk a) := (β.mem_ntPairs.1 (β.enum a).2).2.1
lemma pr_ne (a : Fin β.nw) : β.pr a ≠ β.tree (β.blk a) := (β.mem_ntPairs.1 (β.enum a).2).2.2

lemma eq_of_blk_pr {a a' : Fin β.nw} (h1 : β.blk a = β.blk a') (h2 : β.pr a = β.pr a') :
    a = a' := by
  apply β.enum.injective
  apply Subtype.ext
  exact Prod.ext h1 h2

lemma exists_idx {i : ι} {e : Finset V} (hi : i ∈ β.prim) (he : e ∈ pairs R i)
    (hne : e ≠ β.tree i) : ∃ a, β.blk a = i ∧ β.pr a = e := by
  obtain ⟨a, ha⟩ := β.enum.surjective ⟨(i, e), β.mem_ntPairs.2 ⟨hi, he, hne⟩⟩
  exact ⟨a, by simp [blk, ha], by simp [pr, ha]⟩

/-- The non-tree weights of primary row `i`. -/
noncomputable def Nb (i : ι) : Finset (Fin β.nw) := univ.filter fun a => β.blk a = i

lemma mem_Nb {i : ι} {a : Fin β.nw} : a ∈ β.Nb i ↔ β.blk a = i := by simp [Nb]

lemma pr_injOn (i : ι) : Set.InjOn β.pr (β.Nb i) := by
  intro a ha a' ha' h
  exact β.eq_of_blk_pr (by rw [β.mem_Nb.1 ha, β.mem_Nb.1 ha']) h

lemma image_pr_Nb {i : ι} (hi : i ∈ β.prim) :
    (β.Nb i).image β.pr = (pairs R i).erase (β.tree i) := by
  ext e
  simp only [mem_image, mem_erase, mem_Nb]
  constructor
  · rintro ⟨a, rfl, rfl⟩; exact ⟨β.pr_ne a, β.pr_mem a⟩
  · rintro ⟨hne, he⟩
    obtain ⟨a, ha1, ha2⟩ := β.exists_idx hi he hne
    exact ⟨a, ha1, ha2⟩

lemma biUnion_Nb : β.prim.biUnion β.Nb = univ := by
  ext a; simp only [mem_biUnion, mem_univ, iff_true]
  exact ⟨β.blk a, β.blk_mem a, β.mem_Nb.2 rfl⟩

lemma Nb_disjoint : ∀ i ∈ β.prim, ∀ j ∈ β.prim, i ≠ j → Disjoint (β.Nb i) (β.Nb j) := by
  intro i _ j _ hij
  rw [disjoint_left]
  intro a hai haj
  exact hij ((β.mem_Nb.1 hai).symm.trans (β.mem_Nb.1 haj))

lemma pairs_sub_vars {i : ι} (hi : i ∈ β.rows) {e : Finset V} (he : e ∈ pairs R i) :
    e ⊆ β.vars :=
  (mem_powersetCard.1 he).1.trans (β.internal i hi)

lemma tree_mem_pairs {i : ι} (hi : i ∈ β.prim) : β.tree i ∈ pairs R i :=
  mem_powersetCard.2 ⟨β.tree_sub i hi, β.tree_card i hi⟩

/-! ### Tree coordinates -/

lemma pairDis_eq_sum (i : ι) (e : Finset V) (x : V → ZMod 2) :
    pairDis R i e x = ∑ v ∈ e, x v + ∑ v ∈ e, R.sign i v := by
  simp [pairDis, Rows.lit, sum_add_distrib]

/-- Every vector of tree parities is attained by exactly one root-zero assignment of the block
(the tree pairs form a basis). -/
lemma exists_tree_solution (y : ι → ZMod 2) :
    ∃ S ⊆ β.bits, ∀ i ∈ β.prim, pairDis R i (β.tree i) (ind S) = y i := by
  obtain ⟨x, hx⟩ := strict_pairs_solvable β.tree R.sign
    (fun i => y i + ∑ v ∈ β.tree i, R.sign i v) β.prim β.tree_card β.forest
  let x' : V → ZMod 2 := fun v => x v + x β.root
  have hx'r : x' β.root = 0 := zmod2_add_self _
  refine ⟨β.bits.filter fun v => x' v = 1, filter_subset _ _, fun i hi => ?_⟩
  have hsub : β.tree i ⊆ β.vars := β.pairs_sub_vars (β.prim_sub_rows hi) (β.tree_mem_pairs hi)
  rw [pairDis_eq_sum]
  rw [sum_congr rfl fun v hv => β.ind_filter_eq hx'r v (hsub hv)]
  have : ∑ v ∈ β.tree i, x' v = ∑ v ∈ β.tree i, x v := by
    obtain ⟨u, w, huw, hP⟩ := card_eq_two.1 (β.tree_card i hi)
    simp only [x', hP, sum_pair huw]
    have := zmod2_add_self (x β.root)
    linear_combination this
  rw [this, hx i hi, add_assoc, zmod2_add_self, add_zero]

lemma tree_solution_unique {S S' : Finset V} (hS : S ⊆ β.bits) (hS' : S' ⊆ β.bits)
    (h : ∀ i ∈ β.prim, pairDis R i (β.tree i) (ind S) = pairDis R i (β.tree i) (ind S')) :
    S = S' := by
  have hroot : ind S β.root = ind S' β.root := by
    rw [ind_not_mem (fun h => β.root_not_mem_bits (hS h)),
      ind_not_mem (fun h => β.root_not_mem_bits (hS' h))]
  have heq := tree_unique β.tree R.sign β.prim β.vars β.root_mem
    (fun i hi => ⟨β.tree_card i hi,
      β.pairs_sub_vars (β.prim_sub_rows hi) (β.tree_mem_pairs hi)⟩)
    β.forest β.card_prim (ind S) (ind S') hroot (by
      intro i hi
      have := h i hi
      rw [pairDis_eq_sum, pairDis_eq_sum] at this
      exact add_right_cancel this)
  ext v
  constructor
  · intro hv; have := heq v (β.bits_sub_vars (hS hv))
    rw [ind_mem hv] at this; exact ind_eq_one_iff.1 this.symm
  · intro hv; have := heq v (β.bits_sub_vars (hS' hv))
    rw [ind_mem hv] at this; exact ind_eq_one_iff.1 this

/-- The tree parities attached to a point `Z` of the lifted cube: `1 + |N_i| + |Z ∩ N_i|`. -/
noncomputable def target (Z : Finset (Fin β.nw)) (i : ι) : ZMod 2 :=
  1 + ((β.Nb i).card : ZMod 2) + ((Z ∩ β.Nb i).card : ZMod 2)

/-- The root-zero assignment `X(Z)` with the tree parities `target Z`. -/
noncomputable def Xs (Z : Finset (Fin β.nw)) : Finset V :=
  Classical.choose (β.exists_tree_solution (β.target Z))

lemma Xs_sub (Z : Finset (Fin β.nw)) : β.Xs Z ⊆ β.bits :=
  (Classical.choose_spec (β.exists_tree_solution (β.target Z))).1

lemma Xs_spec (Z : Finset (Fin β.nw)) :
    ∀ i ∈ β.prim, pairDis R i (β.tree i) (ind (β.Xs Z)) = β.target Z i :=
  (Classical.choose_spec (β.exists_tree_solution (β.target Z))).2

lemma Xs_unique {Z : Finset (Fin β.nw)} {S : Finset V} (hS : S ⊆ β.bits)
    (h : ∀ i ∈ β.prim, pairDis R i (β.tree i) (ind S) = β.target Z i) : S = β.Xs Z :=
  β.tree_solution_unique hS (β.Xs_sub Z) fun i hi => by rw [h i hi, β.Xs_spec Z i hi]

lemma pairDis_add3 (i : ι) (e : Finset V) (x y z : V → ZMod 2) :
    pairDis R i e (fun v => x v + y v + z v) =
      pairDis R i e x + pairDis R i e y + pairDis R i e z := by
  simp only [pairDis_eq_sum, sum_add_distrib]
  have := zmod2_add_self (∑ v ∈ e, R.sign i v)
  linear_combination -this

/-- `X(Z ∪ {a}) = X(Z) + X({a}) + X(∅)` on the block (the map `Z ↦ X(Z)` is affine). -/
lemma ind_Xs_insert {Z : Finset (Fin β.nw)} {a0 : Fin β.nw} (ha0 : a0 ∉ Z) :
    ∀ v ∈ β.vars, ind (β.Xs (insert a0 Z)) v =
      ind (β.Xs Z) v + ind (β.Xs {a0}) v + ind (β.Xs ∅) v := by
  let w : V → ZMod 2 := fun v => ind (β.Xs Z) v + ind (β.Xs {a0}) v + ind (β.Xs ∅) v
  have hwr : w β.root = 0 := by
    simp only [w]
    rw [ind_not_mem (fun h => β.root_not_mem_bits (β.Xs_sub _ h)),
      ind_not_mem (fun h => β.root_not_mem_bits (β.Xs_sub _ h)),
      ind_not_mem (fun h => β.root_not_mem_bits (β.Xs_sub _ h))]; simp
  have hS := β.ind_filter_eq hwr
  have heq : β.bits.filter (fun v => w v = 1) = β.Xs (insert a0 Z) := by
    apply β.Xs_unique (filter_subset _ _)
    intro i hi
    have hsub : β.tree i ⊆ β.vars :=
      β.pairs_sub_vars (β.prim_sub_rows hi) (β.tree_mem_pairs hi)
    rw [pairDis_congr R i _ (fun v hv => hS v (hsub hv)), pairDis_add3,
      β.Xs_spec Z i hi, β.Xs_spec {a0} i hi, β.Xs_spec ∅ i hi]
    simp only [target, empty_inter, card_empty, Nat.cast_zero, add_zero]
    have hc : (insert a0 Z ∩ β.Nb i).card = (Z ∩ β.Nb i).card + ({a0} ∩ β.Nb i).card := by
      rw [insert_eq, union_inter_distrib_right, card_union_of_disjoint]
      · ring
      · exact disjoint_of_subset_left inter_subset_left
          (disjoint_of_subset_right inter_subset_left (disjoint_singleton_left.2 ha0))
    rw [hc]; push_cast
    have h1 := zmod2_add_self (1 + ((β.Nb i).card : ZMod 2))
    linear_combination h1
  intro v hv
  rw [← heq, hS v hv]

/-- The pair disagreements are affine on the lifted cube: `λ(X(Z)) = λ(X(∅)) + ∑_{a ∈ Z}
(λ(X({a})) + λ(X(∅)))`. -/
lemma pairDis_Xs (i' : ι) (e : Finset V) (he : e ⊆ β.vars) (Z : Finset (Fin β.nw)) :
    pairDis R i' e (ind (β.Xs Z)) = pairDis R i' e (ind (β.Xs ∅)) +
      ∑ a ∈ Z, (pairDis R i' e (ind (β.Xs {a})) + pairDis R i' e (ind (β.Xs ∅))) := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert a0 Z ha0 ih =>
    rw [pairDis_congr R i' e (fun v hv => β.ind_Xs_insert ha0 v (he hv)), pairDis_add3,
      sum_insert ha0, ih]
    ring

end Block

end Autarkies
