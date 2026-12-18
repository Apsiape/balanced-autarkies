import Autarkies.Strict
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Choose

/-!
# Section 3: blocks and the characteristic-two polynomial `P`

A block (as delivered by Lemma 2.2) has `r + 1` variables, `r`
designated primary rows whose designated pairs form a spanning tree on the block, and some
surplus rows; all its rows are internal.  The polynomial is
`P(w) = ∑_{x ∈ F_2^r} ∏_i h_i(x)` with `h_i(x) = ∑_{{u,v} ⊆ V(i)} w_{i,uv} (ℓ_{iu} + ℓ_{iv})`,
where the root bit is fixed to zero.  We index the cube `F_2^r` by the subsets `S` of the
non-root variables (the variables set to one).
-/

namespace Autarkies

open Finset MvPolynomial

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- A block of a signed family (Lemma 2.2; Section 3).  The designated
pairs `tree i` of the `r = |prim|` primary rows form a spanning tree on the `r + 1` block
variables: `r` edges forming a forest (every nonempty set of edges spans more vertices than it
has edges) on `r + 1` vertices. -/
structure Block (R : Rows ι V) where
  /-- the variables of the block -/
  vars : Finset V
  /-- the root variable, whose bit is fixed to zero -/
  root : V
  root_mem : root ∈ vars
  /-- the primary rows -/
  prim : Finset ι
  /-- the surplus rows -/
  surp : Finset ι
  disj : Disjoint prim surp
  /-- all rows of the block are internal -/
  internal : ∀ i ∈ prim ∪ surp, R.vars i ⊆ vars
  /-- the designated pair of each primary row -/
  tree : ι → Finset V
  tree_sub : ∀ i ∈ prim, tree i ⊆ R.vars i
  tree_card : ∀ i ∈ prim, (tree i).card = 2
  card_prim : prim.card + 1 = vars.card
  forest : (⟨tree, R.sign⟩ : Rows ι V).Strict prim

namespace Block

variable {R : Rows ι V} (β : Block R)

/-- All rows of the block. -/
def rows : Finset ι := β.prim ∪ β.surp

/-- The non-root variables: the `r` bits. -/
def bits : Finset V := β.vars.erase β.root

/-- The block has a (full NAE) model. -/
def HasModel : Prop := R.Satisfiable β.rows

end Block

/-- The assignment with exactly the variables of `S` set to one. -/
def ind (S : Finset V) : V → ZMod 2 := fun v => if v ∈ S then 1 else 0

/-- The disagreement `ℓ_{iu} + ℓ_{iv}` of the pair `e = {u, v}` of row `i`. -/
def pairDis (R : Rows ι V) (i : ι) (e : Finset V) (x : V → ZMod 2) : ZMod 2 :=
  ∑ v ∈ e, R.lit i v x

/-- The pairs of variables of row `i`. -/
def pairs (R : Rows ι V) (i : ι) : Finset (Finset V) := (R.vars i).powersetCard 2

variable (K : Type*) [CommRing K] [CharP K 2]

/-- The cast `F_2 → K` for a ring of characteristic two. -/
def castZ2 : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K

/-- The affine factor `h_i(x) = ∑_{{u,v} ⊆ V(i)} w_{i,uv} (ℓ_{iu} + ℓ_{iv})`, a
polynomial in the pair weights `w_{(i, e)}`. -/
noncomputable def hfac (R : Rows ι V) (i : ι) (x : V → ZMod 2) :
    MvPolynomial (ι × Finset V) K :=
  ∑ e ∈ pairs R i, X (i, e) * C (castZ2 K (pairDis R i e x))

/-- The block polynomial `P(w) = ∑_{x ∈ F_2^r} ∏_i h_i(x)`, the root bit fixed to
zero. -/
noncomputable def blockPoly {R : Rows ι V} (β : Block R) : MvPolynomial (ι × Finset V) K :=
  ∑ S ∈ β.bits.powerset, ∏ i ∈ β.rows, hfac K R i (ind S)

section lemmas

variable {K}

@[simp] lemma castZ2_zero : castZ2 K 0 = 0 := map_zero _
@[simp] lemma castZ2_one : castZ2 K 1 = 1 := map_one _

lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

lemma zmod2_add_self (b : ZMod 2) : b + b = 0 := by fin_cases b <;> decide

lemma ind_mem {S : Finset V} {v : V} (h : v ∈ S) : ind S v = 1 := by simp [ind, h]
lemma ind_not_mem {S : Finset V} {v : V} (h : v ∉ S) : ind S v = 0 := by simp [ind, h]

lemma pairDis_pair (R : Rows ι V) (i : ι) {u v : V} (huv : u ≠ v) (x : V → ZMod 2) :
    pairDis R i {u, v} x = R.lit i u x + R.lit i v x := by
  simp [pairDis, sum_pair huv]

lemma pairDis_eq_zero_of_not_both (R : Rows ι V) (i : ι) (x : V → ZMod 2)
    (h : ¬ R.BothValues i x) {e : Finset V} (he : e ∈ pairs R i) : pairDis R i e x = 0 := by
  rw [pairs, mem_powersetCard] at he
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 he.2
  rw [pairDis_pair R i huv]
  have : R.lit i u x = R.lit i v x := by
    by_contra hne
    exact h ⟨u, he.1 (by simp), v, he.1 (by simp), hne⟩
  rw [this, zmod2_add_self]

lemma pairDis_eq_one_of_ne (R : Rows ι V) (i : ι) {u v : V} (x : V → ZMod 2)
    (h : R.lit i u x ≠ R.lit i v x) : pairDis R i {u, v} x = 1 := by
  have huv : u ≠ v := fun h' => h (h' ▸ rfl)
  rw [pairDis_pair R i huv]
  revert h; generalize R.lit i u x = a; generalize R.lit i v x = b
  revert a b; decide

lemma hfac_eq_zero_of_not_both (R : Rows ι V) (i : ι) (x : V → ZMod 2)
    (h : ¬ R.BothValues i x) : hfac K R i x = 0 := by
  unfold hfac
  refine sum_eq_zero fun e he => ?_
  rw [pairDis_eq_zero_of_not_both R i x h he]; simp

/-- Values in `F_2`: a product is one exactly when every factor is one. -/
lemma prod_zmod2_eq (s : Finset ι) (b : ι → ZMod 2) :
    ∏ i ∈ s, b i = if ∀ i ∈ s, b i = 1 then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one h
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    have : b i = 0 := by rcases zmod2_cases (b i) with h0 | h1; exact h0; exact absurd h1 hne
    exact prod_eq_zero hi this

/-- The literal values are unchanged by adding the same constant to all bits up to a common
shift: complementation preserves every NAE row. -/
lemma bothValues_add_const (R : Rows ι V) (i : ι) (x : V → ZMod 2) (c : ZMod 2) :
    R.BothValues i (fun v => x v + c) ↔ R.BothValues i x := by
  unfold Rows.BothValues Rows.lit
  simp only [add_right_comm _ c, ne_eq, add_left_inj]

end lemmas

namespace Block

variable {K} {R : Rows ι V} (β : Block R)

lemma prim_sub_rows : β.prim ⊆ β.rows := subset_union_left
lemma surp_sub_rows : β.surp ⊆ β.rows := subset_union_right

lemma root_not_mem_bits : β.root ∉ β.bits := notMem_erase _ _

lemma bits_sub_vars : β.bits ⊆ β.vars := erase_subset _ _

/-- The primary rows are strict, because the tree pairs are. -/
lemma prim_strict : R.Strict β.prim := by
  intro J hJ hne
  have h := β.forest J hJ hne
  refine h.trans (card_le_card ?_)
  intro v hv
  obtain ⟨i, hi, hvi⟩ := ((⟨β.tree, R.sign⟩ : Rows ι V).mem_varsOf).1 hv
  exact (R.mem_varsOf).2 ⟨i, hi, β.tree_sub i (hJ hi) hvi⟩

/-- `ind S` agrees with a root-zero assignment `x` on the block, for `S` the bits where `x`
is one. -/
lemma ind_filter_eq {x : V → ZMod 2} (hx : x β.root = 0) :
    ∀ v ∈ β.vars, ind (β.bits.filter fun v => x v = 1) v = x v := by
  intro v hv
  by_cases hvr : v = β.root
  · subst hvr; rw [ind_not_mem (fun h => β.root_not_mem_bits (mem_filter.1 h).1), hx]
  · have hvb : v ∈ β.bits := mem_erase.2 ⟨hvr, hv⟩
    by_cases h1 : x v = 1
    · simp [ind, hvb, h1]
    · rcases zmod2_cases (x v) with h0 | h0
      · simp [ind, h0]
      · exact absurd h0 h1

end Block

/-- **Lemma 3.1**, the easy direction: with no model every summand has a zero
factor, so `P = 0`. -/
theorem blockPoly_eq_zero_of_not_hasModel {R : Rows ι V} (β : Block R) (h : ¬ β.HasModel) :
    blockPoly K β = 0 := by
  unfold blockPoly
  refine sum_eq_zero fun S _ => ?_
  have : ¬ R.IsModel β.rows (ind S) := fun hm => h ⟨_, hm⟩
  unfold Rows.IsModel at this
  push Not at this
  obtain ⟨i, hi, hni⟩ := this
  exact prod_eq_zero hi (hfac_eq_zero_of_not_both R i (ind S) hni)

lemma pairDis_congr (R : Rows ι V) (i : ι) (e : Finset V) {y z : V → ZMod 2}
    (h : ∀ v ∈ e, y v = z v) : pairDis R i e y = pairDis R i e z :=
  sum_congr rfl fun v hv => by simp [Rows.lit, h v hv]

lemma ind_eq_one_iff {S : Finset V} {v : V} : ind S v = 1 ↔ v ∈ S := by
  by_cases h : v ∈ S <;> simp [ind, h]

lemma eval_hfac {R : Rows ι V} (w : ι × Finset V → K) (i : ι) (x : V → ZMod 2) :
    eval w (hfac K R i x) = ∑ e ∈ pairs R i, w (i, e) * castZ2 K (pairDis R i e x) := by
  simp [hfac, map_sum]

/-- The core of Lemma 3.1: if the block has a model, there is a choice of one
pair per row (a spanning tree of disagreeing pairs on the primary rows, by Lemma 2.1 in the
complete-graph case, and one disagreeing pair in every surplus row) obeyed by exactly one
root-zero assignment. -/
theorem exists_good_choice {R : Rows ι V} (β : Block R) (h : β.HasModel) :
    ∃ ch : ι → Finset V, (∀ i ∈ β.rows, ch i ∈ pairs R i) ∧
      ∑ S ∈ β.bits.powerset, ∏ i ∈ β.rows, pairDis R i (ch i) (ind S) = 1 := by
  obtain ⟨x0, hx0⟩ := h
  -- normalise the root bit to zero (complementation preserves every row)
  set x : V → ZMod 2 := fun v => x0 v + x0 β.root with hxdef
  have hxroot : x β.root = 0 := zmod2_add_self _
  have hx : R.IsModel β.rows x := fun i hi => (bothValues_add_const R i x0 _).2 (hx0 i hi)
  -- a spanning tree of disagreeing pairs on the primary rows
  obtain ⟨Pp, hPp, hPps⟩ := R.exists_disagreeing_pairs β.prim_strict
    (fun i hi => hx i (β.prim_sub_rows hi))
  -- one disagreeing pair in every row
  have hpair : ∀ i ∈ β.rows, ∃ e ∈ pairs R i, pairDis R i e x = 1 := by
    intro i hi
    obtain ⟨u, hu, v, hv, hne⟩ := hx i hi
    have huv : u ≠ v := fun h' => hne (h' ▸ rfl)
    refine ⟨{u, v}, ?_, pairDis_eq_one_of_ne R i x hne⟩
    rw [pairs, mem_powersetCard]
    exact ⟨insert_subset hu (singleton_subset_iff.2 hv), card_pair huv⟩
  choose! es hes using hpair
  let ch : ι → Finset V := fun i => if i ∈ β.prim then Pp i else es i
  have hch : ∀ i ∈ β.rows, ch i ∈ pairs R i ∧ pairDis R i (ch i) x = 1 := by
    intro i hi
    by_cases hip : i ∈ β.prim
    · simp only [ch, hip, ite_true]
      obtain ⟨hsub, hcard, u, hu, v, hv, hne⟩ := hPp i hip
      have huv : u ≠ v := fun h' => hne (h' ▸ rfl)
      have hPi : Pp i = {u, v} := (eq_of_subset_of_card_le
        (insert_subset hu (singleton_subset_iff.2 hv)) (by rw [hcard, card_pair huv])).symm
      refine ⟨by rw [pairs, mem_powersetCard]; exact ⟨hsub, hcard⟩, ?_⟩
      rw [hPi]; exact pairDis_eq_one_of_ne R i x hne
    · simp only [ch, hip, ite_false]; exact hes i hi
  -- exactly one assignment obeys all chosen disagreements
  set S0 := β.bits.filter fun v => x v = 1
  have hS0 : ∀ v ∈ β.vars, ind S0 v = x v := β.ind_filter_eq hxroot
  have hgood : (β.bits.powerset.filter fun S => ∀ i ∈ β.rows, pairDis R i (ch i) (ind S) = 1)
      = {S0} := by
    apply eq_singleton_iff_unique_mem.2
    constructor
    · refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), fun i hi => ?_⟩
      have hsub : ch i ⊆ β.vars :=
        (mem_powersetCard.1 (hch i hi).1).1.trans (β.internal i hi)
      rw [pairDis_congr R i (ch i) (fun v hv => hS0 v (hsub hv))]
      exact (hch i hi).2
    · intro S hS
      obtain ⟨hSb, hSg⟩ := mem_filter.1 hS
      rw [mem_powerset] at hSb
      have hroot : ind S β.root = ind S0 β.root := by
        rw [ind_not_mem (fun h => β.root_not_mem_bits (hSb h)),
          ind_not_mem (fun h => β.root_not_mem_bits ((filter_subset _ _) h))]
      have heq := tree_unique Pp R.sign β.prim β.vars β.root_mem
        (fun i hi => ⟨(hPp i hi).2.1, (hPp i hi).1.trans (β.internal i (β.prim_sub_rows hi))⟩)
        hPps β.card_prim (ind S) (ind S0) hroot (by
          intro i hi
          have h1 := hSg i (β.prim_sub_rows hi)
          have hsub : ch i ⊆ β.vars :=
            (mem_powersetCard.1 (hch i (β.prim_sub_rows hi)).1).1.trans
              (β.internal i (β.prim_sub_rows hi))
          have h2 : pairDis R i (ch i) (ind S0) = 1 := by
            rw [pairDis_congr R i (ch i) (fun v hv => hS0 v (hsub hv))]
            exact (hch i (β.prim_sub_rows hi)).2
          simp only [ch, hi, ite_true, pairDis, Rows.lit, sum_add_distrib] at h1 h2
          rw [← h2] at h1
          exact add_right_cancel h1)
      ext v
      constructor
      · intro hv; have := heq v (β.bits_sub_vars (hSb hv))
        rw [ind_mem hv] at this; exact ind_eq_one_iff.1 this.symm
      · intro hv; have := heq v (β.bits_sub_vars ((filter_subset _ _) hv))
        rw [ind_mem hv] at this; exact ind_eq_one_iff.1 this
  refine ⟨ch, fun i hi => (hch i hi).1, ?_⟩
  simp_rw [prod_zmod2_eq]
  rw [sum_boole, hgood]
  simp

/-- Evaluating `P` at the weights selecting one pair per row. -/
lemma eval_choice {R : Rows ι V} (β : Block R) (ch : ι → Finset V)
    (hch : ∀ i ∈ β.rows, ch i ∈ pairs R i) :
    eval (fun p : ι × Finset V => if p.2 = ch p.1 then (1 : K) else 0) (blockPoly K β) =
      castZ2 K (∑ S ∈ β.bits.powerset, ∏ i ∈ β.rows, pairDis R i (ch i) (ind S)) := by
  rw [blockPoly, map_sum, map_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [map_prod, map_prod]
  refine prod_congr rfl fun i hi => ?_
  rw [eval_hfac]
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq' (pairs R i) (ch i)]
  simp [hch i hi]

/-- **Lemma 3.1**, the hard direction: if the block has a model, `P` is a
nonzero formal polynomial.  The specialization giving weight one to a spanning tree of
disagreeing pairs and to one disagreeing pair in every surplus row, and weight zero elsewhere,
evaluates `P` to `1`. -/
theorem blockPoly_ne_zero_of_hasModel [Nontrivial K] {R : Rows ι V} (β : Block R)
    (h : β.HasModel) : blockPoly K β ≠ 0 := by
  obtain ⟨ch, hch, h1⟩ := exists_good_choice β h
  have hval := eval_choice K β ch hch
  rw [h1, map_one] at hval
  intro h0
  rw [h0, map_zero] at hval
  exact zero_ne_one hval

/-- **Lemma 3.1**: the block has a model if and only if `P` is a nonzero
formal polynomial (over any nontrivial commutative ring of characteristic two). -/
theorem lemma_3_1 [Nontrivial K] {R : Rows ι V} (β : Block R) :
    β.HasModel ↔ blockPoly K β ≠ 0 :=
  ⟨blockPoly_ne_zero_of_hasModel K β, fun h => by
    by_contra hm; exact h (blockPoly_eq_zero_of_not_hasModel K β hm)⟩

end Autarkies
