import Autarkies.Nonvanishing
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic

/-!
# The deterministic block test, conditional on Theorem B

For a block with `s` surplus rows and `m` non-tree weights, take the matrix `D` of Section 3.2
and a point `p` faithful through order `L(2s)` (supplied by Theorem B).  The test evaluates the
block polynomial `P` at the weights `W_c(p + 𝟙_T)` for every choice `c` of one pair per surplus
row and every `T ⊆ [m]` with `|T| ≤ L(2s)`.  By Lemma 3.1, identity (C) and Theorem B, the block
has a model iff some evaluation is nonzero ("failure on every choice in one block is an exact
certificate of infeasibility").  The number of evaluations is
`(∏_{surplus j} binom(|V(j)|, 2)) · ∑_{a ≤ L(2s)} binom(m, a)`.
-/

namespace Autarkies

open Finset MvPolynomial

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

namespace Block

variable {R : Rows ι V} (β : Block R)

/-- The weights at which the test evaluates `P`: `W_c(q)`, the homogenized weights at the point
`q` (for the comparison with reciprocal weights see `hweightAt_eq_scaled`). -/
noncomputable def hweightAt {E : Type*} [Field E] [Algebra (ZMod 2) E] (c : ι → Finset V)
    (q : Fin β.nw → E) : ι × Finset V → E :=
  fun w => aeval q (β.hweight (ZMod 2) c w)

lemma hweight_congr (K : Type*) [CommRing K] [CharP K 2] {c c' : ι → Finset V}
    (h : ∀ j ∈ β.surp, c j = c' j) : β.hweight K c = β.hweight K c' := by
  funext p
  by_cases hp : p.1 ∈ β.surp
  · simp [hweight, hp, h p.1 hp]
  · simp [hweight, hp]

lemma aeval_Gc {E : Type*} [Field E] [Algebra (ZMod 2) E] (c : ι → Finset V)
    (q : Fin β.nw → E) :
    aeval q (β.Gc (ZMod 2) c) = aeval (β.hweightAt c q) (blockPoly (ZMod 2) β) := by
  rw [Gc, aeval_bind₁]; rfl

end Block

/-- **The deterministic block test is exact, assuming Theorem B**.
There is a computable `L` (the one of Theorem B) such that for every block there is a point `p`
in a finite field of characteristic two with: the block has a model iff `P` is nonzero at the
weights `W_c(p + 𝟙_T)` for some choice `c` of one pair per surplus row and some `T` with
`|T| ≤ L(2s)`. -/
theorem block_test_exact (hB : TheoremB) :
    ∃ L : ℕ → ℕ, Computable L ∧
      ∀ {ι V : Type} [DecidableEq ι] [DecidableEq V] (R : Rows ι V) (β : Block R),
        ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E) (_ : Finite E) (p : Fin β.nw → E),
          (β.HasModel ↔ ∃ c : ι → Finset V, (∀ j ∈ β.surp, c j ∈ pairs R j) ∧
            ∃ T : Finset (Fin β.nw), T.card ≤ L (2 * β.surp.card) ∧
              aeval (β.hweightAt c (TB.hitPoint p T)) (blockPoly (ZMod 2) β) ≠ 0) := by
  obtain ⟨L, hLc, hL⟩ := hB
  refine ⟨L, hLc, fun {ι V} _ _ R β => ?_⟩
  obtain ⟨⟨E, hE, hA, hF, p, hp⟩, hhit⟩ :=
    hL (2 * β.surp.card) (ZMod 2) β.nw ((β.liftD).map (castZ2 (ZMod 2)))
  refine ⟨E, hE, hA, hF, p, ⟨fun hm => ?_, fun ⟨c, _, T, _, hne⟩ => ?_⟩⟩
  · obtain ⟨c, hc, hG⟩ := β.exists_Gc_ne_zero (F := ZMod 2) hm
    obtain ⟨T, hT, hval⟩ := hhit E p hp _ (β.Gc_mem_Vspace c hc) hG
    exact ⟨c, hc, T, hT, by rwa [β.aeval_Gc] at hval⟩
  · by_contra hm
    rw [blockPoly_eq_zero_of_not_hasModel (ZMod 2) β hm, map_zero] at hne
    exact hne rfl

/-! ### The number of evaluations -/

lemma card_pairs (R : Rows ι V) (i : ι) : (pairs R i).card = (R.vars i).card.choose 2 :=
  card_powersetCard 2 _

lemma card_small_subsets (m L : ℕ) :
    ((univ : Finset (Finset (Fin m))).filter fun T => T.card ≤ L).card =
      ∑ a ∈ range (L + 1), m.choose a := by
  have : ((univ : Finset (Finset (Fin m))).filter fun T => T.card ≤ L) =
      (range (L + 1)).biUnion fun a => powersetCard a univ := by
    ext T
    simp [mem_powersetCard, Nat.lt_succ_iff]
  rw [this, card_biUnion]
  · refine sum_congr rfl fun a _ => ?_
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  · intro a _ b _ hab
    exact disjoint_left.2 fun T h1 h2 => hab ((mem_powersetCard.1 h1).2.symm.trans
      (mem_powersetCard.1 h2).2)

namespace Block

variable {R : Rows ι V} (β : Block R)

/-- The list of evaluations of the block test: one pair per surplus row, and one small set `T`. -/
def testPoints (L : ℕ) :
    Finset ((∀ j ∈ β.surp, Finset V) × Finset (Fin β.nw)) :=
  β.surp.pi (pairs R) ×ˢ ((univ : Finset (Finset (Fin β.nw))).filter fun T => T.card ≤ L)

/-- **Count of evaluation points**: `(∏_{surplus j} binom(|V(j)|, 2)) ·
∑_{a ≤ L} binom(m, a)`. -/
theorem card_testPoints (L : ℕ) :
    (β.testPoints L).card =
      (∏ j ∈ β.surp, (R.vars j).card.choose 2) * ∑ a ∈ range (L + 1), β.nw.choose a := by
  rw [testPoints, card_product, card_pi, card_small_subsets]
  congr 1
  exact prod_congr rfl fun j _ => card_pairs R j

/-- Extend a choice on the surplus rows to a function. -/
def choiceFun (x : ∀ j ∈ β.surp, Finset V) : ι → Finset V :=
  fun j => if h : j ∈ β.surp then x j h else ∅

/-- The block test as a finite list: the block has a model iff some test point gives a nonzero
evaluation (for the `L` and `p` of `block_test_exact`). -/
lemma exists_testPoint_iff {E : Type*} [Field E] [Algebra (ZMod 2) E] (L : ℕ)
    (p : Fin β.nw → E) :
    (∃ c : ι → Finset V, (∀ j ∈ β.surp, c j ∈ pairs R j) ∧
      ∃ T : Finset (Fin β.nw), T.card ≤ L ∧
        aeval (β.hweightAt c (TB.hitPoint p T)) (blockPoly (ZMod 2) β) ≠ 0) ↔
    ∃ x ∈ β.testPoints L,
      aeval (β.hweightAt (β.choiceFun x.1) (TB.hitPoint p x.2)) (blockPoly (ZMod 2) β) ≠ 0 := by
  constructor
  · rintro ⟨c, hc, T, hT, hne⟩
    refine ⟨(fun j _ => c j, T), mem_product.2 ⟨mem_pi.2 hc, mem_filter.2 ⟨mem_univ _, hT⟩⟩, ?_⟩
    have : β.hweightAt (β.choiceFun fun j _ => c j) (TB.hitPoint p T) =
        β.hweightAt c (TB.hitPoint p T) := by
      unfold hweightAt
      rw [β.hweight_congr (ZMod 2) (c' := c) (fun j hj => by simp [choiceFun, hj])]
    rw [this]; exact hne
  · rintro ⟨⟨x, T⟩, hx, hne⟩
    obtain ⟨hx1, hx2⟩ := mem_product.1 hx
    refine ⟨β.choiceFun x, fun j hj => ?_, T, (mem_filter.1 hx2).2, hne⟩
    simp only [choiceFun, hj, dite_true]; exact mem_pi.1 hx1 j hj

end Block

end Autarkies
