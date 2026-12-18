import Autarkies.Block
import Mathlib.Tactic.Ring

/-!
# Block decompositions (Section 2.1)

A block decomposition of a family `F` partitions the occurring variables into blocks.  A row is
*internal* if its variables lie in one block and *crossing* otherwise.  We require: every block
carries the structure of a `Block` (primary rows with a spanning tree of pairs, surplus rows)
whose rows are exactly its internal rows, and the crossing rows, projected to the set of blocks
they meet, form a strict family.

`assembly`: if no row is empty, `F` has a model iff every block has one.
-/

namespace Autarkies

open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- The crossing rows: rows of `F` not contained in a single part. -/
def crossRows (R : Rows ι V) (F : Finset ι) (parts : Finset (Finset V)) : Finset ι :=
  F.filter fun i => ∀ P ∈ parts, ¬ R.vars i ⊆ P

/-- The projection of the rows to the parts they meet (supports only). -/
def projRows (R : Rows ι V) (parts : Finset (Finset V)) : Rows ι (Finset V) :=
  ⟨fun i => parts.filter fun P => (R.vars i ∩ P).Nonempty, fun _ _ => 0⟩

/-- A block decomposition of `(R, F)` (Section 2.1 and Lemma 2.2). -/
structure BlockDecomp (R : Rows ι V) (F : Finset ι) where
  /-- the variable sets of the blocks -/
  parts : Finset (Finset V)
  /-- the block structure on each part -/
  blk : ∀ P ∈ parts, Block R
  vars_eq : ∀ P (hP : P ∈ parts), (blk P hP).vars = P
  disj : (parts : Set (Finset V)).PairwiseDisjoint id
  cover : R.varsOf F ⊆ parts.biUnion id
  rows_eq : ∀ P (hP : P ∈ parts), (blk P hP).rows = F.filter fun i => R.vars i ⊆ P
  crossStrict : (projRows R parts).Strict (crossRows R F parts)

lemma Rows.bothValues_congr (R : Rows ι V) {i : ι} {x y : V → ZMod 2}
    (h : ∀ v ∈ R.vars i, x v = y v) : R.BothValues i x ↔ R.BothValues i y := by
  unfold Rows.BothValues Rows.lit
  constructor
  · rintro ⟨u, hu, w, hw, hne⟩; exact ⟨u, hu, w, hw, by rwa [← h u hu, ← h w hw]⟩
  · rintro ⟨u, hu, w, hw, hne⟩; exact ⟨u, hu, w, hw, by rwa [h u hu, h w hw]⟩

namespace BlockDecomp

variable {R : Rows ι V} {F : Finset ι} (d : BlockDecomp R F)

lemma part_unique {P Q : Finset V} (hP : P ∈ d.parts) (hQ : Q ∈ d.parts) {v : V} (hvP : v ∈ P)
    (hvQ : v ∈ Q) : P = Q := by
  by_contra h
  exact disjoint_left.1 (d.disj hP hQ h) hvP hvQ

/-- **Assembly of block models**.  If no row of `F` is empty, `F` has a full model
iff every block has one.  Given one model per block, the crossing rows are strict on the blocks,
so a solution of the projected family tells which blocks to complement. -/
theorem assembly :
    R.Satisfiable F ↔ ∀ P (hP : P ∈ d.parts), (d.blk P hP).HasModel := by
  classical
  constructor
  · rintro ⟨x, hx⟩ P hP
    refine ⟨x, fun i hi => hx i ?_⟩
    rw [d.rows_eq P hP] at hi; exact (mem_filter.1 hi).1
  · intro hm
    choose! xb hxb using hm
    -- the part containing a variable
    let pt : V → Finset V := fun v => if h : ∃ P ∈ d.parts, v ∈ P then h.choose else ∅
    have hpt : ∀ v, ∀ P ∈ d.parts, v ∈ P → pt v = P := by
      intro v P hP hv
      have h : ∃ P ∈ d.parts, v ∈ P := ⟨P, hP, hv⟩
      simp only [pt, h, dite_true]
      exact d.part_unique h.choose_spec.1 hP h.choose_spec.2 hv
    -- glue the block models
    let x : V → ZMod 2 := fun v => xb (pt v) v
    -- the projected family, with the signs of chosen representatives
    let sgn : ι → Finset V → ZMod 2 := fun i P =>
      if h : (R.vars i ∩ P).Nonempty then R.lit i h.choose x else 0
    let Rp : Rows ι (Finset V) := ⟨(projRows R d.parts).vars, sgn⟩
    have hRp : Rp.Strict (crossRows R F d.parts) := d.crossStrict
    obtain ⟨f, hf⟩ := Rp.strict_satisfiable hRp
    refine ⟨fun v => x v + f (pt v), fun i hi => ?_⟩
    by_cases hint : ∃ P ∈ d.parts, R.vars i ⊆ P
    · obtain ⟨P, hP, hsub⟩ := hint
      have hiP : i ∈ (d.blk P hP).rows := by rw [d.rows_eq P hP]; exact mem_filter.2 ⟨hi, hsub⟩
      have h1 := (bothValues_add_const R i (xb P) (f P)).2 (hxb P hP i hiP)
      refine (R.bothValues_congr fun v hv => ?_).1 h1
      simp only [x, hpt v P hP (hsub hv)]
    · push Not at hint
      have hic : i ∈ crossRows R F d.parts := mem_filter.2 ⟨hi, fun P hP => hint P hP⟩
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := hf i hic
      simp only [Rp, projRows, mem_filter] at hP hQ
      obtain ⟨hPp, hPn⟩ := hP
      obtain ⟨hQp, hQn⟩ := hQ
      have huP := hPn.choose_spec
      have huQ := hQn.choose_spec
      refine ⟨hPn.choose, (mem_inter.1 huP).1, hQn.choose, (mem_inter.1 huQ).1, ?_⟩
      have e1 : R.lit i hPn.choose (fun v => x v + f (pt v)) = f P + sgn i P := by
        simp only [Rows.lit, sgn, hPn, dite_true, hpt _ P hPp (mem_inter.1 huP).2]; ring
      have e2 : R.lit i hQn.choose (fun v => x v + f (pt v)) = f Q + sgn i Q := by
        simp only [Rows.lit, sgn, hQn, dite_true, hpt _ Q hQp (mem_inter.1 huQ).2]; ring
      rw [e1, e2]
      simpa [Rows.lit, Rp, add_comm] using hPQ

end BlockDecomp

end Autarkies
