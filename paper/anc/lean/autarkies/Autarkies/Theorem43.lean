import Autarkies.RandomRun
import Autarkies.Random
import Autarkies.Merge
import Mathlib.Basic.Real.Basic

/-!
# Theorem 4.3: the independent randomized algorithm

One *trial* on a family evaluates every block polynomial of its Lemma 2.2 decomposition at one
vector of random weights from `S ⊆ L` (`|S| = Q`, `L` a field of characteristic two) and accepts
iff all values are nonzero.  A call makes `T` independent trials and accepts iff one of them does.

* `trial_sound`: an accepting trial certifies satisfiability (one-sided error).
* `card_trial_fail`: on a satisfiable family with `δ* ≤ k` a trial fails on at most
  `|F| · Q^(|σ|-1)` of the `Q^|σ|` weight vectors (Schwartz-Zippel per block plus the union bound
  over blocks).
* `theorem_4_3`: with `Q ≥ 2m` and the cap `B = (m+1)^2`, the deletion procedure answered by
  fresh seeds per call deviates from the correct run on at most a `B/2^T` fraction of the seed
  vectors; with `2^T ≥ B/ε` the maximum support is computed with probability at least `1 - ε`.
-/

namespace Autarkies

open Finset MvPolynomial

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V] [Fintype ι] [Fintype V]
variable (L : Type*) [Field L] [CharP L 2] [DecidableEq L]

open Classical in
/-- One random trial with weight vector `w`. -/
noncomputable def trial (k : ℕ) (w : ι × Finset V → L) : SatTest ι V := fun R F =>
  if h : (∀ i ∈ F, (R.vars i).Nonempty) ∧ R.maxDef F ≤ k then
    decide (∀ P (hP : P ∈ (Classical.choose (lemma_2_2 h.1 k h.2)).parts),
      eval w (blockPoly L ((Classical.choose (lemma_2_2 h.1 k h.2)).blk P hP)) ≠ 0)
  else false

/-- **One-sided error**: an accepting trial certifies a full model. -/
theorem trial_sound (k : ℕ) (w : ι × Finset V → L) (R : Rows ι V) (F : Finset ι)
    (h : trial L k w R F = true) : R.Satisfiable F := by
  classical
  unfold trial at h
  split_ifs at h with hc
  · rw [decide_eq_true_iff] at h
    set d := Classical.choose (lemma_2_2 hc.1 k hc.2)
    rw [d.assembly]
    intro P hP
    by_contra hm
    exact h P hP (by rw [blockPoly_eq_zero_of_not_hasModel L _ hm, map_zero])

/-- The rows of distinct blocks of a decomposition are disjoint (no empty rows). -/
lemma BlockDecomp.sum_rows_le {R : Rows ι V} {F : Finset ι} (d : BlockDecomp R F)
    (hne : ∀ i ∈ F, (R.vars i).Nonempty) :
    ∑ P ∈ d.parts.attach, (d.blk P.1 P.2).rows.card ≤ F.card := by
  rw [← card_biUnion]
  · refine card_le_card (biUnion_subset.2 fun P _ => ?_)
    rw [d.rows_eq]; exact filter_subset _ _
  · intro P _ Q _ hPQ
    simp only [Function.onFun]
    rw [d.rows_eq, d.rows_eq]
    rw [disjoint_left]
    intro i hiP hiQ
    obtain ⟨v, hv⟩ := hne i (mem_filter.1 hiP).1
    exact disjoint_left.1 (d.disj P.2 Q.2 (fun h => hPQ (Subtype.ext h)))
      ((mem_filter.1 hiP).2 hv) ((mem_filter.1 hiQ).2 hv)

/-- **Error of one trial**: on a satisfiable family with `δ*(F) ≤ k`,
at most `|F| · Q^(m-1)` weight vectors in `S^m` make the trial fail. -/
theorem card_trial_fail (k : ℕ) (S : Finset L) (R : Rows ι V) (F : Finset ι)
    (hk : R.maxDef F ≤ k) (hs : R.Satisfiable F) :
    #{w ∈ Fintype.piFinset (fun _ : ι × Finset V => S) | trial L k w R F = false} * #S ≤
      F.card * #S ^ Fintype.card (ι × Finset V) := by
  classical
  have hne : ∀ i ∈ F, (R.vars i).Nonempty := by
    obtain ⟨x, hx⟩ := hs
    intro i hi
    obtain ⟨u, hu, -⟩ := hx i hi
    exact ⟨u, hu⟩
  have hc : (∀ i ∈ F, (R.vars i).Nonempty) ∧ R.maxDef F ≤ k := ⟨hne, hk⟩
  set d := Classical.choose (lemma_2_2 hc.1 k hc.2)
  have hm : ∀ P (hP : P ∈ d.parts), (d.blk P hP).HasModel := (d.assembly).1 hs
  -- a failing trial makes some block vanish
  have hsub : (Fintype.piFinset (fun _ : ι × Finset V => S)).filter
      (fun w => trial L k w R F = false) ⊆ d.parts.attach.biUnion fun P =>
        (Fintype.piFinset (fun _ : ι × Finset V => S)).filter
          (fun w => eval w (blockPoly L (d.blk P.1 P.2)) = 0) := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
    unfold trial at hw2
    rw [dif_pos hc] at hw2
    simp only [decide_eq_false_iff_not, not_forall, not_not] at hw2
    obtain ⟨P, hP, h0⟩ := hw2
    exact mem_biUnion.2 ⟨⟨P, hP⟩, mem_attach _ _, mem_filter.2 ⟨hw1, h0⟩⟩
  have h1 := Nat.mul_le_mul_right #S ((card_le_card hsub).trans card_biUnion_le)
  rw [sum_mul] at h1
  refine h1.trans ?_
  calc ∑ P ∈ d.parts.attach, #{w ∈ Fintype.piFinset (fun _ : ι × Finset V => S) |
        eval w (blockPoly L (d.blk P.1 P.2)) = 0} * #S
      ≤ ∑ P ∈ d.parts.attach, (d.blk P.1 P.2).rows.card * #S ^ Fintype.card (ι × Finset V) :=
        sum_le_sum fun P _ => block_random_error L (d.blk P.1 P.2) (hm P.1 P.2) S
    _ = (∑ P ∈ d.parts.attach, (d.blk P.1 P.2).rows.card) * #S ^ Fintype.card (ι × Finset V) := by
        rw [sum_mul]
    _ ≤ F.card * #S ^ Fintype.card (ι × Finset V) :=
        Nat.mul_le_mul_right _ (d.sum_rows_le hne)

/-- One call: `T` independent trials with the seed `o`; accept iff one trial accepts. -/
noncomputable def callTest (k T : ℕ) (S : Finset L) (o : Fin T → ι × Finset V → S) :
    SatTest ι V := fun R F => decide (∃ τ, trial L k (fun x => ((o τ x : S) : L)) R F = true)

open Classical in
/-- The exact answer (used only for the analysis: "conditional on any correct history"). -/
noncomputable def exactTest : SatTest ι V := fun R F => decide (R.Satisfiable F)

lemma exactTest_correct (k : ℤ) : (exactTest : SatTest ι V).CorrectUpTo k := by
  intro R F _; simp [exactTest]

lemma card_subtype_fun_filter (S : Finset L) (P : (ι × Finset V → L) → Prop) [DecidablePred P] :
    (univ.filter fun w : ι × Finset V → S => P fun x => (w x : L)).card =
      ((Fintype.piFinset fun _ : ι × Finset V => S).filter P).card := by
  refine card_bij (fun w _ => fun x => (w x : L)) ?_ ?_ ?_
  · intro w hw
    exact mem_filter.2 ⟨Fintype.mem_piFinset.2 fun x => (w x).2, (mem_filter.1 hw).2⟩
  · intro w _ w' _ h
    funext x; exact Subtype.ext (congrFun h x)
  · intro f hf
    obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
    refine ⟨fun x => ⟨f x, Fintype.mem_piFinset.1 hf1 x⟩, mem_filter.2 ⟨mem_univ _, hf2⟩, rfl⟩

/-- **Error of one call**: with `Q ≥ 2 max(1, m)` and `|F| ≤ m`, a call
answers wrongly on at most a `2^{-T}` fraction of its seeds. -/
theorem card_call_err (k T m : ℕ) (S : Finset L) (hQ : 2 * max 1 m ≤ #S) (R : Rows ι V)
    (F : Finset ι) (hk : R.maxDef F ≤ k) (hm : F.card ≤ m) :
    (univ.filter fun o : Fin T → ι × Finset V → S =>
        callTest L k T S o R F ≠ exactTest R F).card * 2 ^ T ≤
      Fintype.card (Fin T → ι × Finset V → S) := by
  classical
  have hcardΩ : Fintype.card (Fin T → ι × Finset V → S) = (#S ^ Fintype.card (ι × Finset V)) ^ T := by
    simp [Fintype.card_fun, Fintype.card_coe]
  rw [hcardΩ]
  by_cases hs : R.Satisfiable F
  · set bad := univ.filter fun w : ι × Finset V → S => trial L k (fun x => (w x : L)) R F = false
    have hbad : bad.card * #S ≤ m * #S ^ Fintype.card (ι × Finset V) := by
      rw [card_subtype_fun_filter L S (fun f => trial L k f R F = false)]
      exact (card_trial_fail L k S R F hk hs).trans (Nat.mul_le_mul_right _ hm)
    have hbad2 : 2 * bad.card ≤ #S ^ Fintype.card (ι × Finset V) := by
      have hQpos : 0 < #S := by omega
      have h1 : 2 * m ≤ #S := le_trans (Nat.mul_le_mul_left 2 (le_max_right 1 m)) hQ
      have : 2 * bad.card * #S ≤ #S ^ Fintype.card (ι × Finset V) * #S := by
        calc 2 * bad.card * #S = 2 * (bad.card * #S) := by ring
          _ ≤ 2 * (m * #S ^ Fintype.card (ι × Finset V)) := Nat.mul_le_mul_left 2 hbad
          _ = (2 * m) * #S ^ Fintype.card (ι × Finset V) := by ring
          _ ≤ #S * #S ^ Fintype.card (ι × Finset V) := Nat.mul_le_mul_right _ h1
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right this hQpos
    have hset : (univ.filter fun o : Fin T → ι × Finset V → S =>
        callTest L k T S o R F ≠ exactTest R F) = Fintype.piFinset fun _ : Fin T => bad := by
      ext o
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, callTest, exactTest, hs,
        decide_true, ne_eq, decide_eq_true_iff, not_exists, bad]
      constructor
      · intro h τ; simpa using h τ
      · intro h τ; simp [h τ]
    rw [hset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← mul_pow]
    exact Nat.pow_le_pow_left (by rw [mul_comm]; exact hbad2) T
  · have hset : (univ.filter fun o : Fin T → ι × Finset V → S =>
        callTest L k T S o R F ≠ exactTest R F) = ∅ := by
      ext o
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_not]
      simp only [exactTest, hs, decide_false, callTest, decide_eq_false_iff_not, not_exists]
      intro τ h
      exact hs (trial_sound L k _ R F h)
    rw [hset]; simp

open Classical in
/-- **Theorem 4.3**, counting form.  Let `m = |F0|`, `δ*(F0) ≤ k`, let
`S ⊆ L` with `|S| = Q ≥ 2 max(1, m)`, and let `B = (m+1)^2`.  Answer call `j` of the deletion procedure by `T` independent trials with the seed
`ω j`.  Then the run differs from the correct run (whose output is the maximum support, by
`deletion_correct`) on at most `B · |Ω|^B / 2^T` of the seed vectors `ω ∈ Ω^B`. -/
theorem theorem_4_3 (k T : ℕ) (S : Finset L) (R0 : Rows ι V) (F0 : Finset ι)
    (hk : R0.maxDef F0 ≤ k) (hQ : 2 * max 1 F0.card ≤ #S) :
    (exactTest : SatTest ι V).CorrectUpTo k ∧
    (univ.filter fun ω : Fin ((F0.card + 1) ^ 2) → (Fin T → ι × Finset V → S) =>
        delLoopI (fun j => if h : j < (F0.card + 1) ^ 2 then callTest L k T S (ω ⟨j, h⟩)
          else exactTest) (F0.card + 1) 0 R0 F0 ∅ ≠ deletion exactTest R0 F0).card * 2 ^ T ≤
      (F0.card + 1) ^ 2 * Fintype.card (Fin T → ι × Finset V → S) ^ ((F0.card + 1) ^ 2) := by
  classical
  refine ⟨exactTest_correct k, ?_⟩
  set B := (F0.card + 1) ^ 2
  obtain ⟨hlen, hidx⟩ := delLoopQ_spec (exactTest : SatTest ι V) (F0.card + 1) 0 R0 F0 ∅
  have hlenB : (delLoopQ (fun _ => (exactTest : SatTest ι V)) (F0.card + 1) 0 R0 F0 ∅).length ≤ B := by
    simp only [B]; nlinarith
  have hinv := delInv_init R0 F0 k hk
  have hq := delLoopQ_maxDef exactTest k (exactTest_correct k) (F0.card + 1) 0 R0 F0 ∅ hinv
  have h := card_deviate_mul_le exactTest B (callTest L k T S) (F0.card + 1) R0 F0 ∅
    (fun q hq' => by have := (hidx q hq').2; omega) (2 ^ T)
    (Fintype.card (Fin T → ι × Finset V → S)) (fun q hq' => by
      obtain ⟨h1, h2⟩ := hq q hq'
      exact card_call_err L k T F0.card S hQ q.2.1 q.2.2 (by exact_mod_cast h1) (card_le_card h2))
  refine h.trans ?_
  have hB1 : 1 ≤ B := by simp only [B]; exact Nat.one_le_pow _ _ (by omega)
  calc (delLoopQ (fun _ => (exactTest : SatTest ι V)) (F0.card + 1) 0 R0 F0 ∅).length *
        Fintype.card (Fin T → ι × Finset V → S) * Fintype.card (Fin T → ι × Finset V → S) ^ (B - 1)
      ≤ B * Fintype.card (Fin T → ι × Finset V → S) *
          Fintype.card (Fin T → ι × Finset V → S) ^ (B - 1) := by gcongr
    _ = B * Fintype.card (Fin T → ι × Finset V → S) ^ B := by
        rw [mul_assoc, ← pow_succ']; congr 2

open Classical in
/-- **Theorem 4.3 with `ε`**: if `B ≤ ε · 2^T` (for instance
`T = ⌈log₂(B/ε)⌉`), the randomized run computes the maximum support except on at most an
`ε` fraction of the seed vectors. -/
theorem theorem_4_3_eps (k T : ℕ) (S : Finset L) (R0 : Rows ι V) (F0 : Finset ι)
    (hk : R0.maxDef F0 ≤ k) (hQ : 2 * max 1 F0.card ≤ #S) (ε : ℝ)
    (hT : (((F0.card + 1) ^ 2 : ℕ) : ℝ) ≤ ε * 2 ^ T) :
    ((univ.filter fun ω : Fin ((F0.card + 1) ^ 2) → (Fin T → ι × Finset V → S) =>
        delLoopI (fun j => if h : j < (F0.card + 1) ^ 2 then callTest L k T S (ω ⟨j, h⟩)
          else exactTest) (F0.card + 1) 0 R0 F0 ∅ ≠ deletion exactTest R0 F0).card : ℝ) ≤
      ε * (Fintype.card (Fin T → ι × Finset V → S) ^ ((F0.card + 1) ^ 2) : ℕ) := by
  have h := (theorem_4_3 L k T S R0 F0 hk hQ).2
  set N := (univ.filter fun ω : Fin ((F0.card + 1) ^ 2) → (Fin T → ι × Finset V → S) =>
        delLoopI (fun j => if h : j < (F0.card + 1) ^ 2 then callTest L k T S (ω ⟨j, h⟩)
          else exactTest) (F0.card + 1) 0 R0 F0 ∅ ≠ deletion exactTest R0 F0).card
  set M := Fintype.card (Fin T → ι × Finset V → S) ^ ((F0.card + 1) ^ 2)
  have h' : (N : ℝ) * 2 ^ T ≤ ((F0.card + 1) ^ 2 : ℕ) * (M : ℝ) := by exact_mod_cast h
  have h2 : (0 : ℝ) < 2 ^ T := by positivity
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have : (N : ℝ) * 2 ^ T ≤ ε * M * 2 ^ T := by nlinarith
  exact le_of_mul_le_mul_right this h2

end Autarkies
