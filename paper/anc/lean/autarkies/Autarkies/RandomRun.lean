import Autarkies.Deletion
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# The deletion procedure with fresh randomness per call, and the union bound (Theorem 4.3)

The proof counts errors along the exact query history. Only the first deviation matters.

We run the deletion procedure with an *indexed* test: call number `j` is answered by `test j`.
`delLoopI_congr`: two indexed tests that agree on every (call number, query) pair issued by the
run of one of them produce the same run.  Hence the set of random seeds on which the randomized
run deviates from the correct run is covered by the union, over the at most `B` calls of the
correct run, of the seeds on which that single call errs (`card_deviate_le`).
-/

namespace Autarkies

open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- An indexed test: call number `j` is answered by `test j`. -/
abbrev ISatTest (ι V : Type*) := ℕ → SatTest ι V

/-- Shrinking with call counter; returns the result and the next call number. -/
def shrinkI (test : ISatTest ι V) (R : Rows ι V) : ℕ → Finset ι → List ι → Finset ι × ℕ
  | j, C, [] => (C, j)
  | j, C, i :: l => if test j R (C.erase i) then shrinkI test R (j + 1) C l
      else shrinkI test R (j + 1) (C.erase i) l

/-- The queries issued by `shrinkI`, with their call numbers. -/
def shrinkQ (test : ISatTest ι V) (R : Rows ι V) :
    ℕ → Finset ι → List ι → List (ℕ × Rows ι V × Finset ι)
  | _, _, [] => []
  | j, C, i :: l => (j, R, C.erase i) ::
      (if test j R (C.erase i) then shrinkQ test R (j + 1) C l
      else shrinkQ test R (j + 1) (C.erase i) l)

/-- The deletion procedure with call counter. -/
noncomputable def delLoopI (test : ISatTest ι V) :
    ℕ → ℕ → Rows ι V → Finset ι → Finset V → Rows ι V × Finset ι × Finset V
  | 0, _, R, F, X => (R, F, X)
  | n + 1, j, R, F, X =>
    if test j R F then (R, F, X) else
      let r := shrinkI test R (j + 1) F F.toList
      let W := R.varsOf r.1
      delLoopI test n r.2 (R.erase W) ((F \ r.1).filter fun i => (R.vars i \ W).Nonempty) (X ∪ W)

/-- The queries issued by `delLoopI`, with their call numbers. -/
noncomputable def delLoopQ (test : ISatTest ι V) :
    ℕ → ℕ → Rows ι V → Finset ι → Finset V → List (ℕ × Rows ι V × Finset ι)
  | 0, _, _, _, _ => []
  | n + 1, j, R, F, X => (j, R, F) ::
    (if test j R F then [] else
      let r := shrinkI test R (j + 1) F F.toList
      let W := R.varsOf r.1
      shrinkQ test R (j + 1) F F.toList ++
        delLoopQ test n r.2 (R.erase W) ((F \ r.1).filter fun i => (R.vars i \ W).Nonempty)
          (X ∪ W))

/-- Agreement on a query. -/
def Agree (t t' : ISatTest ι V) (q : ℕ × Rows ι V × Finset ι) : Prop :=
  t q.1 q.2.1 q.2.2 = t' q.1 q.2.1 q.2.2

lemma shrinkI_congr (t t' : ISatTest ι V) (R : Rows ι V) :
    ∀ (l : List ι) (j : ℕ) (C : Finset ι), (∀ q ∈ shrinkQ t R j C l, Agree t t' q) →
      shrinkI t R j C l = shrinkI t' R j C l ∧ shrinkQ t R j C l = shrinkQ t' R j C l := by
  intro l
  induction l with
  | nil => intro j C _; simp [shrinkI, shrinkQ]
  | cons i l ih =>
    intro j C h
    have h0 : t j R (C.erase i) = t' j R (C.erase i) := h (j, R, C.erase i) (by simp [shrinkQ])
    have hrest : ∀ q ∈ (if t j R (C.erase i) then shrinkQ t R (j + 1) C l
        else shrinkQ t R (j + 1) (C.erase i) l), Agree t t' q := fun q hq =>
      h q (by simp only [shrinkQ]; exact List.mem_cons_of_mem _ hq)
    by_cases hb : t j R (C.erase i) = true
    · have hb' : t' j R (C.erase i) = true := h0 ▸ hb
      simp only [hb, ite_true] at hrest
      obtain ⟨e1, e2⟩ := ih (j + 1) C hrest
      simp [shrinkI, shrinkQ, hb, hb', e1, e2]
    · have hb' : t' j R (C.erase i) = false := by rw [← h0]; simpa using hb
      have hbf : t j R (C.erase i) = false := by simpa using hb
      simp only [hbf, Bool.false_eq_true, ite_false] at hrest
      obtain ⟨e1, e2⟩ := ih (j + 1) (C.erase i) hrest
      simp [shrinkI, shrinkQ, hbf, hb', e1, e2]

/-- **Runs depend only on the answers to the queries actually issued.** -/
theorem delLoopI_congr (t t' : ISatTest ι V) :
    ∀ (n j : ℕ) (R : Rows ι V) (F : Finset ι) (X : Finset V),
      (∀ q ∈ delLoopQ t n j R F X, Agree t t' q) →
        delLoopI t n j R F X = delLoopI t' n j R F X := by
  intro n
  induction n with
  | zero => intro j R F X _; simp [delLoopI]
  | succ n ih =>
    intro j R F X h
    have h0 : t j R F = t' j R F := h (j, R, F) (by simp [delLoopQ])
    by_cases hb : t j R F = true
    · have hb' : t' j R F = true := h0 ▸ hb
      simp [delLoopI, hb, hb']
    · have hbf : t j R F = false := by simpa using hb
      have hb' : t' j R F = false := by rw [← h0]; exact hbf
      have hrest : ∀ q ∈ shrinkQ t R (j + 1) F F.toList ++
          delLoopQ t n (shrinkI t R (j + 1) F F.toList).2
            (R.erase (R.varsOf (shrinkI t R (j + 1) F F.toList).1))
            ((F \ (shrinkI t R (j + 1) F F.toList).1).filter fun i =>
              (R.vars i \ R.varsOf (shrinkI t R (j + 1) F F.toList).1).Nonempty)
            (X ∪ R.varsOf (shrinkI t R (j + 1) F F.toList).1), Agree t t' q := by
        intro q hq
        apply h q
        simp only [delLoopQ, hbf, Bool.false_eq_true, ite_false]
        exact List.mem_cons_of_mem _ hq
      have hs := shrinkI_congr t t' R F.toList (j + 1) F
        (fun q hq => hrest q (List.mem_append_left _ hq))
      have hl := ih _ _ _ _ (fun q hq => hrest q (List.mem_append_right _ hq))
      simp only [delLoopI, hbf, hb', Bool.false_eq_true, ite_false]
      rw [← hs.1]
      exact hl

/-! ### The constant indexed test is the deterministic procedure -/

lemma shrinkI_const (t : SatTest ι V) (R : Rows ι V) :
    ∀ (l : List ι) (j : ℕ) (C : Finset ι),
      (shrinkI (fun _ => t) R j C l).1 = shrink t R C l ∧
        (shrinkI (fun _ => t) R j C l).2 = j + l.length := by
  intro l
  induction l with
  | nil => intro j C; simp [shrinkI, shrink]
  | cons i l ih =>
    intro j C
    by_cases hb : t R (C.erase i) = true
    · simp only [shrinkI, shrink, hb, ite_true]
      obtain ⟨h1, h2⟩ := ih (j + 1) C
      exact ⟨h1, by rw [h2]; simp; omega⟩
    · have hbf : t R (C.erase i) = false := by simpa using hb
      simp only [shrinkI, shrink, hbf, Bool.false_eq_true, ite_false]
      obtain ⟨h1, h2⟩ := ih (j + 1) (C.erase i)
      exact ⟨h1, by rw [h2]; simp; omega⟩

lemma delLoopI_const (t : SatTest ι V) :
    ∀ (n j : ℕ) (R : Rows ι V) (F : Finset ι) (X : Finset V),
      delLoopI (fun _ => t) n j R F X = delLoop t n R F X := by
  intro n
  induction n with
  | zero => intro j R F X; simp [delLoopI, delLoop]
  | succ n ih =>
    intro j R F X
    by_cases hb : t R F = true
    · simp [delLoopI, delLoop, hb]
    · have hbf : t R F = false := by simpa using hb
      simp only [delLoopI, delLoop, hbf, Bool.false_eq_true, ite_false, delRound]
      rw [(shrinkI_const t R F.toList (j + 1) F).1]
      exact ih _ _ _ _

/-! ### Facts about the queries of the correct run -/

lemma shrinkQ_spec (t : SatTest ι V) (R : Rows ι V) :
    ∀ (l : List ι) (j : ℕ) (C : Finset ι),
      (shrinkQ (fun _ => t) R j C l).length = l.length ∧
      ∀ q ∈ shrinkQ (fun _ => t) R j C l, j ≤ q.1 ∧ q.1 < j + l.length ∧ q.2.1 = R ∧
        q.2.2 ⊆ C := by
  intro l
  induction l with
  | nil => intro j C; simp [shrinkQ]
  | cons i l ih =>
    intro j C
    by_cases hb : t R (C.erase i) = true
    · obtain ⟨h1, h2⟩ := ih (j + 1) C
      refine ⟨by simp [shrinkQ, hb, h1], fun q hq => ?_⟩
      simp only [shrinkQ, hb, ite_true, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨le_rfl, by simp, rfl, erase_subset _ _⟩
      · obtain ⟨a, b, c, d⟩ := h2 q hq
        exact ⟨by omega, by simp only [List.length_cons]; omega, c, d⟩
    · have hbf : t R (C.erase i) = false := by simpa using hb
      obtain ⟨h1, h2⟩ := ih (j + 1) (C.erase i)
      refine ⟨by simp [shrinkQ, hbf, h1], fun q hq => ?_⟩
      simp only [shrinkQ, hbf, Bool.false_eq_true, ite_false, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨le_rfl, by simp, rfl, erase_subset _ _⟩
      · obtain ⟨a, b, c, d⟩ := h2 q hq
        exact ⟨by omega, by simp only [List.length_cons]; omega, c, d.trans (erase_subset _ _)⟩

lemma delLoopQ_succ_false (t : SatTest ι V) {n j : ℕ} {R : Rows ι V} {F : Finset ι}
    {X : Finset V} (hbf : t R F = false) :
    delLoopQ (fun _ => t) (n + 1) j R F X = (j, R, F) ::
      (shrinkQ (fun _ => t) R (j + 1) F F.toList ++
        delLoopQ (fun _ => t) n (shrinkI (fun _ => t) R (j + 1) F F.toList).2
          (R.erase (R.varsOf (shrinkI (fun _ => t) R (j + 1) F F.toList).1))
          ((F \ (shrinkI (fun _ => t) R (j + 1) F F.toList).1).filter fun i =>
            (R.vars i \ R.varsOf (shrinkI (fun _ => t) R (j + 1) F F.toList).1).Nonempty)
          (X ∪ R.varsOf (shrinkI (fun _ => t) R (j + 1) F F.toList).1)) := by
  simp [delLoopQ, hbf]

/-- The correct run issues at most `n (|F| + 1)` queries, numbered consecutively from `j`. -/
lemma delLoopQ_spec (t : SatTest ι V) :
    ∀ (n j : ℕ) (R : Rows ι V) (F : Finset ι) (X : Finset V),
      (delLoopQ (fun _ => t) n j R F X).length ≤ n * (F.card + 1) ∧
      ∀ q ∈ delLoopQ (fun _ => t) n j R F X,
        j ≤ q.1 ∧ q.1 < j + (delLoopQ (fun _ => t) n j R F X).length := by
  intro n
  induction n with
  | zero => intro j R F X; simp [delLoopQ]
  | succ n ih =>
    intro j R F X
    by_cases hb : t R F = true
    · constructor
      · simp only [delLoopQ, hb, ite_true, List.length_cons, List.length_nil, zero_add]
        exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      · simp [delLoopQ, hb]
    · have hbf : t R F = false := by simpa using hb
      rw [delLoopQ_succ_false t hbf]
      have hr2 := (shrinkI_const t R F.toList (j + 1) F).2
      obtain ⟨hs1, hs2⟩ := shrinkQ_spec t R F.toList (j + 1) F
      rw [length_toList] at hs1 hr2
      generalize shrinkI (fun _ => t) R (j + 1) F F.toList = r at hr2 ⊢
      have hF' : ((F \ r.1).filter fun i => (R.vars i \ R.varsOf r.1).Nonempty).card ≤ F.card :=
        card_le_card ((filter_subset _ _).trans sdiff_subset)
      generalize ((F \ r.1).filter fun i => (R.vars i \ R.varsOf r.1).Nonempty) = F' at hF' ⊢
      obtain ⟨hl1, hl2⟩ := ih r.2 (R.erase (R.varsOf r.1)) F' (X ∪ R.varsOf r.1)
      generalize delLoopQ (fun _ => t) n r.2 (R.erase (R.varsOf r.1)) F' (X ∪ R.varsOf r.1) = L
        at hl1 hl2 ⊢
      simp only [List.length_cons, List.length_append, List.mem_cons, List.mem_append]
      refine ⟨?_, fun q hq => ?_⟩
      · have : n * (F'.card + 1) ≤ n * (F.card + 1) := Nat.mul_le_mul_left _ (by omega)
        rw [hs1]; nlinarith
      · rcases hq with rfl | hq | hq
        · simp
        · obtain ⟨a, b, -, -⟩ := hs2 q hq
          rw [length_toList] at b
          constructor <;> omega
        · obtain ⟨a, b⟩ := hl2 q hq
          constructor <;> omega

/-- Every query of the correct run concerns a family of maximum deficiency at most `k`. -/
lemma delLoopQ_maxDef (t : SatTest ι V) (k : ℤ) (htest : t.CorrectUpTo k)
    {R0 : Rows ι V} {F0 : Finset ι} :
    ∀ (n j : ℕ) (R : Rows ι V) (F : Finset ι) (X : Finset V), DelInv R0 F0 k R F X →
      ∀ q ∈ delLoopQ (fun _ => t) n j R F X, q.2.1.maxDef q.2.2 ≤ k ∧ q.2.2 ⊆ F0 := by
  intro n
  induction n with
  | zero => intro j R F X _; simp [delLoopQ]
  | succ n ih =>
    intro j R F X hinv q hq
    by_cases hb : t R F = true
    · simp only [delLoopQ, hb, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq; exact ⟨hinv.maxDef_le, hinv.sub⟩
    · have hbf : t R F = false := by simpa using hb
      rw [delLoopQ_succ_false t hbf] at hq
      obtain ⟨hinv', -⟩ := delInv_step t k htest hinv hbf
      have hsI := (shrinkI_const t R F.toList (j + 1) F).1
      simp only [List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | hq | hq
      · exact ⟨hinv.maxDef_le, hinv.sub⟩
      · obtain ⟨-, -, h3, h4⟩ := (shrinkQ_spec t R F.toList (j + 1) F).2 q hq
        rw [h3]
        exact ⟨(R.maxDef_mono h4).trans hinv.maxDef_le, h4.trans hinv.sub⟩
      · rw [hsI] at hq
        exact ih _ _ _ _ hinv' q hq

/-! ### Counting seeds -/

lemma card_coord_mem {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {B : ℕ} (k : Fin B)
    (bad : Finset Ω) :
    (univ.filter fun ω : Fin B → Ω => ω k ∈ bad).card = bad.card * Fintype.card Ω ^ (B - 1) := by
  have : (univ.filter fun ω : Fin B → Ω => ω k ∈ bad) =
      bad.biUnion fun o => univ.filter fun ω : Fin B → Ω => ω k = o := by
    ext ω; simp
  rw [this, card_biUnion]
  · rw [sum_const_nat (m := Fintype.card Ω ^ (B - 1))]
    intro o _
    have := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset Ω) k (mem_univ o)
    simpa [Fintype.piFinset_univ, card_univ] using this
  · intro o _ o' _ h
    exact disjoint_left.2 fun ω h1 h2 => h ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)

open Classical in
/-- **The adaptive union bound**.  Answer call `j < B` with the seed `ω j`.  If
every query of the correct run has call number `< B` and errs on at most `η` seeds, then the run
deviates from the correct run on at most `(number of queries) · η · |Ω|^(B-1)` seed vectors. -/
theorem card_deviate_le (t : SatTest ι V) {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (B : ℕ)
    (trial : Ω → SatTest ι V) (n : ℕ) (R : Rows ι V) (F : Finset ι) (X : Finset V)
    (hidx : ∀ q ∈ delLoopQ (fun _ => t) n 0 R F X, q.1 < B) (η : ℕ)
    (hη : ∀ q ∈ delLoopQ (fun _ => t) n 0 R F X,
      (univ.filter fun o => trial o q.2.1 q.2.2 ≠ t q.2.1 q.2.2).card ≤ η) :
    (univ.filter fun ω : Fin B → Ω =>
        delLoopI (fun j => if h : j < B then trial (ω ⟨j, h⟩) else t) n 0 R F X ≠
          delLoop t n R F X).card ≤
      (delLoopQ (fun _ => t) n 0 R F X).length * η * Fintype.card Ω ^ (B - 1) := by
  set tr := delLoopQ (fun _ => t) n 0 R F X
  let badq : ℕ × Rows ι V × Finset ι → Finset (Fin B → Ω) := fun q =>
    univ.filter fun ω => ∃ h : q.1 < B, trial (ω ⟨q.1, h⟩) q.2.1 q.2.2 ≠ t q.2.1 q.2.2
  have hsub : (univ.filter fun ω : Fin B → Ω =>
      delLoopI (fun j => if h : j < B then trial (ω ⟨j, h⟩) else t) n 0 R F X ≠
        delLoop t n R F X) ⊆ tr.toFinset.biUnion badq := by
    intro ω hω
    rw [mem_filter] at hω
    by_contra hnot
    apply hω.2
    rw [← delLoopI_const t n 0]
    symm
    apply delLoopI_congr
    intro q hq
    simp only [Agree]
    have hq1 := hidx q hq
    rw [dif_pos hq1]
    by_contra hne
    exact hnot (mem_biUnion.2 ⟨q, List.mem_toFinset.2 hq, mem_filter.2 ⟨mem_univ _, hq1,
      fun h => hne h.symm⟩⟩)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hb : ∀ q ∈ tr.toFinset, (badq q).card ≤ η * Fintype.card Ω ^ (B - 1) := by
    intro q hq
    have hq' := List.mem_toFinset.1 hq
    have hq1 := hidx q hq'
    have : badq q = univ.filter fun ω : Fin B → Ω =>
        ω ⟨q.1, hq1⟩ ∈ univ.filter fun o => trial o q.2.1 q.2.2 ≠ t q.2.1 q.2.2 := by
      ext ω; simp [badq, hq1]
    rw [this, card_coord_mem]
    exact Nat.mul_le_mul_right _ (hη q hq')
  calc ∑ q ∈ tr.toFinset, (badq q).card ≤ ∑ _q ∈ tr.toFinset, η * Fintype.card Ω ^ (B - 1) :=
        sum_le_sum hb
    _ = tr.toFinset.card * (η * Fintype.card Ω ^ (B - 1)) := by rw [sum_const, smul_eq_mul]
    _ ≤ tr.length * (η * Fintype.card Ω ^ (B - 1)) :=
        Nat.mul_le_mul_right _ (List.toFinset_card_le tr)
    _ = _ := by ring

open Classical in
/-- The union bound in multiplicative form: if every query of the correct run errs on at most a
`D / c` fraction of the seeds (`#err · c ≤ D`), the run deviates on at most
`(number of queries) · D · |Ω|^(B-1) / c` seed vectors. -/
theorem card_deviate_mul_le (t : SatTest ι V) {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (B : ℕ)
    (trial : Ω → SatTest ι V) (n : ℕ) (R : Rows ι V) (F : Finset ι) (X : Finset V)
    (hidx : ∀ q ∈ delLoopQ (fun _ => t) n 0 R F X, q.1 < B) (c D : ℕ)
    (hη : ∀ q ∈ delLoopQ (fun _ => t) n 0 R F X,
      (univ.filter fun o => trial o q.2.1 q.2.2 ≠ t q.2.1 q.2.2).card * c ≤ D) :
    (univ.filter fun ω : Fin B → Ω =>
        delLoopI (fun j => if h : j < B then trial (ω ⟨j, h⟩) else t) n 0 R F X ≠
          delLoop t n R F X).card * c ≤
      (delLoopQ (fun _ => t) n 0 R F X).length * D * Fintype.card Ω ^ (B - 1) := by
  set tr := delLoopQ (fun _ => t) n 0 R F X
  let badq : ℕ × Rows ι V × Finset ι → Finset (Fin B → Ω) := fun q =>
    univ.filter fun ω => ∃ h : q.1 < B, trial (ω ⟨q.1, h⟩) q.2.1 q.2.2 ≠ t q.2.1 q.2.2
  have hsub : (univ.filter fun ω : Fin B → Ω =>
      delLoopI (fun j => if h : j < B then trial (ω ⟨j, h⟩) else t) n 0 R F X ≠
        delLoop t n R F X) ⊆ tr.toFinset.biUnion badq := by
    intro ω hω
    rw [mem_filter] at hω
    by_contra hnot
    apply hω.2
    rw [← delLoopI_const t n 0]
    symm
    apply delLoopI_congr
    intro q hq
    simp only [Agree]
    have hq1 := hidx q hq
    rw [dif_pos hq1]
    by_contra hne
    exact hnot (mem_biUnion.2 ⟨q, List.mem_toFinset.2 hq, mem_filter.2 ⟨mem_univ _, hq1,
      fun h => hne h.symm⟩⟩)
  have hb : ∀ q ∈ tr.toFinset, (badq q).card * c ≤ D * Fintype.card Ω ^ (B - 1) := by
    intro q hq
    have hq' := List.mem_toFinset.1 hq
    have hq1 := hidx q hq'
    have : badq q = univ.filter fun ω : Fin B → Ω =>
        ω ⟨q.1, hq1⟩ ∈ univ.filter fun o => trial o q.2.1 q.2.2 ≠ t q.2.1 q.2.2 := by
      ext ω; simp [badq, hq1]
    rw [this, card_coord_mem, mul_right_comm]
    exact Nat.mul_le_mul_right _ (hη q hq')
  calc _ ≤ (tr.toFinset.biUnion badq).card * c := Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ q ∈ tr.toFinset, (badq q).card) * c := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ q ∈ tr.toFinset, (badq q).card * c := by rw [sum_mul]
    _ ≤ ∑ _q ∈ tr.toFinset, D * Fintype.card Ω ^ (B - 1) := sum_le_sum hb
    _ = tr.toFinset.card * (D * Fintype.card Ω ^ (B - 1)) := by rw [sum_const, smul_eq_mul]
    _ ≤ tr.length * (D * Fintype.card Ω ^ (B - 1)) :=
        Nat.mul_le_mul_right _ (List.toFinset_card_le tr)
    _ = _ := by ring

end Autarkies
