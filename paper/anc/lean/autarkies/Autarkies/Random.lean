import Autarkies.Block
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Random evaluation (Section 3; Theorem 4.3)

The degree bound for `P`, the Schwartz-Zippel bound for a single random evaluation of one
block (as a counting statement), and one-sidedness of the error.
-/

namespace Autarkies

open Finset MvPolynomial

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]
variable (K : Type*) [CommRing K] [CharP K 2]

lemma totalDegree_hfac (R : Rows ι V) (i : ι) (x : V → ZMod 2) :
    (hfac K R i x).totalDegree ≤ 1 := by
  unfold hfac
  refine totalDegree_finsetSum_le fun e _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  by_cases h : Nontrivial K
  · rw [totalDegree_X]
  · rw [not_nontrivial_iff_subsingleton] at h
    have : (X (i, e) : MvPolynomial (ι × Finset V) K) = 0 := Subsingleton.elim _ _
    rw [this, totalDegree_zero]; exact zero_le_one

/-- **Degree bound**: the block polynomial has total degree at most the number
`r + s` of rows of the block (each `h_i` is homogeneous linear in the weights). -/
theorem totalDegree_blockPoly {R : Rows ι V} (β : Block R) :
    (blockPoly K β).totalDegree ≤ β.rows.card := by
  unfold blockPoly
  refine totalDegree_finsetSum_le fun S _ => (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ β.rows, (hfac K R i (ind S)).totalDegree ≤ ∑ _i ∈ β.rows, 1 :=
        sum_le_sum fun i _ => totalDegree_hfac K R i (ind S)
    _ = β.rows.card := by simp

/-- The Schwartz-Zippel lemma for polynomials in finitely many variables indexed by an arbitrary
finite type, as a count: at most `deg p · Q^(m-1)` of the `Q^m` points of `S^m` are zeros. -/
theorem schwartz_zippel_count {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {σ : Type*} [Fintype σ] [DecidableEq σ] {p : MvPolynomial σ R} (hp : p ≠ 0)
    (S : Finset R) :
    #{f ∈ Fintype.piFinset (fun _ : σ => S) | eval f p = 0} * #S ≤
      p.totalDegree * #S ^ Fintype.card σ := by
  set n := Fintype.card σ
  let e : σ ≃ Fin n := Fintype.equivFin σ
  set p' : MvPolynomial (Fin n) R := rename e p
  have hp' : p' ≠ 0 := by
    intro h; apply hp
    exact rename_injective e e.injective (by rw [map_zero]; exact h)
  have hdeg : p'.totalDegree = p.totalDegree := totalDegree_renameEquiv e p
  have hcard : #{f ∈ Fintype.piFinset (fun _ : σ => S) | eval f p = 0} =
      #{f ∈ Fintype.piFinset (fun _ : Fin n => S) | eval f p' = 0} := by
    refine card_bij (fun f _ => f ∘ e.symm) ?_ ?_ ?_
    · intro f hf
      simp only [mem_filter, Fintype.mem_piFinset] at hf ⊢
      refine ⟨fun a => hf.1 _, ?_⟩
      simp only [p', eval_rename]
      convert hf.2; ext a; simp
    · intro f _ g _ h
      ext a; have := congrFun h (e a); simpa using this
    · intro g hg
      refine ⟨g ∘ e, ?_, by ext a; simp⟩
      simp only [mem_filter, Fintype.mem_piFinset] at hg ⊢
      exact ⟨fun a => hg.1 _, by simpa [p', eval_rename] using hg.2⟩
  have hsz := schwartz_zippel_totalDegree hp' S
  rw [hcard, ← hdeg]
  rcases Nat.eq_zero_or_pos #S with h0 | hpos
  · simp [h0]
  have hQ : (0 : NNRat) < #S := by exact_mod_cast hpos
  rw [div_le_div_iff₀ (by positivity) hQ] at hsz
  exact_mod_cast hsz

/-- **One random evaluation of one block**.  Over a field `K` of
characteristic two and for a finite set `S ⊆ K` of size `Q`, if the block has a model then the
number of weight assignments in `S^m` (`m` = number of weight variables) at which `P` vanishes
is at most `(r + s) · Q^(m-1)`, i.e. the test errs with probability at most `(r+s)/Q`. -/
theorem block_random_error (L : Type*) [Field L] [CharP L 2] [DecidableEq L]
    [Fintype ι] [Fintype V] {R : Rows ι V} (β : Block R) (hβ : β.HasModel) (S : Finset L) :
    #{w ∈ Fintype.piFinset (fun _ : ι × Finset V => S) | eval w (blockPoly L β) = 0} * #S ≤
      β.rows.card * #S ^ Fintype.card (ι × Finset V) :=
  (schwartz_zippel_count (blockPoly_ne_zero_of_hasModel L β hβ) S).trans
    (Nat.mul_le_mul_right _ (totalDegree_blockPoly L β))

/-- **One-sided error**: if the block has no model, every evaluation of `P`
vanishes, so no infeasible block can pass. -/
theorem block_no_false_positive {R : Rows ι V} (β : Block R) (hβ : ¬ β.HasModel)
    (w : ι × Finset V → K) : eval w (blockPoly K β) = 0 := by
  rw [blockPoly_eq_zero_of_not_hasModel K β hβ, map_zero]

end Autarkies
