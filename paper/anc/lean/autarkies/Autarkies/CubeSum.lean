import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset

/-!
# Sums of products of affine factors over the Boolean cube (Section 3.2)

"In the expansion of `∏ h_i ∏ g_j`, a monomial in the bits has sum one over `F_2^r` precisely
when every bit occurs.  If one bit is absent the two choices cancel." 

We work in an arbitrary commutative ring of characteristic two.  A point of the cube `F_2^β`
is represented by the set `S ⊆ β` of bits equal to one.  An affine factor `k` is given by its
coefficients `α k none` (the constant) and `α k (some v)` (the coefficient of the bit `x_v`).
The main identity, `cubeSum_eq`, is the surjective-assignment form of formula (A): the cube sum
equals the sum over all assignments `f` of a constant (`none`) or a bit (`some v`) to every
factor such that every bit is supplied, of `∏_k α k (f k)`.
-/

namespace Autarkies

open Finset

variable {κ β K : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [CommRing K]
  [CharP K 2]

/-- The value of the affine factor `k` at the cube point `S`. -/
def affVal (α : κ → Option β → K) (k : κ) (S : Finset β) : K :=
  α k none + ∑ v ∈ S, α k (some v)

/-- The bits supplied by an assignment `f`. -/
def supplied (f : κ → Option β) : Finset β :=
  univ.filter fun v => ∃ k, f k = some v

lemma mem_supplied {f : κ → Option β} {v : β} : v ∈ supplied f ↔ ∃ k, f k = some v := by
  simp [supplied]

lemma card_supersets (T : Finset β) :
    #(univ.filter fun S : Finset β => T ⊆ S) = 2 ^ (Fintype.card β - #T) := by
  have h : (univ.filter fun S : Finset β => T ⊆ S) = Tᶜ.powerset.image (· ∪ T) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro hS; refine ⟨S \ T, ?_, sdiff_union_of_subset hS⟩
      intro v hv; simp [(mem_sdiff.1 hv).2]
    · rintro ⟨U, _, rfl⟩; exact subset_union_right
  rw [h, card_image_of_injOn, card_powerset, card_compl]
  intro U hU U' hU' hUU
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hU hU'
  have hd : Disjoint U T := disjoint_of_subset_left hU disjoint_compl_left
  have hd' : Disjoint U' T := disjoint_of_subset_left hU' disjoint_compl_left
  simp only at hUU
  rw [← union_sdiff_cancel_right hd, ← union_sdiff_cancel_right hd', hUU]

omit [CharP K 2] in
lemma two_pow_charTwo [CharP K 2] (n : ℕ) : ((2 ^ n : ℕ) : K) = if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp
  · have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
    simp [pow_succ, h2]

/-- In characteristic two, the number of cube points containing `T` is `1` if `T` is everything
and `0` otherwise. -/
lemma card_supersets_charTwo (T : Finset β) :
    ((#(univ.filter fun S : Finset β => T ⊆ S) : ℕ) : K) = if T = univ then 1 else 0 := by
  rw [card_supersets, two_pow_charTwo]
  congr 1
  apply propext
  rw [Nat.sub_eq_zero_iff_le, ← card_univ]
  exact ⟨fun h => eq_univ_of_card T (le_antisymm (card_le_univ T) h), fun h => h ▸ le_rfl⟩

lemma mem_piFinset_insertNone_iff (f : κ → Option β) (S : Finset β) :
    f ∈ Fintype.piFinset (fun _ => S.insertNone) ↔ supplied f ⊆ S := by
  simp only [Fintype.mem_piFinset, mem_insertNone, supplied]
  constructor
  · intro h v hv
    obtain ⟨k, hk⟩ := (mem_filter.1 hv).2
    exact h k v (by simp [hk])
  · intro h k v hv
    exact h (mem_filter.2 ⟨mem_univ _, k, by simpa using hv⟩)

/-- **The cube-sum lemma with pinned bits.**  Summing a product of affine factors over the cube
points containing `J` gives the sum, over all assignments supplying every bit outside `J`, of
the products of the selected coefficients. -/
theorem cubeSum_pinned (α : κ → Option β → K) (J : Finset β) :
    ∑ S ∈ univ.filter (fun S : Finset β => J ⊆ S), ∏ k, affVal α k S =
      ∑ f ∈ univ.filter (fun f : κ → Option β => J ∪ supplied f = univ), ∏ k, α k (f k) := by
  have h1 : ∀ S : Finset β, ∏ k, affVal α k S =
      ∑ f : κ → Option β, if supplied f ⊆ S then ∏ k, α k (f k) else 0 := by
    intro S
    have : ∀ k, affVal α k S = ∑ o ∈ S.insertNone, α k o := fun k => by
      rw [sum_insertNone]; rfl
    simp_rw [this]
    rw [prod_univ_sum, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext f; rw [mem_filter, ← mem_piFinset_insertNone_iff]; simp
  simp_rw [h1]
  rw [sum_comm]
  rw [sum_filter]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hfilt : ((univ.filter fun S : Finset β => J ⊆ S).filter fun S => supplied f ⊆ S) =
      univ.filter fun S => J ∪ supplied f ⊆ S := by
    ext S; simp [union_subset_iff]
  rw [hfilt, card_supersets_charTwo]
  split_ifs <;> simp

/-- **The cube-sum lemma**: `∑_{x ∈ F_2^β} ∏_k (α_{k0} + ∑_v α_{kv} x_v)` is the
sum over assignments `f` of a constant or a bit to every factor, in which every bit occurs, of
`∏_k α_k(f k)`.  This is the surjective-assignment form of formula (A). -/
theorem cubeSum_eq (α : κ → Option β → K) :
    ∑ S : Finset β, ∏ k, affVal α k S =
      ∑ f ∈ univ.filter (fun f : κ → Option β => ∀ v, ∃ k, f k = some v), ∏ k, α k (f k) := by
  have := cubeSum_pinned α ∅
  simp only [empty_subset, filter_true, empty_union] at this
  rw [this]
  apply sum_congr _ (fun _ _ => rfl)
  ext f
  simp only [mem_filter, mem_univ, true_and, supplied, eq_univ_iff_forall]

end Autarkies
