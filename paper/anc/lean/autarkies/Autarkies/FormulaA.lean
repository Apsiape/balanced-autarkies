import Autarkies.CubeSum
import Mathlib.Order.Partition.Finpartition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.CharP.Two

/-!
# Formula (A) (Section 3.2)

`P_* = ∑_{C, π} (∏_{i ∈ C} α_{i0}) det [∏_{i ∈ G} α_{iv}]_{v ∈ [r], G ∈ π}`, where `C` ranges over
the sets of constant suppliers and `π` over the partitions of the other factors into exactly `r`
nonempty groups.  The determinant needs an enumeration of the groups by the bits; in
characteristic two it does not depend on it ("signs disappear"), and the theorem holds
for every choice of enumerations `e`.
-/

namespace Autarkies

open Finset

variable {κ β K : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [CommRing K]
  [CharP K 2]

/-- The matrix of formula (A): row `v` (a bit), column `w` (the group `e w`), entry
`∏_{i ∈ e w} α_{iv}`. -/
def groupMatrix (α : κ → Option β → K) {s : Finset κ} (π : Finpartition s) (e : β ≃ π.parts) :
    Matrix β β K :=
  Matrix.of fun v w => ∏ i ∈ (e w : Finset κ), α i (some v)

section Fibers

variable (f : κ → Option β)

/-- The constant suppliers of an assignment. -/
def noneSet : Finset κ := univ.filter fun i => f i = none

/-- The factors supplying the bit `v`. -/
def fib (v : β) : Finset κ := univ.filter fun i => f i = some v

/-- The groups of an assignment: its nonempty fibers over the bits. -/
def fibParts : Finset (Finset κ) := (univ.image (fib f)).filter Finset.Nonempty

lemma mem_fib {v : β} {i : κ} : i ∈ fib f v ↔ f i = some v := by simp [fib]

lemma mem_noneSet {i : κ} : i ∈ noneSet f ↔ f i = none := by simp [noneSet]

/-- The groups of an assignment partition the non-constant factors. -/
def fibPartition : Finpartition (noneSet f)ᶜ :=
  Finpartition.ofExistsUnique (fibParts f)
    (by
      intro p hp i hi
      obtain ⟨hp1, -⟩ := mem_filter.1 hp
      obtain ⟨v, -, rfl⟩ := mem_image.1 hp1
      rw [mem_compl, mem_noneSet, (mem_fib f).1 hi]; simp)
    (by
      intro i hi
      rw [mem_compl, mem_noneSet] at hi
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hi
      refine ⟨fib f v, ⟨mem_filter.2 ⟨mem_image_of_mem _ (mem_univ v), ⟨i, (mem_fib f).2 hv⟩⟩,
        (mem_fib f).2 hv⟩, ?_⟩
      rintro t ⟨ht, hit⟩
      obtain ⟨w, -, rfl⟩ := mem_image.1 (mem_filter.1 ht).1
      rw [mem_fib, hv, Option.some.injEq] at hit
      rw [hit])
    (by simp [fibParts])

lemma fibPartition_parts : (fibPartition f).parts = fibParts f := rfl

end Fibers

lemma sign_smul_charTwo' {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (σ : Equiv.Perm ι') (x : K) :
    Equiv.Perm.sign σ • x = x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
  · rw [h, Units.neg_smul, one_smul, CharTwo.neg_eq]

section Fixed

variable (α : κ → Option β → K) (C : Finset κ) (π : Finpartition Cᶜ)

/-- The assignments with constant suppliers `C` and groups `π`. -/
def fiberSet : Finset (κ → Option β) :=
  univ.filter fun f => (∀ v, ∃ k, f k = some v) ∧ noneSet f = C ∧ fibParts f = π.parts

lemma card_parts_of_mem_fiberSet {f : κ → Option β} (hf : f ∈ fiberSet C π) :
    π.parts.card = Fintype.card β := by
  obtain ⟨hs, -, hp⟩ := (mem_filter.1 hf).2
  rw [← hp, fibParts]
  have himg : (univ.image (fib f)).filter Finset.Nonempty = univ.image (fib f) :=
    filter_true_of_mem fun t ht => by
      obtain ⟨v, -, rfl⟩ := mem_image.1 ht
      obtain ⟨k, hk⟩ := hs v; exact ⟨k, (mem_fib f).2 hk⟩
  rw [himg, card_image_of_injective _ ?_, card_univ]
  intro v w hvw
  obtain ⟨k, hk⟩ := hs v
  have : k ∈ fib f w := hvw ▸ (mem_fib f).2 hk
  rw [mem_fib, hk, Option.some.injEq] at this
  exact this

variable {C π} (e : β ≃ π.parts)

/-- The group index of a non-constant factor. -/
noncomputable def grp (i : κ) (hi : i ∈ Cᶜ) : β := e.symm ⟨π.part i, π.part_mem.2 hi⟩

lemma grp_eq_iff {i : κ} (hi : i ∈ Cᶜ) (w : β) : grp e i hi = w ↔ i ∈ (e w : Finset κ) := by
  rw [grp, Equiv.symm_apply_eq, Subtype.ext_iff]
  exact π.part_eq_iff_mem (e w).2

lemma mem_compl_of_mem_e {w : β} {i : κ} (hi : i ∈ (e w : Finset κ)) : i ∈ Cᶜ :=
  π.le (e w).2 hi

/-- The assignment attached to a bijection between groups and bits. -/
noncomputable def fσ (σ : Equiv.Perm β) : κ → Option β := fun i =>
  if hi : i ∈ Cᶜ then some (σ (grp e i hi)) else none

lemma fσ_of_mem {σ : Equiv.Perm β} {w : β} {i : κ} (hi : i ∈ (e w : Finset κ)) :
    fσ e σ i = some (σ w) := by
  have hc := mem_compl_of_mem_e e hi
  simp only [fσ, hc, dite_true, (grp_eq_iff e hc w).2 hi]

lemma fib_fσ (σ : Equiv.Perm β) (v : β) : fib (fσ e σ) v = (e (σ.symm v) : Finset κ) := by
  ext i
  rw [mem_fib]
  constructor
  · intro h
    by_cases hc : i ∈ Cᶜ
    · simp only [fσ, hc, dite_true, Option.some.injEq] at h
      rw [← grp_eq_iff e hc, ← h, Equiv.symm_apply_apply]
    · simp [fσ, hc] at h
  · intro h
    rw [fσ_of_mem e h, Equiv.apply_symm_apply]

lemma fσ_mem (σ : Equiv.Perm β) : fσ e σ ∈ fiberSet C π := by
  refine mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts (e (σ.symm v)).2
    exact ⟨i, by rw [fσ_of_mem e hi, Equiv.apply_symm_apply]⟩
  · ext i
    rw [mem_noneSet]
    by_cases hc : i ∈ Cᶜ
    · simp only [fσ, hc, dite_true, reduceCtorEq, false_iff]; simpa using hc
    · simp only [fσ, hc, dite_false, true_iff]; simpa using hc
  · ext G
    simp only [fibParts, mem_filter, mem_image, mem_univ, true_and, fib_fσ]
    constructor
    · rintro ⟨⟨v, rfl⟩, -⟩; exact (e (σ.symm v)).2
    · intro hG
      refine ⟨⟨σ (e.symm ⟨G, hG⟩), by simp⟩, ?_⟩
      exact π.nonempty_of_mem_parts hG

lemma prod_fσ (σ : Equiv.Perm β) :
    ∏ k, α k (fσ e σ k) = (∏ i ∈ C, α i none) * ∏ w, ∏ i ∈ (e w : Finset κ), α i (some (σ w)) := by
  rw [← prod_mul_prod_compl C]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have : i ∉ Cᶜ := by simpa using hi
    simp [fσ, this]
  · rw [prod_congr π.biUnion_parts.symm (fun _ _ => rfl), prod_biUnion π.disjoint,
      ← prod_coe_sort π.parts, ← e.prod_comp]
    refine prod_congr rfl fun w _ => prod_congr rfl fun i hi => ?_
    rw [fσ_of_mem e hi]

/-- Formula (A) for one pair `(C, π)`: the assignments with constant suppliers `C` and groups
`π` contribute `(∏_{i ∈ C} α_{i0}) det [∏_{i ∈ G} α_{iv}]`. -/
lemma sum_fiberSet :
    ∑ f ∈ fiberSet C π, ∏ k, α k (f k) =
      (∏ i ∈ C, α i none) * (groupMatrix α π e).det := by
  rw [Matrix.det_apply, mul_sum]
  simp_rw [sign_smul_charTwo']
  symm
  refine sum_bij (fun σ _ => fσ e σ) (fun σ _ => fσ_mem e σ) ?_ ?_ ?_
  · intro σ _ τ _ h
    ext w
    obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts (e w).2
    have := congrFun h i
    rw [fσ_of_mem e hi, fσ_of_mem e hi, Option.some.injEq] at this
    rw [this]
  · intro f hf
    obtain ⟨hs, hC, hp⟩ := (mem_filter.1 hf).2
    have hex : ∀ w, ∃ v, fib f v = (e w : Finset κ) := by
      intro w
      have : (e w : Finset κ) ∈ fibParts f := by rw [hp]; exact (e w).2
      obtain ⟨v, -, hv⟩ := mem_image.1 (mem_filter.1 this).1
      exact ⟨v, hv⟩
    choose g hg using hex
    have hginj : Function.Injective g := by
      intro w w' h
      apply e.injective
      apply Subtype.ext
      rw [← hg w, ← hg w', h]
    let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj)
    refine ⟨σ, mem_univ _, ?_⟩
    funext i
    by_cases hc : i ∈ Cᶜ
    · have hiw : i ∈ (e (grp e i hc) : Finset κ) := (grp_eq_iff e hc _).1 rfl
      rw [fσ_of_mem e hiw]
      have : i ∈ fib f (g (grp e i hc)) := by rw [hg]; exact hiw
      rw [(mem_fib f).1 this]; rfl
    · have hiC : i ∈ C := by simpa using hc
      rw [← hC, mem_noneSet] at hiC
      simp [fσ, hc, hiC]
  · intro σ _
    rw [prod_fσ]
    rfl

end Fixed

/-- **Formula (A)**.  For affine factors `α_{k0} + ∑_v α_{kv} x_v` over a
commutative ring of characteristic two,
`∑_{x ∈ F_2^β} ∏_k (α_{k0} + ∑_v α_{kv} x_v) = ∑_{C} ∑_{π} (∏_{i ∈ C} α_{i0}) det [∏_{i ∈ G} α_{iv}]`,
where `C` ranges over the subsets of factors (the constant suppliers), `π` over the partitions of
the remaining factors, and only partitions into exactly `|β|` groups contribute; the groups of
`π` are enumerated by the bits through an arbitrary bijection `e C π` (the determinant does not
depend on it in characteristic two). -/
theorem formulaA (α : κ → Option β → K)
    (e : ∀ (C : Finset κ) (π : Finpartition Cᶜ), π.parts.card = Fintype.card β → (β ≃ π.parts)) :
    ∑ S : Finset β, ∏ k, affVal α k S =
      ∑ C : Finset κ, ∑ π : Finpartition Cᶜ,
        if h : π.parts.card = Fintype.card β then
          (∏ i ∈ C, α i none) * (groupMatrix α π (e C π h)).det
        else 0 := by
  rw [cubeSum_eq]
  rw [← sum_fiberwise_of_maps_to (g := noneSet) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun C _ => ?_
  -- group by the partitions
  rw [← sum_fiberwise_of_maps_to (g := fibParts)
    (t := (univ : Finset (Finpartition Cᶜ)).image fun π => π.parts) ?_]
  · rw [sum_image (fun π _ π' _ h => Finpartition.ext h)]
    refine sum_congr rfl fun π _ => ?_
    have hset : ((univ.filter fun f : κ → Option β => ∀ v, ∃ k, f k = some v).filter
        (fun f => noneSet f = C)).filter (fun f => fibParts f = π.parts) = fiberSet C π := by
      ext f; simp [fiberSet, and_assoc]
    rw [hset]
    split_ifs with h
    · exact sum_fiberSet α (e C π h)
    · rw [sum_eq_zero]
      intro f hf
      exact absurd (card_parts_of_mem_fiberSet C π hf) h
  · intro f hf
    obtain ⟨-, hC⟩ := mem_filter.1 hf
    exact mem_image.2 ⟨(fibPartition f).copy (by rw [hC]), mem_univ _, rfl⟩

end Autarkies
