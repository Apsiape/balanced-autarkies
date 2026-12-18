import Autarkies.Lift

/-!
# Identity (C): the homogenized block polynomial lies in `𝒱_{2s}(D)`

See `Autarkies.Lift` for the tree coordinates.
-/

namespace Autarkies

open Finset MvPolynomial

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

namespace Block

variable {R : Rows ι V} (β : Block R) (K : Type*) [CommRing K] [CharP K 2]

/-- The homogenized weights `W_c(t)`: on a surplus row `j`, weight one on the
chosen pair `c j` and zero elsewhere; on a primary row `i`, weight `∏_{a ∈ N_i, pr a ≠ e} t_a` on
the pair `e` (so `∏_{a ∈ N_i} t_a` on the tree pair). -/
noncomputable def hweight (c : ι → Finset V) : ι × Finset V → MvPolynomial (Fin β.nw) K :=
  fun p => if p.1 ∈ β.surp then (if p.2 = c p.1 then 1 else 0)
    else ∏ a ∈ β.Nb p.1, (if β.pr a = p.2 then 1 else X a)

/-- `G_c(t)`, the block polynomial at the homogenized weights: the polynomial of identity (C). -/
noncomputable def Gc (c : ι → Finset V) : MvPolynomial (Fin β.nw) K :=
  bind₁ (β.hweight K c) (blockPoly K β)

/-- The matrix `D = R A` of Section 3.2: entry `(a', a)` is the change of the
disagreement of the non-tree pair `a` when the lifted bit `a'` is switched on, i.e. the
coefficient of the tree coordinate of the block of `a'` in the pair `a`. -/
noncomputable def liftD : Matrix (Fin β.nw) (Fin β.nw) (ZMod 2) := fun a' a =>
  pairDis R (β.blk a) (β.pr a) (ind (β.Xs {a'})) + pairDis R (β.blk a) (β.pr a) (ind (β.Xs ∅))

/-- The constant terms of the lifted main factors. -/
noncomputable def liftκ : Fin β.nw → ZMod 2 := fun a =>
  pairDis R (β.blk a) (β.pr a) (ind (β.Xs ∅))

/-- The coefficients of the lifted surplus factors. -/
noncomputable def liftγ (c : ι → Finset V) : β.surp → Option (Fin β.nw) → ZMod 2
  | j, none => pairDis R j (c j) (ind (β.Xs ∅))
  | j, some a' => pairDis R j (c j) (ind (β.Xs {a'})) + pairDis R j (c j) (ind (β.Xs ∅))

lemma bind₁_hfac (c : ι → Finset V) (i : ι) (x : V → ZMod 2) :
    bind₁ (β.hweight K c) (hfac K R i x) =
      ∑ e ∈ pairs R i, β.hweight K c (i, e) * C (castZ2 K (pairDis R i e x)) := by
  simp [hfac, map_sum, bind₁_X_right]

lemma bind₁_hfac_surp (c : ι → Finset V) {j : ι} (hj : j ∈ β.surp) (hc : c j ∈ pairs R j)
    (x : V → ZMod 2) :
    bind₁ (β.hweight K c) (hfac K R j x) = C (castZ2 K (pairDis R j (c j) x)) := by
  rw [bind₁_hfac]
  simp only [hweight, hj, ite_true, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq' (pairs R j) (c j)]; simp [hc]

lemma bind₁_hfac_prim (c : ι → Finset V) {i : ι} (hi : i ∈ β.prim) (x : V → ZMod 2) :
    bind₁ (β.hweight K c) (hfac K R i x) =
      (∏ a ∈ β.Nb i, (X a : MvPolynomial (Fin β.nw) K)) *
          C (castZ2 K (pairDis R i (β.tree i) x)) +
        ∑ a ∈ β.Nb i, (∏ a' ∈ (β.Nb i).erase a, (X a' : MvPolynomial (Fin β.nw) K)) *
          C (castZ2 K (pairDis R (β.blk a) (β.pr a) x)) := by
  have hns : i ∉ β.surp := fun h => disjoint_left.1 β.disj hi h
  rw [bind₁_hfac, ← insert_erase (β.tree_mem_pairs hi), sum_insert (notMem_erase _ _),
    ← β.image_pr_Nb hi, sum_image (β.pr_injOn i)]
  congr 1
  · simp only [hweight, hns, ite_false]
    congr 1
    refine prod_congr rfl fun a ha => ?_
    rw [ite_eq_right_iff.2 (fun h => absurd h ?_)]
    rw [← β.mem_Nb.1 ha]; exact β.pr_ne a
  · refine sum_congr rfl fun a ha => ?_
    simp only [hweight, hns, ite_false, β.mem_Nb.1 ha]
    congr 1
    rw [← prod_erase_mul _ _ ha]
    simp only [ite_true, mul_one]
    refine prod_congr rfl fun a' ha' => ?_
    rw [ite_eq_right_iff.2 (fun h => absurd h ?_)]
    intro h
    exact (ne_of_mem_erase ha') (β.pr_injOn i (mem_of_mem_erase ha') ha h)

/-- The lifted factor of the non-tree weight `a` at the cube point `Z`, the tree coordinates
being given by the assignment `S`. -/
noncomputable def liftFac (Z : Finset (Fin β.nw)) (S : Finset V) (a : Fin β.nw) :
    MvPolynomial (Fin β.nw) K :=
  if a ∈ Z then X a + C (castZ2 K (pairDis R (β.blk a) (β.pr a) (ind S)))
  else C (castZ2 K (pairDis R (β.blk a) (β.pr a) (ind S)))

/-- The product of the primary factors, lifted to the cube of the non-tree weights
(`row_lift` in every primary row, then `prod_sum_powerset_disjoint`). -/
lemma prim_prod_lift (c : ι → Finset V) (S : Finset V) :
    ∏ i ∈ β.prim, bind₁ (β.hweight K c) (hfac K R i (ind S)) =
      ∑ Z : Finset (Fin β.nw), (∏ a, β.liftFac K Z S a) *
        C (castZ2 K (∏ i ∈ β.prim, (pairDis R i (β.tree i) (ind S) +
          ((β.Nb i).card : ZMod 2) + ((Z ∩ β.Nb i).card : ZMod 2)))) := by
  rw [prod_congr rfl fun i hi => β.bind₁_hfac_prim K c hi (ind S)]
  have hrow : ∀ i ∈ β.prim,
      (∏ a ∈ β.Nb i, (X a : MvPolynomial (Fin β.nw) K)) *
          C (castZ2 K (pairDis R i (β.tree i) (ind S))) +
        ∑ a ∈ β.Nb i, (∏ a' ∈ (β.Nb i).erase a, (X a' : MvPolynomial (Fin β.nw) K)) *
          C (castZ2 K (pairDis R (β.blk a) (β.pr a) (ind S))) =
      ∑ Z ∈ (β.Nb i).powerset, (∏ a ∈ β.Nb i, β.liftFac K Z S a) *
        (C (castZ2 K (pairDis R i (β.tree i) (ind S))) + ((β.Nb i).card : MvPolynomial _ K) +
          (Z.card : MvPolynomial _ K)) := fun i _ => by
    rw [row_lift]; rfl
  rw [prod_congr rfl hrow, prod_sum_powerset_disjoint β.Nb _ β.prim β.Nb_disjoint,
    β.biUnion_Nb, powerset_univ]
  refine sum_congr rfl fun Z _ => ?_
  rw [prod_mul_distrib]
  congr 1
  · have h1 : ∀ i ∈ β.prim, ∏ a ∈ β.Nb i, β.liftFac K (Z ∩ β.Nb i) S a =
        ∏ a ∈ β.Nb i, β.liftFac K Z S a := fun i _ => prod_congr rfl fun a ha => by
      simp only [liftFac, mem_inter, ha, and_true]
    rw [prod_congr rfl h1, ← prod_biUnion (fun i hi j hj hij => β.Nb_disjoint i hi j hj hij),
      β.biUnion_Nb]
  · rw [map_prod, map_prod]
    refine prod_congr rfl fun i _ => ?_
    simp [map_add, map_natCast]

/-- Only `S = X(Z)` survives the sum over the block cube. -/
lemma sum_S_lift (c : ι → Finset V) (Z : Finset (Fin β.nw)) :
    ∑ S ∈ β.bits.powerset, (∏ a, β.liftFac K Z S a) *
        C (castZ2 K (∏ i ∈ β.prim, (pairDis R i (β.tree i) (ind S) +
          ((β.Nb i).card : ZMod 2) + ((Z ∩ β.Nb i).card : ZMod 2)))) *
        ∏ j ∈ β.surp, C (castZ2 K (pairDis R j (c j) (ind S))) =
      (∏ a, β.liftFac K Z (β.Xs Z) a) *
        ∏ j ∈ β.surp, C (castZ2 K (pairDis R j (c j) (ind (β.Xs Z)))) := by
  have key : ∀ S : Finset V, (∀ i ∈ β.prim, pairDis R i (β.tree i) (ind S) +
      ((β.Nb i).card : ZMod 2) + ((Z ∩ β.Nb i).card : ZMod 2) = 1) ↔
      ∀ i ∈ β.prim, pairDis R i (β.tree i) (ind S) = β.target Z i := by
    intro S
    refine forall₂_congr fun i _ => ?_
    simp only [target]
    constructor
    · intro h; rw [← h]
      have h1 := zmod2_add_self ((β.Nb i).card : ZMod 2)
      have h2 := zmod2_add_self ((Z ∩ β.Nb i).card : ZMod 2)
      linear_combination -h1 - h2
    · intro h; rw [h]
      have h1 := zmod2_add_self ((β.Nb i).card : ZMod 2)
      have h2 := zmod2_add_self ((Z ∩ β.Nb i).card : ZMod 2)
      linear_combination h1 + h2
  rw [sum_eq_single (β.Xs Z)]
  · have hall := (key _).2 (β.Xs_spec Z)
    rw [prod_zmod2_eq, if_pos hall]; simp
  · intro S hS hne
    have : ¬ ∀ i ∈ β.prim, pairDis R i (β.tree i) (ind S) +
        ((β.Nb i).card : ZMod 2) + ((Z ∩ β.Nb i).card : ZMod 2) = 1 := fun h =>
      hne (β.Xs_unique (mem_powerset.1 hS) ((key S).1 h))
    rw [prod_zmod2_eq]; simp [this]
  · intro h; exact absurd (mem_powerset.2 (β.Xs_sub Z)) h

lemma affVal_main (c : ι → Finset V) (Z : Finset (Fin β.nw)) (a : Fin β.nw) :
    affVal (mainSurpCoeff ((β.liftD).map (castZ2 K)) (fun a => castZ2 K (β.liftκ a))
      (fun j o => castZ2 K (β.liftγ c j o))) (Sum.inl a) Z = β.liftFac K Z (β.Xs Z) a := by
  have he : β.pr a ⊆ β.vars := β.pairs_sub_vars (β.prim_sub_rows (β.blk_mem a)) (β.pr_mem a)
  simp only [affVal, mainSurpCoeff, Bm_apply, Matrix.map_apply, sum_add_distrib, liftκ, liftD,
    liftFac]
  rw [β.pairDis_Xs (β.blk a) (β.pr a) he Z, sum_ite_eq' Z a]
  simp only [map_add, map_sum]
  split_ifs <;> ring

lemma affVal_surp (c : ι → Finset V) (hc : ∀ j ∈ β.surp, c j ∈ pairs R j)
    (Z : Finset (Fin β.nw)) (j : β.surp) :
    affVal (mainSurpCoeff ((β.liftD).map (castZ2 K)) (fun a => castZ2 K (β.liftκ a))
      (fun j o => castZ2 K (β.liftγ c j o))) (Sum.inr j) Z =
      C (castZ2 K (pairDis R j (c j) (ind (β.Xs Z)))) := by
  have he : c j ⊆ β.vars := β.pairs_sub_vars (β.surp_sub_rows j.2) (hc j j.2)
  simp only [affVal, mainSurpCoeff, liftγ]
  rw [β.pairDis_Xs j (c j) he Z]
  simp [map_add, map_sum]

/-- **The lift** (Sections 3.2-3.3): the block polynomial at the homogenized weights equals the
cube sum of the columns of `B(t) = D + diag t` (with constants) and of the `s` surplus factors,
for the matrix `D = liftD` of tree coordinates. -/
theorem Gc_eq_groupedCube (c : ι → Finset V) (hc : ∀ j ∈ β.surp, c j ∈ pairs R j) :
    β.Gc K c = groupedCube ((β.liftD).map (castZ2 K)) (fun a => castZ2 K (β.liftκ a))
      (fun j o => castZ2 K (β.liftγ c j o)) := by
  unfold Gc blockPoly groupedCube
  rw [map_sum]
  simp_rw [map_prod]
  have hS : ∀ S ∈ β.bits.powerset, ∏ i ∈ β.rows, bind₁ (β.hweight K c) (hfac K R i (ind S)) =
      ∑ Z : Finset (Fin β.nw), (∏ a, β.liftFac K Z S a) *
        C (castZ2 K (∏ i ∈ β.prim, (pairDis R i (β.tree i) (ind S) +
          ((β.Nb i).card : ZMod 2) + ((Z ∩ β.Nb i).card : ZMod 2)))) *
        ∏ j ∈ β.surp, C (castZ2 K (pairDis R j (c j) (ind S))) := by
    intro S _
    rw [Block.rows, prod_union β.disj, β.prim_prod_lift K c S, sum_mul]
    refine sum_congr rfl fun Z _ => ?_
    congr 1
    exact prod_congr rfl fun j hj => β.bind₁_hfac_surp K c hj (hc j hj) (ind S)
  rw [sum_congr rfl hS, sum_comm]
  refine sum_congr rfl fun Z _ => ?_
  rw [β.sum_S_lift K c Z, Fintype.prod_sum_type]
  congr 1
  · exact prod_congr rfl fun a _ => (β.affVal_main K c Z a).symm
  · rw [← prod_coe_sort β.surp]
    exact prod_congr rfl fun j _ => (β.affVal_surp K c hc Z j).symm

/-- **Identity (C)**, in the form used: for every choice `c` of one pair per
surplus row, the polynomial `G_c` lies in the span of complementary minors of
`B(t) = D + diag(t)` with at most `2s` deletions, `s` the number of surplus rows. -/
theorem Gc_mem_atomSpan (c : ι → Finset V) (hc : ∀ j ∈ β.surp, c j ∈ pairs R j) :
    β.Gc K c ∈ atomSpan ((β.liftD).map (castZ2 K)) (2 * β.surp.card) := by
  rw [β.Gc_eq_groupedCube K c hc]
  have := grouping_mem_atomSpan ((β.liftD).map (castZ2 K)) (fun a => castZ2 K (β.liftκ a))
    (fun j o => castZ2 K (β.liftγ c j o))
  simpa using this

/-- **Identity (C)**, `G_c ∈ 𝒱_{2s}(D)` with `𝒱_d` exactly as in Theorem B. -/
theorem Gc_mem_Vspace {F : Type*} [Field F] [CharP F 2] (c : ι → Finset V)
    (hc : ∀ j ∈ β.surp, c j ∈ pairs R j) :
    β.Gc F c ∈ TB.Vspace ((β.liftD).map (castZ2 F)) (2 * β.surp.card) :=
  atomSpan_le_Vspace _ _ (β.Gc_mem_atomSpan F c hc)

end Block

end Autarkies
