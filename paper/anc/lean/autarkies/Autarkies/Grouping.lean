import Autarkies.Minors

/-!
# Grouping a cube sum into complementary minors (Sections 3.1-3.3, the count `2s`)

Consider a cube sum over `F_2^N` of `|N|` *main* affine factors whose linear parts are the
columns of `B(t) = D + diag(t)` (with constant terms `κ`) and `s = |Su|` *surplus* affine factors
with constant coefficients `γ`.  Expanding by the cube-sum lemma, every term is an assignment of
a constant or a bit to each factor in which every bit occurs.  Call a main factor *free* if it is
the only factor supplying its bit, and *exceptional* otherwise.  Grouping the
assignments by their exceptional part, the free factors range over all bijections onto the
remaining bits and produce one complementary minor; the remaining weights of the
exceptional factors produce products of diagonal variables that are absorbed by `tAbsorb`.  At
most `2s` bits are used by exceptional and surplus factors, so:

`grouping_mem_atomSpan`: the cube sum lies in the span of complementary minors of `B(t)` with at
most `2s` deletions.
-/

namespace Autarkies

open Finset MvPolynomial

variable {N Su K : Type*} [Fintype N] [DecidableEq N] [Fintype Su] [DecidableEq Su]
  [CommRing K] [CharP K 2]

/-- The coefficient table of the main factors (columns of `B(t)` plus constants `κ`) and the
surplus factors (constant coefficients `γ`). -/
noncomputable def mainSurpCoeff (D : Matrix N N K) (κ : N → K) (γ : Su → Option N → K) :
    N ⊕ Su → Option N → MvPolynomial N K
  | Sum.inl e, none => C (κ e)
  | Sum.inl e, some w => Bm D w e
  | Sum.inr j, o => C (γ j o)

/-- The cube sum `∑_{x ∈ F_2^N} ∏_{e ∈ N} (B(t)_{·e} · x + κ_e) ∏_{j ∈ Su} (γ_j · x + γ_{j0})`. -/
noncomputable def groupedCube (D : Matrix N N K) (κ : N → K) (γ : Su → Option N → K) :
    MvPolynomial N K :=
  ∑ S : Finset N, ∏ k, affVal (mainSurpCoeff D κ γ) k S

section Free

variable (f : N ⊕ Su → Option N)

/-- A main factor is free if it supplies a bit that no other factor supplies. -/
def IsFree (e : N) : Prop := ∃ w, f (Sum.inl e) = some w ∧ ∀ k, f k = some w → k = Sum.inl e

open Classical in
/-- The free main factors. -/
noncomputable def freeSet : Finset N := univ.filter (IsFree f)

open Classical in
/-- The exceptional part of an assignment: free factors are masked out. -/
noncomputable def maskA : N ⊕ Su → Option N :=
  Sum.elim (fun e => if e ∈ freeSet f then none else f (Sum.inl e)) (fun j => f (Sum.inr j))

/-- The key of an assignment: its free set and its exceptional part. -/
noncomputable def keyA : Finset N × (N ⊕ Su → Option N) := (freeSet f, maskA f)

end Free

/-- Surjective assignments: every bit is supplied. -/
def SurjA (f : N ⊕ Su → Option N) : Prop := ∀ v, ∃ k, f k = some v

lemma mem_freeSet {f : N ⊕ Su → Option N} {e : N} : e ∈ freeSet f ↔ IsFree f e := by
  classical
  simp [freeSet]

lemma maskA_inl_of_mem {f : N ⊕ Su → Option N} {e : N} (h : e ∈ freeSet f) :
    maskA f (Sum.inl e) = none := by
  classical
  simp [maskA, h]

lemma maskA_of_not {f : N ⊕ Su → Option N} {k : N ⊕ Su}
    (h : ∀ e, k = Sum.inl e → e ∉ freeSet f) : maskA f k = f k := by
  classical
  rcases k with e | j
  · simp [maskA, h e rfl]
  · simp [maskA]

/-- The free factors of a surjective assignment supply distinct bits outside those supplied by
the exceptional part. -/
lemma free_value {f : N ⊕ Su → Option N} {e : N} (he : e ∈ freeSet f) :
    ∃ w, f (Sum.inl e) = some w ∧ w ∉ supplied (maskA f) ∧
      ∀ k, f k = some w → k = Sum.inl e := by
  obtain ⟨w, hw, huniq⟩ := mem_freeSet.1 he
  refine ⟨w, hw, fun hws => ?_, huniq⟩
  obtain ⟨k, hk⟩ := mem_supplied.1 hws
  by_cases hkf : ∃ e', k = Sum.inl e' ∧ e' ∈ freeSet f
  · obtain ⟨e', rfl, he'⟩ := hkf
    rw [maskA_inl_of_mem he'] at hk; simp at hk
  · push Not at hkf
    rw [maskA_of_not hkf] at hk
    have := huniq k hk
    subst this
    exact hkf e rfl he

/-- The bits supplied by the exceptional part of a surjective assignment: at most `2s`
(`|C| + ∑ (|G| - 1) = s` and `|G| ≤ 2(|G| - 1)` for `|G| ≥ 2`). -/
lemma card_supplied_maskA_le {f : N ⊕ Su → Option N} (hf : SurjA f) :
    (supplied (maskA f)).card ≤ 2 * Fintype.card Su := by
  classical
  -- bits hit at least twice, and bits hit by a surplus factor
  set fib : N → Finset (N ⊕ Su) := fun w => univ.filter fun k => f k = some w
  set W2 := univ.filter fun w : N => 2 ≤ (fib w).card
  set Ws := (univ : Finset Su).biUnion fun j => (f (Sum.inr j)).toFinset
  have hsub : supplied (maskA f) ⊆ W2 ∪ Ws := by
    intro w hw
    obtain ⟨k, hk⟩ := mem_supplied.1 hw
    rcases k with e | j
    · have he : e ∉ freeSet f := by intro he; rw [maskA_inl_of_mem he] at hk; simp at hk
      rw [maskA_of_not (fun e' h => by cases h; exact he)] at hk
      -- `e` is not free, so `w` is supplied twice
      refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      by_contra hlt
      push Not at hlt
      apply he
      refine mem_freeSet.2 ⟨w, hk, fun k hk' => ?_⟩
      have h1 : Sum.inl e ∈ fib w := mem_filter.2 ⟨mem_univ _, hk⟩
      have h2 : k ∈ fib w := mem_filter.2 ⟨mem_univ _, hk'⟩
      by_contra hne
      have : ({k, Sum.inl e} : Finset (N ⊕ Su)) ⊆ fib w := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := card_le_card this
      rw [card_pair hne] at this; omega
    · refine mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _, ?_⟩)
      simp only [maskA, Sum.elim_inr] at hk
      simp [hk]
  have hWs : Ws.card ≤ Fintype.card Su := by
    refine card_biUnion_le.trans ?_
    calc ∑ j, ((f (Sum.inr j)).toFinset).card ≤ ∑ _j : Su, 1 :=
          sum_le_sum fun j _ => by cases f (Sum.inr j) <;> simp
      _ = Fintype.card Su := by simp
  -- `∑_w |fib w| ≤ |N| + |Su|` and `|fib w| ≥ 1`
  have hsum : ∑ w, (fib w).card ≤ Fintype.card N + Fintype.card Su := by
    have : ∑ w, (fib w).card = ∑ k : N ⊕ Su, ∑ w, (if f k = some w then 1 else 0) := by
      simp_rw [fib, card_eq_sum_ones, sum_filter]
      exact sum_comm
    rw [this]
    calc ∑ k : N ⊕ Su, ∑ w, (if f k = some w then 1 else 0) ≤ ∑ _k : N ⊕ Su, 1 := by
          refine sum_le_sum fun k _ => ?_
          cases h : f k with
          | none => simp
          | some v => simp [Option.some.injEq]
      _ = Fintype.card N + Fintype.card Su := by simp
  have hlow : Fintype.card N + W2.card ≤ ∑ w, (fib w).card := by
    have : ∀ w, 1 + (if w ∈ W2 then 1 else 0) ≤ (fib w).card := by
      intro w
      obtain ⟨k, hk⟩ := hf w
      have h1 : 1 ≤ (fib w).card := card_pos.2 ⟨k, mem_filter.2 ⟨mem_univ _, hk⟩⟩
      split_ifs with h
      · exact (mem_filter.1 h).2
      · omega
    calc Fintype.card N + W2.card = ∑ w, (1 + if w ∈ W2 then 1 else 0) := by
          rw [sum_add_distrib, sum_boole]; simp
      _ ≤ _ := sum_le_sum fun w _ => this w
  have := (card_le_card hsub).trans (card_union_le W2 Ws)
  omega

/-- A product of diagonal-type factors `C a_e + [δ_e] t_e`, with each `δ_e` forcing `e` to be a
deleted row and a deleted column, times an atom, stays in the span of atoms. -/
lemma prod_diag_mul_atom_mem (D : Matrix N N K) {d : ℕ} {Φ J : Finset N}
    (hsq : Φ.card + J.card ≤ Fintype.card N) (hd : J.card ≤ d) (T : Finset N) (a : N → K)
    (δ : N → Prop) [DecidablePred δ] (hδ : ∀ e ∈ T, δ e → e ∈ J \ Φ) :
    (∏ e ∈ T, ((if δ e then X e else 0) + C (a e))) * atom D Φ J ∈ atomSpan D d := by
  rw [prod_add, sum_mul]
  refine Submodule.sum_mem _ fun Z hZ => ?_
  rw [mem_powerset] at hZ
  by_cases hall : ∀ e ∈ Z, δ e
  · have h1 : ∏ e ∈ Z, (if δ e then (X e : MvPolynomial N K) else 0) = ∏ e ∈ Z, X e :=
      prod_congr rfl fun e he => by simp [hall e he]
    have h2 : ∏ e ∈ T \ Z, (C (a e) : MvPolynomial N K) = C (∏ e ∈ T \ Z, a e) := by
      rw [map_prod]
    rw [h1, h2, mul_comm (∏ e ∈ Z, X e), mul_assoc, ← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ (tAbsorb D d Z Φ J hsq hd fun e he => hδ e (hZ he) (hall e he))
  · push Not at hall
    obtain ⟨e, he, hne⟩ := hall
    rw [prod_eq_zero he (by simp [hne]), zero_mul, zero_mul]
    exact Submodule.zero_mem _

/-- Keep the values of the free factors `Φ`; forget everything else. -/
def restrictA (Φ : Finset N) (f : N ⊕ Su → Option N) : N → Option N :=
  fun e => if e ∈ Φ then f (Sum.inl e) else none

/-- Glue new values on `Φ` to a fixed exceptional part `g`. -/
def glueA (Φ : Finset N) (g : N ⊕ Su → Option N) (f' : N → Option N) : N ⊕ Su → Option N :=
  Sum.elim (fun e => if e ∈ Φ then f' e else g (Sum.inl e)) (fun j => g (Sum.inr j))

/-- **Grouping into complementary minors** (Section 3.3, using the count in Section 3.1).  The cube sum of the `|N|` main
factors (columns of `B(t) = D + diag t`, arbitrary constants) and `s = |Su|` surplus factors
(arbitrary constant coefficients) lies in the span of complementary minors of `B(t)` with at most
`2s` deleted rows and as many deleted columns. -/
theorem grouping_mem_atomSpan (D : Matrix N N K) (κ : N → K) (γ : Su → Option N → K) :
    groupedCube D κ γ ∈ atomSpan D (2 * Fintype.card Su) := by
  classical
  set α := mainSurpCoeff D κ γ
  rw [groupedCube, cubeSum_eq]
  rw [← sum_fiberwise_of_maps_to (g := keyA)
    (t := (univ.filter fun f : N ⊕ Su → Option N => ∀ v, ∃ k, f k = some v).image keyA)
    (fun f hf => mem_image_of_mem _ hf)]
  refine Submodule.sum_mem _ fun key hkey => ?_
  obtain ⟨f0, hf0, rfl⟩ := mem_image.1 hkey
  have hf0s : SurjA f0 := (mem_filter.1 hf0).2
  set Φ := freeSet f0 with hΦ
  set g := maskA f0 with hg
  set J := supplied g with hJ
  -- facts about the key
  have hA : ∀ e ∈ Φ, g (Sum.inl e) = none := fun e he => maskA_inl_of_mem he
  have hB : ∀ f : N ⊕ Su → Option N, keyA f = keyA f0 → ∀ k, (∀ e, k = Sum.inl e → e ∉ Φ) →
      f k = g k := by
    intro f hk k hk'
    have h1 : freeSet f = Φ := congrArg Prod.fst hk
    have h2 : maskA f = g := congrArg Prod.snd hk
    rw [← h2, maskA_of_not (fun e h => h1 ▸ hk' e h)]
  have hD : Φ.card + J.card ≤ Fintype.card N := by
    have hinj : Set.InjOn (fun e => (f0 (Sum.inl e)).getD e) Φ := by
      intro e he e' he' hee
      obtain ⟨w, hw, -, huniq⟩ := free_value (f := f0) he
      obtain ⟨w', hw', -, -⟩ := free_value (f := f0) he'
      simp only [hw, hw', Option.getD_some] at hee
      subst hee
      exact Sum.inl_injective (huniq _ hw').symm
    have himg : Φ.image (fun e => (f0 (Sum.inl e)).getD e) ⊆ Jᶜ := by
      intro w hw
      obtain ⟨e, he, rfl⟩ := mem_image.1 hw
      obtain ⟨w, hw, hwJ, -⟩ := free_value (f := f0) he
      simpa [hw] using hwJ
    have := card_le_card himg
    rw [card_image_of_injOn hinj, card_compl] at this
    have := card_le_univ J
    omega
  have hJ2 : J.card ≤ 2 * Fintype.card Su := card_supplied_maskA_le hf0s
  -- the product splits into the exceptional prefactor and the free part
  set P : MvPolynomial N K := (∏ e ∈ univ.filter (· ∉ Φ), α (Sum.inl e) (g (Sum.inl e))) *
    ∏ j, α (Sum.inr j) (g (Sum.inr j)) with hP
  have hfib : ∀ f ∈ (univ.filter fun f : N ⊕ Su → Option N => ∀ v, ∃ k, f k = some v).filter
      (fun f => keyA f = keyA f0),
      ∏ k, α k (f k) = P * ∏ e, atomCoeff D Φ e (restrictA Φ f e) := by
    intro f hf
    have hk := (mem_filter.1 hf).2
    have h1 : freeSet f = Φ := congrArg Prod.fst hk
    rw [Fintype.prod_sum_type, ← prod_filter_mul_prod_filter_not univ (· ∈ Φ),
      ← prod_filter_mul_prod_filter_not (univ : Finset N) (· ∈ Φ)]
    have e1 : ∏ e ∈ univ.filter (· ∈ Φ), α (Sum.inl e) (f (Sum.inl e)) =
        ∏ e ∈ univ.filter (· ∈ Φ), atomCoeff D Φ e (restrictA Φ f e) := by
      refine prod_congr rfl fun e he => ?_
      have he' : e ∈ Φ := (mem_filter.1 he).2
      obtain ⟨w, hw, -, -⟩ := free_value (f := f) (h1 ▸ he')
      simp [restrictA, he', hw, α, mainSurpCoeff, atomCoeff]
    have e2 : ∏ e ∈ univ.filter (· ∉ Φ), α (Sum.inl e) (f (Sum.inl e)) =
        ∏ e ∈ univ.filter (· ∉ Φ), α (Sum.inl e) (g (Sum.inl e)) := by
      refine prod_congr rfl fun e he => ?_
      rw [hB f hk (Sum.inl e) (fun e' h => by cases h; exact (mem_filter.1 he).2)]
    have e3 : ∏ e ∈ univ.filter (· ∉ Φ), atomCoeff D Φ e (restrictA Φ f e) = 1 :=
      prod_eq_one fun e he => by simp [restrictA, (mem_filter.1 he).2, atomCoeff]
    have e4 : ∏ j, α (Sum.inr j) (f (Sum.inr j)) = ∏ j, α (Sum.inr j) (g (Sum.inr j)) :=
      prod_congr rfl fun j _ => by rw [hB f hk (Sum.inr j) (fun e h => by cases h)]
    rw [e1, e2, e3, e4, hP]; ring
  rw [sum_congr rfl hfib, ← mul_sum]
  -- the free part is the atom `A(Φ, J)`
  have hatom : ∑ f ∈ (univ.filter fun f : N ⊕ Su → Option N => ∀ v, ∃ k, f k = some v).filter
      (fun f => keyA f = keyA f0), ∏ e, atomCoeff D Φ e (restrictA Φ f e) = atom D Φ J := by
    rw [atom_eq_assign]
    refine sum_bij_ne_zero (fun f _ _ => restrictA Φ f) ?_ ?_ ?_ (fun f _ _ => rfl)
    · intro f hf _
      have hfs := (mem_filter.1 (mem_filter.1 hf).1).2
      have hk := (mem_filter.1 hf).2
      refine mem_filter.2 ⟨mem_univ _, eq_univ_of_forall fun w => ?_⟩
      by_cases hw : w ∈ J
      · exact mem_union_left _ hw
      refine mem_union_right _ (mem_supplied.2 ?_)
      obtain ⟨k, hk'⟩ := hfs w
      rcases k with e | j
      · by_cases he : e ∈ Φ
        · exact ⟨e, by simp [restrictA, he, hk']⟩
        · exfalso; apply hw
          rw [hB f hk (Sum.inl e) (fun e' h => by cases h; exact he)] at hk'
          exact mem_supplied.2 ⟨_, hk'⟩
      · exfalso; apply hw
        rw [hB f hk (Sum.inr j) (fun e' h => by cases h)] at hk'
        exact mem_supplied.2 ⟨_, hk'⟩
    · intro f1 hf1 _ f2 hf2 _ heq
      have hk1 := (mem_filter.1 hf1).2
      have hk2 := (mem_filter.1 hf2).2
      funext k
      rcases k with e | j
      · by_cases he : e ∈ Φ
        · have := congrFun heq e; simpa [restrictA, he] using this
        · rw [hB f1 hk1 (Sum.inl e) (fun e' h => by cases h; exact he),
            hB f2 hk2 (Sum.inl e) (fun e' h => by cases h; exact he)]
      · rw [hB f1 hk1 (Sum.inr j) (fun e' h => by cases h),
          hB f2 hk2 (Sum.inr j) (fun e' h => by cases h)]
    · intro f' hf' hne
      obtain ⟨hnone, hsome⟩ := atomCoeff_prod_ne_zero hne
      have hcov := (mem_filter.1 hf').2
      let val : N → N := fun e => (f' e).getD e
      have hfk : ∀ e ∈ Φ, f' e = some (val e) := fun e he => by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hsome e he); simp [val, hw]
      have hsup : supplied f' ⊆ Φ.image val := by
        intro w hw
        obtain ⟨k, hk⟩ := mem_supplied.1 hw
        have hkΦ : k ∈ Φ := by by_contra h; rw [hnone k h] at hk; simp at hk
        rw [hfk k hkΦ] at hk
        exact mem_image.2 ⟨k, hkΦ, Option.some.inj hk⟩
      have hJsub : Jᶜ ⊆ supplied f' := by
        intro w hw
        have : w ∈ J ∪ supplied f' := hcov ▸ mem_univ w
        rcases mem_union.1 this with h | h
        · exact absurd h (mem_compl.1 hw)
        · exact h
      have hcardJ : Φ.card ≤ Jᶜ.card := by rw [card_compl]; omega
      have himg : Φ.image val = Jᶜ := by
        symm
        refine eq_of_subset_of_card_le (hJsub.trans hsup) ?_
        exact card_image_le.trans hcardJ
      have hinj : Set.InjOn val Φ := by
        apply card_image_iff.1
        have h1 := card_image_le (s := Φ) (f := val)
        rw [himg] at h1 ⊢; omega
      have hvalJ : ∀ e ∈ Φ, val e ∉ J := fun e he => by
        have : val e ∈ Jᶜ := himg ▸ mem_image_of_mem val he
        exact mem_compl.1 this
      set gl := glueA Φ g f' with hgl
      have hgls : ∀ v, ∃ k, gl k = some v := by
        intro v
        by_cases hv : v ∈ J
        · obtain ⟨k, hk⟩ := mem_supplied.1 hv
          refine ⟨k, ?_⟩
          rcases k with e | j
          · have he : e ∉ Φ := by intro he; rw [hA e he] at hk; simp at hk
            simp [gl, glueA, he, hk]
          · simp [gl, glueA, hk]
        · have : v ∈ supplied f' := by
            have := hcov ▸ mem_univ v
            rcases mem_union.1 this with h | h
            · exact absurd h hv
            · exact h
          obtain ⟨e, he⟩ := mem_supplied.1 this
          have heΦ : e ∈ Φ := by by_contra h; rw [hnone e h] at he; simp at he
          exact ⟨Sum.inl e, by simp [gl, glueA, heΦ, he]⟩
      have hfree : freeSet gl = Φ := by
        ext e
        rw [mem_freeSet]
        constructor
        · rintro ⟨w, hw, huniq⟩
          by_contra he
          have hge : g (Sum.inl e) = some w := by simpa [gl, glueA, he] using hw
          have hf0e : f0 (Sum.inl e) = some w := by
            rw [← hge, hg, maskA_of_not (fun e' h => by cases h; exact he)]
          have hnf : ¬ IsFree f0 e := fun h => he (mem_freeSet.2 h)
          have hex : ∃ k, f0 k = some w ∧ k ≠ Sum.inl e := by
            by_contra hc; push Not at hc
            exact hnf ⟨w, hf0e, fun k hk => hc k hk⟩
          obtain ⟨k, hk, hke⟩ := hex
          have hkΦ : ∀ e', k = Sum.inl e' → e' ∉ Φ := by
            rintro e' rfl he'
            obtain ⟨w', hw', huniq'⟩ := mem_freeSet.1 he'
            rw [hk] at hw'
            cases Option.some.inj hw'
            exact hke (huniq' (Sum.inl e) hf0e).symm
          have hgk : g k = some w := by rw [hg, maskA_of_not hkΦ, hk]
          have hglk : gl k = some w := by
            rcases k with e' | j
            · simp [gl, glueA, hkΦ e' rfl, hgk]
            · simpa [gl, glueA] using hgk
          exact hke (huniq k hglk)
        · intro he
          refine ⟨val e, by simp [gl, glueA, he, hfk e he], fun k hk => ?_⟩
          rcases k with e' | j
          · by_cases he' : e' ∈ Φ
            · simp only [gl, glueA, Sum.elim_inl, he', ite_true, hfk e' he',
                Option.some.injEq] at hk
              rw [hinj he' he hk]
            · simp only [gl, glueA, Sum.elim_inl, he', ite_false] at hk
              exact absurd (mem_supplied.2 ⟨_, hk⟩) (hvalJ e he)
          · simp only [gl, glueA, Sum.elim_inr] at hk
            exact absurd (mem_supplied.2 ⟨_, hk⟩) (hvalJ e he)
      have hmask : maskA gl = g := by
        funext k
        rcases k with e | j
        · by_cases he : e ∈ Φ
          · rw [maskA_inl_of_mem (hfree ▸ he), hA e he]
          · rw [maskA_of_not (fun e' h => by cases h; rw [hfree]; exact he)]
            simp [gl, glueA, he]
        · rw [maskA_of_not (fun e' h => by cases h)]
          simp [gl, glueA]
      have hrest : restrictA Φ gl = f' := by
        funext e
        by_cases he : e ∈ Φ
        · simp [restrictA, gl, glueA, he]
        · simp [restrictA, he, hnone e he]
      refine ⟨gl, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hgls⟩, ?_⟩, by rw [hrest]; exact hne,
        hrest⟩
      show (freeSet gl, maskA gl) = (Φ, g)
      rw [hfree, hmask]
  rw [hatom]
  -- the exceptional prefactor
  have hmain : ∀ e, α (Sum.inl e) (g (Sum.inl e)) =
      (if g (Sum.inl e) = some e then X e else 0) +
        C ((g (Sum.inl e)).elim (κ e) (fun w => D w e)) := by
    intro e
    cases h : g (Sum.inl e) with
    | none => simp [α, mainSurpCoeff]
    | some w =>
      simp only [α, mainSurpCoeff, Bm_apply, Option.some.injEq, Option.elim]
      ring
  have hsurp : ∏ j, α (Sum.inr j) (g (Sum.inr j)) = C (∏ j, γ j (g (Sum.inr j))) := by
    simp [α, mainSurpCoeff, map_prod]
  rw [hP, hsurp]
  simp_rw [hmain]
  rw [mul_comm _ (C _), mul_assoc, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (prod_diag_mul_atom_mem D hD hJ2 _ _ _ ?_)
  intro e he hδ
  exact mem_sdiff.2 ⟨mem_supplied.2 ⟨_, hδ⟩, (mem_filter.1 he).2⟩

end Autarkies
