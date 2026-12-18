import Hitting.Prop61Model
import Hitting.Section5

/-!
# Proposition 6.1

`exists_model`: for every finite list of requirements `a = (F, Π)` there is a finite model
(`ModelAt`), obtained from a failed test at a large enough order `L` (Section 5), by colouring the
`b`-sets by the position of the solved label in (2) and the tuples by the truth values of the tests
in `Π`, and extracting a homogeneous set with the finite Ramsey theorem.

`proposition_6_1`: the compactness step, carried out by an ultraproduct of these
models over an ultrafilter refining the filter of cofinal requirement sets, followed by an algebraic
closure.  The solvability of the full system (2) for one `S` is automatic here: the entries of `K`
are themselves coordinates of the ultraproduct.
-/

set_option linter.unusedSectionVars false

namespace Hitting

open Matrix MvPolynomial Finset Filter

/-- **Finite models**. -/
theorem exists_model (d b : ℕ) (hb : ∑ j ∈ range (d + 1), b.choose j ^ 2 < 2 ^ b)
    (hfail : ∀ L₀ : ℕ, ∃ L, L₀ ≤ L ∧ TestFails d L) (a : Idx) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (Z : Matrix ℚ ℚ K) (pos : Fin b)
      (Km : Finset ℚ → Matrix ℚ ℚ K), ModelAt b a Z pos Km := by
  classical
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h
      have : 1 ≤ ∑ j ∈ range (d + 1), (0 : ℕ).choose j ^ 2 :=
        calc 1 = (0 : ℕ).choose 0 ^ 2 := by simp
          _ ≤ _ := single_le_sum (f := fun j => (0 : ℕ).choose j ^ 2) (fun _ _ => Nat.zero_le _)
              (mem_range.mpr (by omega))
      simp only [pow_zero] at hb
      omega
    · exact h
  let s : Finset (Option Test) := insert none (a.2.image some)
  let ar : Option Test → ℕ := fun o => o.elim b (fun t => t.1)
  obtain ⟨N, hN⟩ := ramsey_multi s ar (b + 2) a.1.card
  obtain ⟨L, hL, K, _, _, n, D, p, hfaith, f, hf, hf0, hvan⟩ := hfail (max N a.1.card)
  obtain ⟨H, hHL, -, heq1, heq2⟩ := section5_summary D p d L hfaith f hf hf0 hvan
  set M := Mmat D p H
  have heq2' : ∀ S : Finset ↥H, S.card = b → ∃ i : ↥H,
      ∃ Km : Matrix ↥H ↥H (FractionRing (MvPolynomial ↥H K)), i ∈ S ∧
        (∀ x y, Km x y ≠ 0 → x ∈ S ∧ y ∈ S) ∧ Km i i = 1 ∧ (∀ j, (Zw M * Km) j j = 0) ∧
        (∀ j, (Km * Zw M) j j = 0) ∧ (∀ l, (Zw M * Km * Zw M) l l = 0) := by
    intro S hS
    obtain ⟨i, hi, Km, h⟩ := heq2 b hb S hS
    exact ⟨i, Km, hi, h⟩
  have : Nonempty ↥H := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < H.card by omega)
    exact ⟨⟨x, hx⟩⟩
  choose! iS KS hKS using heq2'
  let col : Option Test → Finset ↥H → Fin (b + 2) := fun o A => match o with
    | none => if hA : A.card = b then
        Fin.castLE (by omega) ((A.orderIsoOfFin hA).symm ⟨iS A, (hKS A hA).1⟩) else 0
    | some t => if hA : A.card = t.1 then
        (if aeval (fun xy : Fin t.1 × Fin t.1 =>
          Zw M (A.orderEmbOfFin hA xy.1) (A.orderEmbOfFin hA xy.2)) t.2 = 0 then 0 else 1)
        else 0
  have hHN : N ≤ (univ : Finset ↥H).card := by
    rw [card_univ, Fintype.card_coe]; omega
  obtain ⟨Y, -, hYcard, hYhom⟩ := hN (univ : Finset ↥H) hHN col
  obtain ⟨p₀, hpos⟩ : ∃ p₀ : Fin b, ∀ S ⊆ Y, ∀ hS : S.card = b,
      iS S = S.orderEmbOfFin hS p₀ := by
    by_cases hex : ∃ S₀ ⊆ Y, S₀.card = b
    · obtain ⟨S₀, hS₀Y, hS₀⟩ := hex
      refine ⟨(S₀.orderIsoOfFin hS₀).symm ⟨iS S₀, (hKS S₀ hS₀).1⟩, fun S hSY hS => ?_⟩
      have hc := hYhom none (mem_insert_self _ _) S hSY S₀ hS₀Y hS hS₀
      simp only [col, hS, hS₀, dite_true] at hc
      have h1 := Fin.castLE_injective _ hc
      have h2 : (⟨iS S, (hKS S hS).1⟩ : ↥S) =
          S.orderIsoOfFin hS ((S₀.orderIsoOfFin hS₀).symm ⟨iS S₀, (hKS S₀ hS₀).1⟩) := by
        rw [← h1]; simp
      rw [← coe_orderIsoOfFin_apply, ← h2]
    · exact ⟨⟨0, hb0⟩, fun S hSY hS => absurd ⟨S, hSY, hS⟩ hex⟩
  have htest : ∀ t ∈ a.2, ∀ A ⊆ Y, ∀ A' ⊆ Y, ∀ (hA : A.card = t.1) (hA' : A'.card = t.1),
      (aeval (fun xy : Fin t.1 × Fin t.1 =>
          Zw M (A.orderEmbOfFin hA xy.1) (A.orderEmbOfFin hA xy.2)) t.2 = 0 ↔
        aeval (fun xy : Fin t.1 × Fin t.1 =>
          Zw M (A'.orderEmbOfFin hA' xy.1) (A'.orderEmbOfFin hA' xy.2)) t.2 = 0) := by
    intro t ht A hAY A' hA'Y hA hA'
    have hc := hYhom (some t) (mem_insert_of_mem (mem_image_of_mem some ht)) A hAY A' hA'Y hA hA'
    simp only [col, hA, hA', dite_true] at hc
    split_ifs at hc with h1 h2 h2
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · exact absurd hc (by simp)
    · exact absurd hc (by simp)
    · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have heq1' : ∀ I J : Finset ↥H, Disjoint I J → I.card ≤ a.1.card → ∀ i, i ∉ I → i ∉ J →
      ((Zw M).submatrix (Subtype.val : ↥(insert i I) → ↥H)
        (Subtype.val : ↥(insert i J) → ↥H)).rank =
        1 + ((Zw M).submatrix (Subtype.val : ↥I → ↥H) (Subtype.val : ↥J → ↥H)).rank :=
    fun I J hIJ hI i hiI hiJ => heq1 I J hIJ (by omega) i hiI hiJ
  obtain ⟨Z, Km, hmodel⟩ := model_of_homog b a M iS KS hKS heq1' Y hYcard p₀ hpos htest
  exact ⟨FractionRing (MvPolynomial ↥H K), inferInstance, inferInstance, Z, p₀, Km, hmodel⟩

/-- **Proposition 6.1**: if tests fail for arbitrarily large `L` at points
faithful through order `L`, there is an array `Z : ℚ → ℚ → Ω` over an algebraically closed field of
characteristic two with properties 1-4. -/
theorem proposition_6_1 (d b : ℕ) (hb : ∑ j ∈ range (d + 1), b.choose j ^ 2 < 2 ^ b) :
    Proposition61 d b := by
  intro hfail
  classical
  choose K instF instC Z pos Km hmodel using exists_model d b hb hfail
  let U : Ultrafilter Idx := Ultrafilter.of (Filter.atTop : Filter Idx)
  have hev : ∀ (F₀ : Finset ℚ) (Q₀ : Finset Test),
      ∀ᶠ a in (U : Filter Idx), F₀ ⊆ a.1 ∧ Q₀ ⊆ a.2 := by
    intro F₀ Q₀
    have : ∀ᶠ a in (Filter.atTop : Filter Idx), (F₀, Q₀) ≤ a := Filter.eventually_ge_atTop _
    exact (this.filter_mono (Ultrafilter.of_le _)).mono fun a ha => ⟨ha.1, ha.2⟩
  let ι := algebraMap (UProd U K) (AlgebraicClosure (UProd U K))
  have hι : Function.Injective ι := ι.injective
  let Zπ : Matrix ℚ ℚ (UProd U K) := fun q r => upi U K (fun a => Z a q r)
  let ZΩ : Matrix ℚ ℚ (AlgebraicClosure (UProd U K)) := Zπ.map ι
  -- integer polynomial expressions in finitely many entries
  have hpoly : ∀ {σ : Type} (v : σ → ℚ × ℚ) (P : MvPolynomial σ ℤ),
      eval₂ (Int.castRingHom _) (fun s => ZΩ (v s).1 (v s).2) P = 0 ↔
        ∀ᶠ a in (U : Filter Idx), eval₂ (Int.castRingHom (K a)) (fun s => Z a (v s).1 (v s).2) P
          = 0 := by
    intro σ v P
    have e1 : eval₂ (Int.castRingHom _) (fun s => ZΩ (v s).1 (v s).2) P =
        ι (eval₂ (Int.castRingHom _) (fun s => Zπ (v s).1 (v s).2) P) :=
      (map_eval₂_int ι _ P).symm
    rw [e1, map_eq_zero_iff ι hι]
    exact eval₂_upi_eq_zero_iff U K (fun s a => Z a (v s).1 (v s).2) P
  have : CharP (AlgebraicClosure (UProd U K)) 2 :=
    charP_of_injective_algebraMap (algebraMap (UProd U K) (AlgebraicClosure (UProd U K))).injective 2
  refine ⟨AlgebraicClosure (UProd U K), inferInstance, inferInstance, inferInstance, ZΩ,
    ?_, ?_, ?_, ?_⟩
  · -- 1. rank
    intro I J hIJ i hiI hiJ
    have r1 := eventually_rank_eq U K (fun a => (Z a).submatrix
      (Subtype.val : ↥(insert i I) → ℚ) (Subtype.val : ↥(insert i J) → ℚ))
    have r2 := eventually_rank_eq U K (fun a => (Z a).submatrix
      (Subtype.val : ↥I → ℚ) (Subtype.val : ↥J → ℚ))
    obtain ⟨a, ha, h1, h2⟩ := ((hev (insert i (I ∪ J)) ∅).and (r1.and r2)).exists
    have hsub : insert i (I ∪ J) ⊆ a.1 := ha.1
    have hm := (hmodel a).rank I (fun x hx => hsub (mem_insert_of_mem (mem_union_left _ hx)))
      J (fun x hx => hsub (mem_insert_of_mem (mem_union_right _ hx))) hIJ i
      (hsub (mem_insert_self _ _)) hiI hiJ
    have e1 : ZΩ.submatrix (Subtype.val : ↥(insert i I) → ℚ) (Subtype.val : ↥(insert i J) → ℚ)
        = (Matrix.of fun x y => upi U K (fun a => (Z a).submatrix
          (Subtype.val : ↥(insert i I) → ℚ) (Subtype.val : ↥(insert i J) → ℚ) x y)).map ι := rfl
    have e2 : ZΩ.submatrix (Subtype.val : ↥I → ℚ) (Subtype.val : ↥J → ℚ)
        = (Matrix.of fun x y => upi U K (fun a => (Z a).submatrix
          (Subtype.val : ↥I → ℚ) (Subtype.val : ↥J → ℚ) x y)).map ι := rfl
    rw [e1, e2, rank_map_of_injective, rank_map_of_injective, ← h1, ← h2]
    exact hm
  · -- 2. local constraints
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Fin b, ∀ᶠ a in (U : Filter Idx), pos a = p₀ := by
      by_contra hcon
      push Not at hcon
      have : ∀ᶠ a in (U : Filter Idx), ∀ p₀ : Fin b, pos a ≠ p₀ := by
        rw [Filter.eventually_all]
        intro p₀
        exact hcon p₀
      obtain ⟨a, ha⟩ := this.exists
      exact ha (pos a) rfl
    refine ⟨p₀, fun S hS => ?_⟩
    let Kπ : Matrix ℚ ℚ (UProd U K) := fun x y => upi U K (fun a => Km a S x y)
    have hsum2 : ∀ (f g : ℚ → ∀ a, K a),
        ∑ x ∈ S, upi U K (f x) * upi U K (g x) = upi U K (fun a => ∑ x ∈ S, f x a * g x a) := by
      intro f g
      rw [show (fun a => ∑ x ∈ S, f x a * g x a) = ∑ x ∈ S, f x * g x by
        funext a; simp [Finset.sum_apply], map_sum]
      simp [map_mul]
    let KΩ : Matrix ℚ ℚ (AlgebraicClosure (UProd U K)) := Matrix.of fun x y => ι (Kπ x y)
    refine ⟨KΩ, ?_, ?_, ?_⟩
    · intro x y hxy
      by_contra hc
      apply hxy
      have : (fun a => Km a S x y) = 0 := by
        funext a
        by_contra h
        exact hc ((hmodel a).supp S x y h)
      simp [KΩ, Kπ, this]
    · have hd : ∀ᶠ a in (U : Filter Idx),
          Km a S (S.orderEmbOfFin hS p₀) (S.orderEmbOfFin hS p₀) = (1 : ∀ a, K a) a := by
        filter_upwards [hev S ∅, hp₀] with a ha hpa
        rw [← hpa]
        exact (hmodel a).diag S ha.1 hS
      have : Kπ (S.orderEmbOfFin hS p₀) (S.orderEmbOfFin hS p₀) = 1 := by
        rw [← map_one (upi U K)]
        exact (upi_eq_iff U K _ _).mpr hd
      simp [KΩ, this]
    · intro j
      have hj : ∀ᶠ a in (U : Filter Idx), S ⊆ a.1 ∧ j ∈ a.1 := by
        filter_upwards [hev (insert j S) ∅] with a ha
        exact ⟨fun x hx => ha.1 (mem_insert_of_mem hx), ha.1 (mem_insert_self _ _)⟩
      have hE := fun a (ha : S ⊆ a.1 ∧ j ∈ a.1) => (hmodel a).eqs S ha.1 hS j ha.2
      refine ⟨?_, ?_, ?_⟩
      · have : ∑ x ∈ S, Zπ j x * Kπ x j = 0 := by
          rw [hsum2 (fun x a => Z a j x) (fun x a => Km a S x j), upi_eq_zero_iff]
          filter_upwards [hj] with a ha
          exact (hE a ha).1
        simpa [ZΩ, KΩ, map_sum, map_mul] using congrArg ι this
      · have : ∑ x ∈ S, Kπ j x * Zπ x j = 0 := by
          rw [hsum2 (fun x a => Km a S j x) (fun x a => Z a x j), upi_eq_zero_iff]
          filter_upwards [hj] with a ha
          exact (hE a ha).2.1
        simpa [ZΩ, KΩ, map_sum, map_mul] using congrArg ι this
      · have : ∑ x ∈ S, ∑ y ∈ S, Zπ j x * Kπ x y * Zπ y j = 0 := by
          have e : ∀ x, ∑ y ∈ S, Zπ j x * Kπ x y * Zπ y j =
              upi U K (fun a => ∑ y ∈ S, Z a j x * Km a S x y * Z a y j) := by
            intro x
            rw [← hsum2 (fun y a => Z a j x * Km a S x y) (fun y a => Z a y j)]
            rfl
          rw [sum_congr rfl fun x _ => e x, ← map_sum, upi_eq_zero_iff]
          filter_upwards [hj] with a ha
          rw [Finset.sum_apply]
          exact (hE a ha).2.2
        simpa [ZΩ, KΩ, map_sum, map_mul] using congrArg ι this
  · -- 3. persistence
    intro F T P hP
    apply (aeval_updMat_eq_zero_iff (instE := Ring.toIntAlgebra _) T _ P).mpr
    intro m
    rw [aeval_int_eq_eval₂] at hP ⊢
    have hP' := (hpoly (fun xy : ↥F × ↥F => ((xy.1 : ℚ), (xy.2 : ℚ))) P).mp hP
    apply (hpoly (fun xy : ↥F × ↥F => ((xy.1 : ℚ), (xy.2 : ℚ))) (updCoeff T P m)).mpr
    filter_upwards [hP', hev F ∅] with a ha hFa
    have := (hmodel a).persist F hFa.1 T P (by rw [aeval_int_eq_eval₂]; exact ha) m
    rw [aeval_int_eq_eval₂] at this
    exact this
  · -- 4. order indiscernibility
    intro r x x' P
    rw [aeval_int_eq_eval₂, aeval_int_eq_eval₂]
    rw [hpoly (fun xy : Fin r × Fin r => (x xy.1, x xy.2)) P,
      hpoly (fun xy : Fin r × Fin r => (x' xy.1, x' xy.2)) P]
    apply Filter.eventually_congr
    filter_upwards [hev (univ.image x ∪ univ.image x') {⟨r, P⟩}] with a ha
    have := (hmodel a).indisc ⟨r, P⟩ (ha.2 (mem_singleton_self _)) x x'
      (fun k => ha.1 (mem_union_left _ (mem_image_of_mem _ (mem_univ k))))
      (fun k => ha.1 (mem_union_right _ (mem_image_of_mem _ (mem_univ k))))
    rw [aeval_int_eq_eval₂, aeval_int_eq_eval₂] at this
    exact this

/-- `𝒱_d` is compatible with field extensions. -/
lemma map_mem_Vspace {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') {n : ℕ}
    (D : Matrix (Fin n) (Fin n) K) (d : ℕ) (f : MvPolynomial (Fin n) K) (hf : f ∈ Vspace d D) :
    MvPolynomial.map φ f ∈ Vspace d (D.map φ) := by
  have hsh : (shifted D).map (MvPolynomial.map φ) = shifted (D.map φ) := by
    ext i j
    simp only [shifted, Matrix.map_apply, Matrix.add_apply, diagonal_apply, map_add, map_C]
    split_ifs <;> simp
  unfold Vspace at hf ⊢
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, J, h1, h2, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨I, J, h1, h2, by rw [← minor_map, hsh]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hx

/-- A counterexample to `DetectsAll d L` (Theorem B) is a failed test at order `L`. -/
theorem testFails_of_not_detectsAll (d L : ℕ) (h : ¬ DetectsAll d L) : TestFails d L := by
  unfold DetectsAll at h
  push Not at h
  obtain ⟨K, _, _, _, n, D, K', _, _, _, p, hfaith, f, hf, hf0, hvan⟩ := h
  have : CharP K' 2 := charP_of_injective_algebraMap (algebraMap K K').injective 2
  refine ⟨K', inferInstance, inferInstance, n, D.map (algebraMap K K'), p, hfaith,
    MvPolynomial.map (algebraMap K K') f, map_mem_Vspace _ D d f hf, ?_, ?_⟩
  · exact fun h0 => hf0 (MvPolynomial.map_injective _ (algebraMap K K').injective
      (h0.trans (map_zero _).symm))
  · intro q hq
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact hvan q hq

/-- **Proposition 6.1 from the failure of Theorem B's hitting property**: if `DetectsAll d L` fails
for every `L`, the array of Proposition 6.1 exists. -/
theorem proposition_6_1_of_not_detectsAll (d b : ℕ)
    (hb : ∑ j ∈ range (d + 1), b.choose j ^ 2 < 2 ^ b) (h : ∀ L, ¬ DetectsAll d L) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharP Ω 2) (Z : Matrix ℚ ℚ Ω),
      ArrayRank Z ∧ ArrayLocal b Z ∧ ArrayPersist Z ∧ ArrayIndisc Z :=
  proposition_6_1 d b hb fun L₀ => ⟨L₀, le_refl _, testFails_of_not_detectsAll d L₀ (h L₀)⟩

end Hitting
