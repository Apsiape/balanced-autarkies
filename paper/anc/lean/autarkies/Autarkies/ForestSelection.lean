import Autarkies.Strict
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Lemma 2.1 (forest selection) for arbitrary connected graphs

"For every row of a strict family, give a connected graph on its variables.  We can select one
edge per row so that all chosen edges form a forest."

The proof uses two removable leaves. A row with
at least three variables can drop either of two leaves of a spanning tree of its graph (both
keep the induced graph connected), and by the exchange lemma `Rows.strict_setVars_erase_or` one
of the two drops keeps the family strict.  At the end every row is an edge of its graph and the
selected edges form a strict family of pairs, i.e. a forest: every nonempty set of `j` selected
edges spans at least `j + 1` vertices (a multigraph with this property has no cycle; in
particular no two rows select the same edge).
-/

namespace Autarkies

open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- Removing a vertex from an induced subgraph. -/
def inducedEraseIso (G : SimpleGraph V) (S : Finset V) (x : (S : Set V)) :
    (G.induce (S : Set V)).induce ({x}ᶜ : Set (S : Set V)) ≃g
      G.induce ((S.erase x.1 : Finset V) : Set V) where
  toFun y := ⟨y.1.1, by
    simp only [coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨y.1.2, fun h => y.2 (Subtype.ext h)⟩⟩
  invFun z := ⟨⟨z.1, (mem_erase.1 z.2).2⟩, fun h =>
    (mem_erase.1 z.2).1 (congrArg Subtype.val h)⟩
  left_inv y := rfl
  right_inv z := rfl
  map_rel_iff' := by simp

/-- A connected graph on at least two vertices has two distinct vertices each of whose removal
keeps it connected (two leaves of a spanning tree). -/
lemma exists_two_removable (G : SimpleGraph V) (S : Finset V)
    (hS : (G.induce (S : Set V)).Connected) (h2 : 2 ≤ S.card) :
    ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ (G.induce ((S.erase u : Finset V) : Set V)).Connected ∧
      (G.induce ((S.erase w : Finset V) : Set V)).Connected := by
  classical
  have : Nontrivial (S : Set V) := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < S.card)
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩⟩
  obtain ⟨T, hTH, hT⟩ := hS.exists_isTree_le
  obtain ⟨u', w', hne, hu', hw'⟩ := hT.exists_ne_and_degree_eq_one
  have key : ∀ x : (S : Set V), T.degree x = 1 →
      (G.induce ((S.erase x.1 : Finset V) : Set V)).Connected := by
    intro x hx
    have h1 := hT.connected.induce_compl_singleton_of_degree_eq_one hx
    have h2 : ((G.induce (S : Set V)).induce ({x}ᶜ : Set (S : Set V))).Connected :=
      h1.mono fun a b hab => hTH hab
    exact (inducedEraseIso G S x).connected_iff.1 h2
  exact ⟨u'.1, u'.2, w'.1, w'.2, fun h => hne (Subtype.ext h), key u' hu', key w' hw'⟩

/-- A connected graph on two vertices has them adjacent. -/
lemma adj_of_connected_pair (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (h : (G.induce (({u, v} : Finset V) : Set V)).Connected) : G.Adj u v := by
  have : Nontrivial (({u, v} : Finset V) : Set V) :=
    ⟨⟨⟨u, by simp⟩, ⟨v, by simp⟩, fun h => huv (congrArg Subtype.val h)⟩⟩
  have hni := h.preconnected.not_isIsolated (⟨u, by simp⟩ : (({u, v} : Finset V) : Set V))
  simp only [SimpleGraph.IsIsolated, not_forall, not_not] at hni
  obtain ⟨w, hw⟩ := hni
  have hw' : (w : V) = u ∨ (w : V) = v := by
    have := w.2; simpa using this
  have hadj : G.Adj u w := hw
  rcases hw' with h1 | h1
  · rw [h1] at hadj; exact absurd hadj (G.irrefl)
  · rwa [h1] at hadj

/-- **Lemma 2.1 (forest selection)**.  In a strict family where each row carries
a connected graph on its variables, one edge of each row's graph can be selected so that the
selected edges form a forest (a strict family of pairs). -/
theorem lemma_2_1 (R : Rows ι V) (F : Finset ι) (hs : R.Strict F) (G : ι → SimpleGraph V)
    (hG : ∀ i ∈ F, ((G i).induce (R.vars i : Set V)).Connected) :
    ∃ P : ι → Finset V,
      (∀ i ∈ F, ∃ u v, u ≠ v ∧ P i = {u, v} ∧ u ∈ R.vars i ∧ v ∈ R.vars i ∧ (G i).Adj u v) ∧
        (⟨P, R.sign⟩ : Rows ι V).Strict F := by
  obtain ⟨P, hP, hPs⟩ := Rows.exists_pair_refinement F
    (fun i S => ((G i).induce (S : Set V)).Connected)
    (fun i _ S hS h3 => exists_two_removable (G i) S hS (by omega)) R hs hG
  refine ⟨P, fun i hi => ?_, hPs⟩
  obtain ⟨hsub, hcard, hconn⟩ := hP i hi
  obtain ⟨u, v, huv, hPi⟩ := card_eq_two.1 hcard
  rw [hPi] at hsub hconn
  exact ⟨u, v, huv, hPi, hsub (by simp), hsub (by simp), adj_of_connected_pair (G i) huv hconn⟩

end Autarkies
