import Autarkies.TheoremA
import Autarkies.Recognition
import TheoremBBridge

/-!
# From a uniform detection bound to maximum support

The input is the detection clause in the Hitting library. The conclusion uses
only the language of the Autarkies library. The statement includes the call
budget for deletion, with no assertion about time per call.
-/
namespace LeanCoresBridge
open Autarkies

theorem detection_to_maximum_support
    (hit : ∃ L : ℕ → ℕ, Computable L ∧ ∀ d, Hitting.DetectsAll d (L d)) :
    ∃ L : ℕ → ℕ, Computable L ∧
      ∀ {ι V : Type} [DecidableEq ι] [DecidableEq V] (k : ℕ),
        SatTest.CorrectUpTo (hitTest L k : SatTest ι V) (k : ℤ) ∧
        ∀ (R : Rows ι V) (F : Finset ι), R.maxDef F ≤ k →
          delCalls (hitTest L k) (F.card + 1) R F ≤ (F.card + 1) ^ 2 ∧
          ∃ α, R.IsQuasiMaximal F α ∧ R.support F α = deletionSupport (hitTest L k) R F ∧
            ∀ β, R.IsBalancedAutarky F β → R.support F β ⊆ R.support F α := by
  obtain ⟨L, hc, h⟩ := theoremA_support (detection_iff_theoremB.mp hit)
  refine ⟨L, hc, fun {ι V} _ _ k => ⟨(h k).1, ?_⟩⟩
  intro R F hk
  obtain ⟨⟨x, hx⟩, recover, covers, budget⟩ := (h k).2 R F hk
  obtain ⟨hbal, hsupp, hlean⟩ := recover x hx
  refine ⟨budget, _, ⟨hbal, hlean⟩, hsupp, ?_⟩
  intro β hβ
  rw [hsupp]
  exact covers β hβ

#print axioms detection_to_maximum_support
end LeanCoresBridge
