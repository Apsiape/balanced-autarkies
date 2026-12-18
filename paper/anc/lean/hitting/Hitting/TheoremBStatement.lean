import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Finset.Sort
import Mathlib.Computability.Partrec
import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The statement of Theorem B

Self-contained statement of Theorem B of "Deterministic polynomial-time algorithms for balanced
autarkies of bounded maximum deficiency", together with the notions it uses.  Nothing here is proved; `TheoremB` is a `Prop`.

* `minor A I J`: the determinant of the submatrix of `A` with row set `I` and column set `J`,
  rows and columns listed in increasing order (only used when `#I = #J`).
* `shifted D = B(t) = D + diag(t₁,…,tₙ)` as a matrix of polynomials.
* `Vspace d D = 𝒱_d(D)`: the `K`-span of all determinants obtained from `B(t)` by deleting at most
  `d` rows and equally many columns, possibly in different positions, including `det B(t)`
  itself.
* `shiftedInv D = B(t)⁻¹` over the rational function field `K(t)`.
* `FaithfulThrough D L p`: `B(p)` is invertible and every minor of `B(t)⁻¹` of order at most `L`
  that is nonzero as a rational function stays nonzero at `p`.  The value
  at `p` of the rational function `det (B(t)⁻¹[I,J])` is `det (B(p)⁻¹[I,J])` (well defined since
  `B(p)` is invertible; see `Hitting.minor_shiftedInv_eq` and `Hitting.minor_inv_at` in
  `Hitting/Defs.lean`).
* `hittingSet p L = 𝓗_D(p) = {p + 1_T : T ⊆ [n], |T| ≤ L}`.
-/

namespace Hitting

open Matrix MvPolynomial

section Defs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- The minor of `A` with row set `I` and column set `J`, both listed in increasing order.
By convention it is `0` when `#I ≠ #J` (this case is never used). -/
noncomputable def minor {R : Type*} [CommRing R] (A : Matrix ι ι R) (I J : Finset ι) : R :=
  if h : J.card = I.card then (A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h)).det else 0

/-- `B(t) = D + diag(t)` with independent indeterminates `t_i`. -/
noncomputable def shifted {K : Type*} [Field K] (D : Matrix ι ι K) :
    Matrix ι ι (MvPolynomial ι K) :=
  D.map MvPolynomial.C + Matrix.diagonal MvPolynomial.X

/-- `𝒱_d(D)`: the `K`-linear span of the determinants of all square matrices obtained from `B(t)`
by deleting at most `d` rows and equally many columns, possibly in different positions,
including `det B(t)` itself.  The kept rows are `I`, the kept columns `J`. -/
noncomputable def Vspace {K : Type*} [Field K] (d : ℕ) (D : Matrix ι ι K) :
    Submodule K (MvPolynomial ι K) :=
  Submodule.span K
    {f | ∃ I J : Finset ι, I.card = J.card ∧ Iᶜ.card ≤ d ∧ f = minor (shifted D) I J}

/-- `B(t)⁻¹` as a matrix over the rational function field `K(t₁,…,tₙ)`. -/
noncomputable def shiftedInv {K : Type*} [Field K] (D : Matrix ι ι K) :
    Matrix ι ι (FractionRing (MvPolynomial ι K)) :=
  ((shifted D).map (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))))⁻¹

/-- A point `p` is *faithful through order `L`* if `B(p) = D + diag p` is invertible and each minor
of `B(t)⁻¹` of order at most `L` that is nonzero as a rational function stays nonzero at `p`,
i.e. the corresponding minor of `B(p)⁻¹` is nonzero. -/
def FaithfulThrough {K : Type*} [Field K] (D : Matrix ι ι K) (L : ℕ) (p : ι → K) : Prop :=
  IsUnit (D + Matrix.diagonal p).det ∧
    ∀ I J : Finset ι, I.card = J.card → I.card ≤ L →
      minor (shiftedInv D) I J ≠ 0 → minor (D + Matrix.diagonal p)⁻¹ I J ≠ 0

/-- `𝓗_D(p) = {p + 1_T : T ⊆ [n], |T| ≤ L}`. -/
def hittingSet {K : Type*} [Field K] (p : ι → K) (L : ℕ) : Set (ι → K) :=
  {q | ∃ T : Finset ι, T.card ≤ L ∧ q = p + fun i => if i ∈ T then 1 else 0}

end Defs

/-- The hitting property of Theorem B for a fixed deletion bound `d` and order `L`: for every
finite field `K` of characteristic two, every `n × n` matrix `D` over `K`, every finite extension
`K'` of `K` and every point `p ∈ K'ⁿ` faithful through order `L`, every nonzero `f ∈ 𝒱_d(D)` has
a nonzero value at some point of `𝓗_D(p)`. -/
def DetectsAll (d L : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (n : ℕ) (D : Matrix (Fin n) (Fin n) K)
    (K' : Type) [Field K'] [Algebra K K'] [FiniteDimensional K K'] (p : Fin n → K'),
    FaithfulThrough (D.map (algebraMap K K')) L p →
      ∀ f ∈ Vspace d D, f ≠ 0 → ∃ q ∈ hittingSet p L, MvPolynomial.aeval q f ≠ 0

/-- Existence of faithful centers: for every `D` over a finite field of characteristic two there
is a point faithful through order `L` in some finite extension (presupposed by "choose `p` in a
finite extension" in Theorem B; the algorithmic part is Lemma 5.1). -/
def FaithfulCenterExists (L : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (n : ℕ) (D : Matrix (Fin n) (Fin n) K),
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K')
      (p : Fin n → K'), FaithfulThrough (D.map (algebraMap K K')) L p

/-- **Theorem B**, mathematical content: there is a computable function
`d ↦ L(d)` such that for every `d`, faithful centers through order `L(d)` exist in finite
extensions, and for every faithful center `p` the set `𝓗_D(p)` detects every nonzero element of
`𝒱_d(D)`.  The claims about deterministic polynomial-time construction are
complexity statements and are not part of this `Prop`. -/
def TheoremB : Prop :=
  ∃ L : ℕ → ℕ, Computable L ∧ ∀ d : ℕ, FaithfulCenterExists (L d) ∧ DetectsAll d (L d)

end Hitting
