import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Computability.Partrec
import Mathlib.Data.Fintype.Card

/-!
# The statement of Theorem B, as a named hypothesis

Self-contained: only the definitions needed to state Theorem B.

* `Bmat D` is `B(t) = D + diag(t_1, …, t_n)`, a matrix of polynomials over the field `K` of
  `D`.
* `deletionDets D d` is the set of determinants of the square matrices obtained from `B(t)` by
  deleting at most `d` rows and equally many columns, possibly in different positions, including
  `B(t)` itself.  Deleting rows and columns keeps the remaining ones in order:
  the kept rows and columns are listed by strictly increasing maps `r c : Fin q → Fin n`.
* `Vspace D d` is their linear span over `K`, the space `𝒱_d(D)`.
* `Faithful D L p`: `B(p)` is invertible and every minor of `B(t)^{-1}` of order
  at most `L` that is nonzero as a rational function stays nonzero at `p`.  The inverse
  `B(t)^{-1}` is taken over the field of rational functions `Frac K[t]`.
* `hitPoint p T = p + 𝟙_T`.
-/

namespace Autarkies.TB

open MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- `B(t) = D + diag(t_1, …, t_n)`. -/
noncomputable def Bmat (D : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
  D.map C + Matrix.diagonal X

/-- The determinants of all square matrices obtained from `B(t)` by deleting at most `d` rows and
equally many columns.  The kept rows `r` and kept columns `c` are listed in
increasing order; `n - q ≤ d` rows and columns are deleted. -/
def deletionDets (D : Matrix (Fin n) (Fin n) K) (d : ℕ) : Set (MvPolynomial (Fin n) K) :=
  {f | ∃ (q : ℕ) (r c : Fin q → Fin n), StrictMono r ∧ StrictMono c ∧ n ≤ q + d ∧
    f = ((Bmat D).submatrix r c).det}

/-- `𝒱_d(D)`, the linear span over `K` of `deletionDets D d`. -/
noncomputable def Vspace (D : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (deletionDets D d)

/-- `B(t)` over the field of rational functions `Frac K[t_1, …, t_n]`. -/
noncomputable def BmatFrac (D : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (Fin n) K)) :=
  (Bmat D).map (algebraMap _ _)

/-- `B(p) = D + diag(p)` at a point `p` with coordinates in an extension field `E` of `K`. -/
def Bat {E : Type*} [Field E] [Algebra K E] (D : Matrix (Fin n) (Fin n) K) (p : Fin n → E) :
    Matrix (Fin n) (Fin n) E :=
  D.map (algebraMap K E) + Matrix.diagonal p

/-- **Faithful through order `L`**: `B(p)` is invertible and each minor of
`B(t)^{-1}` of order at most `L` that is nonzero as a rational function stays nonzero at `p`. -/
def Faithful {E : Type*} [Field E] [Algebra K E] (D : Matrix (Fin n) (Fin n) K) (L : ℕ)
    (p : Fin n → E) : Prop :=
  (Bat D p).det ≠ 0 ∧
    ∀ (j : ℕ), j ≤ L → ∀ (r c : Fin j → Fin n), StrictMono r → StrictMono c →
      ((BmatFrac D)⁻¹.submatrix r c).det ≠ 0 → (((Bat D p)⁻¹).submatrix r c).det ≠ 0

/-- The point `p + 𝟙_T`. -/
def hitPoint {E : Type*} [Field E] (p : Fin n → E) (T : Finset (Fin n)) : Fin n → E :=
  fun j => p j + if j ∈ T then 1 else 0

/-- **Theorem B**, stated as a proposition (it is not proved here; it is the
named hypothesis of Theorem A).  There is a computable `L : ℕ → ℕ` such that for every `d`, every
finite field `K` of characteristic two and every square matrix `D` over `K`:
1. a point `p`, faithful through order `L d`, exists in some finite extension of `K` (the
   constructive clause of Theorem B, without its complexity bound);
2. for every finite extension `E` of `K` and every `p ∈ E^n` faithful through order `L d`, every
   nonzero `f ∈ 𝒱_d(D)` has a nonzero value at some point `p + 𝟙_T` with `|T| ≤ L d`. -/
def _root_.Autarkies.TheoremB : Prop :=
  ∃ L : ℕ → ℕ, Computable L ∧
    ∀ (d : ℕ) (K : Type) [Field K] [Fintype K] [CharP K 2] (n : ℕ)
      (D : Matrix (Fin n) (Fin n) K),
      (∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Finite E) (p : Fin n → E),
          Faithful D (L d) p) ∧
      ∀ (E : Type) [Field E] [Algebra K E] [Finite E] (p : Fin n → E), Faithful D (L d) p →
        ∀ f ∈ Vspace D d, f ≠ 0 →
          ∃ T : Finset (Fin n), T.card ≤ L d ∧ aeval (hitPoint p T) f ≠ 0

end Autarkies.TB
