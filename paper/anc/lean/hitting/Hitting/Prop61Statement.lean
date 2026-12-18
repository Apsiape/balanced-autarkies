import Hitting.TheoremBStatement
import Hitting.UpdateCoeff
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Statement of Proposition 6.1

> If tests as in Section 5.1 fail for arbitrarily large `L` at points faithful through order `L`,
> then there is an array `Z` indexed by the rational order, over an algebraically closed field of
> characteristic two, with the following properties.
> 1. Rank.  Equation (1) holds for all disjoint finite `I, J` and a fresh `i`.
> 2. Local constraints.  In every ordered `b`-set `S`, the same position serves as `i` in (2).
>    A single `K` for that `S` solves all its equations at all labels.
> 3. Persistence.  Every polynomial equality over `𝔽₂` in finitely many entries survives
>    independent diagonal increments on any finite set, as in Section 5.4.
> 4. Order indiscernibility.  The truth of a prime-field polynomial equality on an ordered finite
>    subarray depends only on the order of its labels.
> All products use finite subarrays or a factor of finite support.

Conventions.
* `b` is the parameter of Section 5.3: `Σ_{j ≤ d} C(b,j)² < 2^b`.
* "Prime-field polynomial" is expressed by integer polynomials `MvPolynomial _ ℤ`: in
  characteristic two an integer polynomial and its reduction mod 2 have the same values, and every
  `𝔽₂`-polynomial is such a reduction.
* The array is a function `Z : ℚ → ℚ → Ω` (`Matrix ℚ ℚ Ω`); products with `K` are written as
  finite sums over its support `S`.
* Persistence uses `updMat T Y = (I + Y Δ)⁻¹ Y` over `Ω(u_F)` (`Hitting/UpdateCoeff.lean`), the
  update of the principal subarray `Y = Z[F,F]` by independent formal increments `u_t`, `t ∈ T`.
-/

namespace Hitting

open Matrix MvPolynomial Finset

/-- **A failed test at order `L`**: a point `p` faithful through order `L` for
an `n × n` matrix `D` over a field of characteristic two, and a nonzero `f ∈ 𝒱_d(D)` vanishing on
the whole hitting set `𝓗_D(p)` of radius `L`.  (The field is arbitrary; in the paper it is a
finite extension of the field of `D`, see `testFails_of_not_detectsAll`.) -/
def TestFails (d L : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (n : ℕ) (D : Matrix (Fin n) (Fin n) K)
    (p : Fin n → K), FaithfulThrough D L p ∧
      ∃ f ∈ Vspace d D, f ≠ 0 ∧ ∀ q ∈ hittingSet p L, MvPolynomial.eval q f = 0

section Array

variable {Ω : Type*} [Field Ω]

/-- Property 1 (rank): equation (1),
`rank Z[I+i, J+i] = 1 + rank Z[I,J]`, for all disjoint finite `I, J` and fresh `i`. -/
def ArrayRank (Z : Matrix ℚ ℚ Ω) : Prop :=
  ∀ (I J : Finset ℚ), Disjoint I J → ∀ i : ℚ, i ∉ I → i ∉ J →
    (Z.submatrix (Subtype.val : ↥(insert i I) → ℚ) (Subtype.val : ↥(insert i J) → ℚ)).rank =
      1 + (Z.submatrix (Subtype.val : ↥I → ℚ) (Subtype.val : ↥J → ℚ)).rank

/-- Property 2 (local constraints): one position `pos` such that for every
`b`-set `S` (listed increasingly) a single `K` supported on `S × S` has `K_ii = 1` at the
`pos`-th label `i` of `S` and `diag(ZK) = diag(KZ) = diag(ZKZ) = 0` at every label `j`. -/
def ArrayLocal (b : ℕ) (Z : Matrix ℚ ℚ Ω) : Prop :=
  ∃ pos : Fin b, ∀ (S : Finset ℚ) (hS : S.card = b), ∃ Km : Matrix ℚ ℚ Ω,
    (∀ x y, Km x y ≠ 0 → x ∈ S ∧ y ∈ S) ∧
    Km (S.orderEmbOfFin hS pos) (S.orderEmbOfFin hS pos) = 1 ∧
    ∀ j : ℚ, ∑ x ∈ S, Z j x * Km x j = 0 ∧ ∑ x ∈ S, Km j x * Z x j = 0 ∧
      ∑ x ∈ S, ∑ y ∈ S, Z j x * Km x y * Z y j = 0

/-- Property 3 (persistence): for every finite label set `F`, every set
`T ⊆ F` of incremented labels and every integer polynomial `P` in the entries of `Z[F,F]`,
`P(Z[F,F]) = 0` implies `P(Z'_F) = 0` for the formally updated subarray
`Z'_F = (I + Z[F,F] Δ)⁻¹ Z[F,F]` over `Ω(u_F)`, `Δ = diag(u_t : t ∈ T)`. -/
def ArrayPersist (Z : Matrix ℚ ℚ Ω) : Prop :=
  ∀ (F : Finset ℚ) (T : Finset ↥F) (P : MvPolynomial (↥F × ↥F) ℤ),
    aeval (fun xy : ↥F × ↥F => Z xy.1 xy.2) P = 0 →
      aeval (fun xy : ↥F × ↥F =>
        updMat T (Z.submatrix (Subtype.val : ↥F → ℚ) Subtype.val) xy.1 xy.2) P = 0

/-- Property 4 (order indiscernibility): for two increasing `r`-tuples of
labels `a, a'` and an integer polynomial `P` in `r × r` entries,
`P(Z[a,a]) = 0 ↔ P(Z[a',a']) = 0`. -/
def ArrayIndisc (Z : Matrix ℚ ℚ Ω) : Prop :=
  ∀ (r : ℕ) (a a' : Fin r ↪o ℚ) (P : MvPolynomial (Fin r × Fin r) ℤ),
    aeval (fun xy : Fin r × Fin r => Z (a xy.1) (a xy.2)) P = 0 ↔
      aeval (fun xy : Fin r × Fin r => Z (a' xy.1) (a' xy.2)) P = 0

end Array

/-- **Proposition 6.1**, for deletion bound `d` and the parameter `b` of
Section 5.3. -/
def Proposition61 (d b : ℕ) : Prop :=
  (∀ L₀ : ℕ, ∃ L, L₀ ≤ L ∧ TestFails d L) →
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharP Ω 2) (Z : Matrix ℚ ℚ Ω),
      ArrayRank Z ∧ ArrayLocal b Z ∧ ArrayPersist Z ∧ ArrayIndisc Z

end Hitting
