import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.EquivFin

/-!
# A kernel-computable model of `𝔽₁₆`

`GF16` is `𝔽₂[z]/(z⁴ + z + 1)`, with elements encoded by 4-bit codes (bit `i` = coefficient of
`zⁱ`).  Addition is bitwise xor, multiplication is carry-less multiplication reduced modulo
`z⁴ + z + 1`.  All field axioms are checked by `decide` (kernel evaluation, no `native_decide`).
It is used for the kernel-checked examples of Appendix A.
-/

namespace Hitting

/-- Carry-less product of two 4-bit codes. -/
def clmul4 (a b : ℕ) : ℕ :=
  (if b.testBit 0 then a else 0) ^^^ (if b.testBit 1 then a <<< 1 else 0) ^^^
    (if b.testBit 2 then a <<< 2 else 0) ^^^ (if b.testBit 3 then a <<< 3 else 0)

/-- Reduction of a code of degree `≤ 6` modulo `z⁴ + z + 1` (code `0b10011`). -/
def red4 (r : ℕ) : ℕ :=
  let r := if r.testBit 6 then r ^^^ (0b10011 <<< 2) else r
  let r := if r.testBit 5 then r ^^^ (0b10011 <<< 1) else r
  if r.testBit 4 then r ^^^ 0b10011 else r

/-- Elements of `𝔽₁₆` as 4-bit codes. -/
structure GF16 where
  /-- The 4-bit code. -/
  v : Fin 16
  deriving DecidableEq

namespace GF16

/-- The element with code `n`. -/
def g (n : Fin 16) : GF16 := ⟨n⟩

instance : Zero GF16 := ⟨⟨0⟩⟩
instance : One GF16 := ⟨⟨1⟩⟩
instance : Add GF16 := ⟨fun a b => ⟨⟨(a.v.val ^^^ b.v.val) % 16, Nat.mod_lt _ (by decide)⟩⟩⟩
instance : Mul GF16 :=
  ⟨fun a b => ⟨⟨red4 (clmul4 a.v.val b.v.val) % 16, Nat.mod_lt _ (by decide)⟩⟩⟩
instance : Neg GF16 := ⟨fun a => a⟩
instance : Sub GF16 := ⟨fun a b => a + b⟩

/-- `a⁻¹ = a¹⁴`. -/
def inv' (a : GF16) : GF16 :=
  let a2 := a * a
  let a4 := a2 * a2
  let a8 := a4 * a4
  a8 * a4 * a2

instance : Inv GF16 := ⟨inv'⟩

/-- `GF16 ≃ Fin 16`. -/
def equivFin : GF16 ≃ Fin 16 where
  toFun := v
  invFun := mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance : Fintype GF16 := Fintype.ofEquiv (Fin 16) equivFin.symm

theorem add_assoc' : ∀ a b c : GF16, a + b + c = a + (b + c) := by decide
theorem add_comm' : ∀ a b : GF16, a + b = b + a := by decide
theorem zero_add' : ∀ a : GF16, 0 + a = a := by decide
theorem add_zero' : ∀ a : GF16, a + 0 = a := by decide
theorem neg_add_cancel' : ∀ a : GF16, -a + a = 0 := by decide
theorem mul_assoc' : ∀ a b c : GF16, a * b * c = a * (b * c) := by decide
theorem mul_comm' : ∀ a b : GF16, a * b = b * a := by decide
theorem one_mul' : ∀ a : GF16, 1 * a = a := by decide
theorem mul_one' : ∀ a : GF16, a * 1 = a := by decide
theorem zero_mul' : ∀ a : GF16, 0 * a = 0 := by decide
theorem mul_zero' : ∀ a : GF16, a * 0 = 0 := by decide
theorem left_distrib' : ∀ a b c : GF16, a * (b + c) = a * b + a * c := by decide
theorem right_distrib' : ∀ a b c : GF16, (a + b) * c = a * c + b * c := by decide
theorem mul_inv_cancel' : ∀ a : GF16, a ≠ 0 → a * a⁻¹ = 1 := by decide
theorem inv_zero' : (0 : GF16)⁻¹ = 0 := by decide
theorem zero_ne_one' : (0 : GF16) ≠ 1 := by decide

instance : CommRing GF16 where
  add_assoc := add_assoc'
  zero_add := zero_add'
  add_zero := add_zero'
  add_comm := add_comm'
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  mul_comm := mul_comm'
  neg_add_cancel := neg_add_cancel'
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg := fun _ _ => rfl

instance : Field GF16 where
  mul_inv_cancel := mul_inv_cancel'
  inv_zero := inv_zero'
  exists_pair_ne := ⟨0, 1, zero_ne_one'⟩
  nnqsmul := _
  qsmul := _

theorem two_eq_zero' : (2 : GF16) = 0 := by decide

instance : CharP GF16 2 := CharTwo.of_one_ne_zero_of_two_eq_zero zero_ne_one'.symm two_eq_zero'

theorem card_eq : Fintype.card GF16 = 16 := by decide

end GF16

end Hitting
