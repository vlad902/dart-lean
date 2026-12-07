module

public import DartLean.Slop.Rings.R_102239.Coefficients
public import DartLean.Slop.Idealization.SkewSquareZero
public import DartLean.Slop.TauCetiBridge.SkewPolynomialTwist
public import DartLean.Slop.Distributive.DistributiveCrossNoetherian

@[expose] public section

/-! # The shifted Björk quotient

The Björk square-zero ring has a chain of left ideals. On the right, the
proper image of the shift prevents the radical from being uniserial.
-/

namespace DartLean.R102239.Quotient

open R102239Coeff
open MulOpposite

noncomputable def shift : tail →+* tail where
  toFun x := ⟨σ x, shift_tail x.property⟩
  map_zero' := Subtype.ext (map_zero σ)
  map_one' := Subtype.ext (map_one σ)
  map_add' x y := Subtype.ext (map_add σ (x : K) (y : K))
  map_mul' x y := Subtype.ext (map_mul σ (x : K) (y : K))

noncomputable instance : MulSemiringAction (Multiplicative ℕ) tail := shift.powersMulSemiringAction

abbrev B := (SkewSquareZero.Dual tail)ᵐᵒᵖ

noncomputable def pair (a b : tail) : B := SkewSquareZero.opair a b

def fst (x : B) : tail := TrivSqZeroExt.fst x.unop

noncomputable def snd (x : B) : tail := (TrivSqZeroExt.snd x.unop).val

@[simp] theorem fst_pair (a b : tail) : fst (pair a b) = a := rfl
@[simp] theorem snd_pair (a b : tail) : snd (pair a b) = b := rfl

theorem pair_surjective (x : B) : ∃ a b, pair a b = x := ⟨fst x, snd x, rfl⟩

@[simp] theorem pair_zero : pair 0 0 = 0 := rfl
@[simp] theorem pair_one : pair 1 0 = 1 := rfl

theorem pair_add (a b c d : tail) : pair a b + pair c d = pair (a + c) (b + d) := rfl

theorem pair_mul (a b c d : tail) :
    pair a b * pair c d = pair (a * c) (a * d + b * shift c) := by
  apply unop_injective
  change SkewSquareZero.pair c d * SkewSquareZero.pair a b = _
  rw [SkewSquareZero.pair_mul, phi_powersMulSemiringAction shift]
  congr 1 <;> ring

theorem isUnit_pair {a b : tail} (ha : a ≠ 0) : IsUnit (pair a b) :=
  SkewSquareZero.isUnit_opair ha

theorem left_comparable (x y : B) : (∃ z, z * y = x) ∨ ∃ z, z * x = y := by
  rcases SkewSquareZero.op_ideal_total (Ideal.span {x}) (Ideal.span {y}) with h | h
  · exact Or.inl (Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self x)))
  · exact Or.inr (Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self y)))

theorem not_distributive_right : ¬ P_104.right B := by
  intro hd
  have hn : ¬ Function.Surjective ⇑(SkewPolynomial.φ : tail →+* tail) := by
    rw [phi_powersMulSemiringAction shift]
    intro h
    obtain ⟨a, ha⟩ := h ⟨variableAt 0, zeroVar_mem_tail⟩
    exact zeroVar_not_shift_tail ⟨a, a.property, congrArg Subtype.val ha⟩
  have : IsLocalRing (SkewSquareZero.Dual tail) :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z => by
      by_cases hz : TrivSqZeroExt.fst z = 0
      · right
        rw [← SkewSquareZero.pair_fst_snd (1 - z)]
        exact SkewSquareZero.isUnit_pair (by simp [hz])
      · left
        rw [← SkewSquareZero.pair_fst_snd z]
        exact SkewSquareZero.isUnit_pair hz
  apply SkewSquareZero.not_dual_ideal_total hn
  exact DistributiveCrossNoeth.P_76_left_of_local
    ((RingProperty.left_iff_right_op (P := P_104) (SkewSquareZero.Dual tail)).mpr hd)

end DartLean.R102239.Quotient
