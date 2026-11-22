module

public import DartLean.Slop.EventuallyToeplitz.SterSShift
public import Mathlib.RingTheory.Idempotents

@[expose] public section

namespace DartLean

universe u v

/-! # The `(0,0)` corner of Šter's `S(A, F)` is `A`

`E₀₀ = mu00 1` lies in `S(A, F)` (all rows past `0` vanish), is idempotent, and
`c ↦ c·E₀₀` is a ring isomorphism `A ≃+* E₀₀ S(A, F) E₀₀` (`SterS.cornerE00Equiv`): an element
`f` of the corner satisfies `f = E₀₀ f E₀₀ = (f₀₀)·E₀₀`. -/

namespace SterS

variable {A : Type u} [Ring A] (F : Type v) [CommRing F] [Algebra F A]

theorem rowsVanish_mu00 (c : A) : RowsVanish 1 (mu00 c) := by
  intro v i hi
  rw [mu00_apply, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

theorem mu00_mem_sub (c : A) : mu00 c ∈ sub A F := by
  refine ⟨isToeplitzTail_of_rowsVanish (rowsVanish_mu00 c), 1, fun i j hi => ?_⟩
  rw [(rowsVanish_mu00 c).entry hi j]
  exact Subring.zero_mem _

/-- `E₀₀` as an element of `S(A, F)`. -/
noncomputable def e00 : sub A F := ⟨mu00 1, mu00_mem_sub F 1⟩

theorem e00_idem : IsIdempotentElem (e00 F : sub A F) :=
  Subtype.ext (by change mu00 (1 : A) * mu00 1 = mu00 1; rw [mu00_mul, mul_one])

theorem apply_single_zero (f : E A) (c : A) (i : ℕ) :
    f (Finsupp.single 0 c) i = entry f i 0 * c := by
  have hs : (Finsupp.single 0 c : W A) = MulOpposite.op c • e 0 := by
    rw [e, Finsupp.smul_single, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
  rw [hs, map_smul, Finsupp.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rfl

/-- `E₀₀ f E₀₀ = (f₀₀) E₀₀`. -/
theorem mu00_one_mul_mul_mu00_one (f : E A) :
    mu00 (1 : A) * f * mu00 1 = mu00 (entry f 0 0) := by
  refine ext_of_single fun j b => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mu00_apply, mu00_apply, mu00_apply,
    one_mul, one_mul, apply_single_zero]

theorem mem_corner_mu00 (c : A) :
    (⟨mu00 c, mu00_mem_sub F c⟩ : sub A F) ∈ Subsemigroup.corner (e00 F) :=
  (Subsemigroup.mem_corner_iff (e00_idem F)).mpr
    ⟨Subtype.ext (by change mu00 (1 : A) * mu00 c = mu00 c; rw [mu00_mul, one_mul]),
     Subtype.ext (by change mu00 c * mu00 (1 : A) = mu00 c; rw [mu00_mul, mul_one])⟩

/-- **The `(0,0)` corner of `S(A, F)` is `A`.** -/
noncomputable def cornerE00Equiv : A ≃+* (e00_idem F (A := A)).Corner where
  toFun c := ⟨⟨mu00 c, mu00_mem_sub F c⟩, mem_corner_mu00 F c⟩
  invFun x := entry x.val.val 0 0
  left_inv c := entry_mu00_zero_zero c
  right_inv x := by
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff (e00_idem F)).mp x.property
    refine Subtype.ext (Subtype.ext ?_)
    change mu00 (entry x.val.val 0 0) = x.val.val
    rw [← mu00_one_mul_mul_mu00_one]
    have h1' : mu00 (1 : A) * x.val.val = x.val.val := congrArg Subtype.val h1
    have h2' : x.val.val * mu00 (1 : A) = x.val.val := congrArg Subtype.val h2
    rw [h1', h2']
  map_mul' c d := Subtype.ext (Subtype.ext (by
    change mu00 (c * d) = mu00 c * mu00 d
    rw [mu00_mul]))
  map_add' c d := Subtype.ext (Subtype.ext (by
    change mu00 (c + d) = mu00 c + mu00 d
    rw [mu00_add]))

end SterS

end DartLean
