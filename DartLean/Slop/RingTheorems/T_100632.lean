module

public import DartLean.Slop.ChainConditions.CampsDicks
public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100632` — Dedekind finite ∧ left Kasch ⟹ right co-Hopfian

**Strengthened.**  The rule could be stated with "semilocal" (`P_24`); only Dedekind
finiteness (`P_41`) is used, and semilocal rings are Dedekind finite
(`T_100632_isDedekindFiniteMonoid_of_P_24`), so that version is `T_100632_of_P_24`.

**Citation.**  None: this project's own (two-line) proof.

**Proof.**  Let `x` have zero right annihilator.  If `R x ≠ R`, a maximal left ideal `m ⊇ R x`
has a nonzero right annihilator `y` by left Kasch (the image of `1 + m` under `R ⧸ m ↪ R`), and
`x y = 0`, a contradiction (`CampsDicks.exists_mul_eq_one_of_kasch_right` at `Rᵐᵒᵖ`).  So
`b x = 1` for some `b`, and Dedekind finiteness gives `x b = 1`: `x` is a unit.

An alternative proof (`x̄` not a unit of `R ⧸ J` ⟹ `x̄ ē = 0` for a primitive `ē`, whose simple left
module `R̄ ē` embeds in `R` by left Kasch as `R s`, `x s = 0`) is essentially the same argument through the
semisimple quotient.
-/

variable {R : Type u} [Ring R]

/-- **T_100632** (side codes `0:41 ∧ 2:81 ⟹ 3:83`): *Dedekind finite ∧ left Kasch ⟹ right
co-Hopfian* (every `x` with `x y = 0 ⟹ y = 0` is a unit). -/
@[dart_ring_theorem]
theorem T_100632 : P_41 R ∧ P_81.left R → P_83.right R := by
  rintro ⟨hdf, hK⟩ x hx
  have hK' : P_81.right Rᵐᵒᵖ := P_81.well_defined (RingEquiv.opOp R) hK
  obtain ⟨b, hb⟩ := CampsDicks.exists_mul_eq_one_of_kasch_right hK' hx
  have : IsDedekindFiniteMonoid Rᵐᵒᵖ := P_41.symmetric hdf
  exact ⟨⟨x, b, hb, mul_eq_one_symm hb⟩, rfl⟩

/-- **T_100632, mirror** (side codes `0:41 ∧ 3:81 ⟹ 2:83`). -/
theorem T_100632_left : P_41 R ∧ P_81.right R → P_83.left R := by
  rintro ⟨hdf, hK⟩ x hx
  obtain ⟨b, hb⟩ := CampsDicks.exists_mul_eq_one_of_kasch_right hK hx
  have : IsDedekindFiniteMonoid R := hdf
  exact ⟨⟨x, b, hb, mul_eq_one_symm hb⟩, rfl⟩

/-- A semilocal ring is Dedekind finite: `b x = 1` gives `x̄ b̄ = 1` in the Artinian ring
`R ⧸ J`, so `x b` is a unit and `x` has a right inverse. -/
theorem T_100632_isDedekindFiniteMonoid_of_P_24 (h24 : P_24 R) : P_41 R := by
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
  refine ⟨fun {b x} hbx => ?_⟩
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have h1 : π x * π b = 1 := mul_eq_one_symm (by rw [← map_mul, hbx, map_one])
  have hJ : 1 - x * b ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, h1, sub_self]
  have hu : IsUnit (x * b) := by
    have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ (-1)
    simpa [sub_eq_add_neg] using this
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  have hb : b = b * c := by
    calc b = b * (x * b * c) := by rw [hc, mul_one]
      _ = b * x * b * c := by simp only [mul_assoc]
      _ = b * c := by rw [hbx, one_mul]
  rw [hb, ← mul_assoc]
  exact hc

/-- **T_100632** with *semilocal* in place of Dedekind-finite and left Kasch (`0:24 ∧ 2:81 ⟹ 3:83`). -/
theorem T_100632_of_P_24 : P_24 R ∧ P_81.left R → P_83.right R :=
  fun ⟨h24, hK⟩ => T_100632 ⟨T_100632_isDedekindFiniteMonoid_of_P_24 h24, hK⟩

end DartLean
