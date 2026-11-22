module

public import DartLean.RingProperties.P_2.Def
public import DartLean.Slop.Rings.R_200.Inverse

@[expose] public noncomputable section

/-! # `RING_000200` is a division ring

Makar-Limanov (1985) §1, p. 119, and Kolesnikov (2000) §1: every nonzero element of
`A = ⋃ A_{m,n}` has a right inverse in `A` (`exists_twN_eq_one`, `Inverse.lean`), and a nontrivial
ring in which every nonzero element has a right inverse is a division ring. -/

namespace DartLean

/-- In a nontrivial ring where every nonzero element has a right inverse, every nonzero element
is a unit. -/
theorem isUnit_of_forall_right_inv {R : Type*} [Ring R] [Nontrivial R]
    (h : ∀ a : R, a ≠ 0 → ∃ b, a * b = 1) {a : R} (ha : a ≠ 0) : IsUnit a := by
  obtain ⟨b, hab⟩ := h a ha
  have hb : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact zero_ne_one hab
  obtain ⟨c, hbc⟩ := h b hb
  have hca : c = a := by rw [← one_mul c, ← hab, mul_assoc, hbc, mul_one]
  exact ⟨⟨a, b, hab, hca ▸ hbc⟩, rfl⟩

namespace R_200

open HahnSeries

variable {F : Type*} [Field F] [CharZero F]

/-- Every nonzero element of Makar-Limanov's `A` has a right inverse. -/
theorem exists_mul_eq_one {a : MLA F} (ha : a ≠ 0) : ∃ b : MLA F, a * b = 1 := by
  obtain ⟨m, n, hn, has, -⟩ := common_bound a.property a.property
  have ha0 : (a : F⟦Γ⟧) ≠ 0 := fun h => ha (Subtype.ext h)
  obtain ⟨y, hys, hy⟩ := exists_twN_eq_one hn has ha0
  refine ⟨⟨y, mem_Asub_of hn hys⟩, Subtype.ext ?_⟩
  simp only [coe_mul, coe_one]
  rw [star_eq_twN hn has hys, hy]

theorem isUnit_of_ne_zero {a : MLA F} (ha : a ≠ 0) : IsUnit a :=
  isUnit_of_forall_right_inv (fun _ hb => exists_mul_eq_one hb) ha

end R_200

/-- `PROP_000002` for `RING_000200`: Makar-Limanov's `A` is a division ring (skew field). -/
@[dart_ring_property]
theorem P_2_R_200 (prm : R_200.Param) : P_2 (R_200 prm) := by
  change IsDivisionRing (R_200.MLA prm.F)
  exact ⟨inferInstance, fun _ ha => R_200.isUnit_of_ne_zero ha⟩

/-- Makar-Limanov's skew field as a `DivisionRing`, extending the `Ring` instance. -/
noncomputable instance (prm : R_200.Param) : DivisionRing (R_200 prm) :=
  IsDivisionRing.toDivisionRing (P_2_R_200 prm)

example (prm : R_200.Param) :
    @DivisionRing.toRing (R_200 prm) inferInstance = (inferInstance : Ring (R_200 prm)) := by
  with_reducible_and_instances rfl

end DartLean
