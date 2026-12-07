module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingTheorems.T_100382
public import DartLean.Slop.RingTheorems.T_100475

@[expose] public section

namespace DartLean

/-! # Semicommutative co-Hopfian rings with regular top are quasi-duo

Top regularity suffices in place of semilocality, and the conclusion holds on both sides.
The key argument makes the Jacobson quotient reduced without regularity: if `x² ∈ J(R)`, then
`1 - xy` has zero left annihilator because any element annihilating it also annihilates
`(1 - xy) + x(1 - xy)y = 1 - x²y²`, a unit. Left co-Hopfianity then gives that all `1 - xy`
are units, so `x ∈ J(R)`. Regularity and reducedness give an abelian exchange quotient,
which yields both quasi-duo properties.

The reducedness argument is this project's own. Lam–Dugas's criterion for exchange quotients
is used via `ExchangeQD.P_96_of_quotient`; no published source for the rule is known. -/

variable {R : Type*} [Ring R]

/-- Semicommutativity and left co-Hopfianity make the Jacobson quotient free of
nonzero square-zero elements. -/
theorem sq_eq_zero_quotient_jacobson_of_semicommutative_of_coHopfian
    (hsc : P_32 R) (hch : P_83.left R) (z : R ⧸ Ring.jacobson R) (hz : z * z = 0) :
    z = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hz
  rw [Ideal.Quotient.eq_zero_iff_mem, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  intro y
  suffices hu : IsUnit (1 - x * (-y)) by
    simpa only [mul_neg, sub_neg_eq_add] using hu
  generalize -y = t
  apply hch
  intro b hb
  have hv : IsUnit (1 - x * x * (t * t)) :=
    TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (Ideal.mul_mem_right _ _ hz)
  apply hv.mul_left_eq_zero.mp
  calc
    b * (1 - x * x * (t * t)) = b * (1 - x * t) + (b * x * (1 - x * t)) * t := by
      noncomm_ring
    _ = 0 := by rw [hb, hsc _ _ hb x, zero_mul, add_zero]

/-- The Jacobson quotient is reduced even without top regularity. -/
theorem isReduced_quotient_jacobson_of_semicommutative_of_coHopfian
    (hsc : P_32 R) (hch : P_83.left R) : IsReduced (R ⧸ Ring.jacobson R) :=
  DuoDistributive.isReduced_of_sq
    (sq_eq_zero_quotient_jacobson_of_semicommutative_of_coHopfian hsc hch)

/-- Semicommutative, left co-Hopfian, top regular rings are quasi-duo on both sides. -/
@[dart_ring_theorem]
theorem T_101387 : P_32 R ∧ P_83.left R ∧ P_31 R → P_96.left R ∧ P_96.right R := by
  rintro ⟨hsc, hch, hreg⟩
  have hsq := sq_eq_zero_quotient_jacobson_of_semicommutative_of_coHopfian hsc hch
  exact ExchangeQD.P_96_of_quotient
    (isExchange_of_vonNeumannRegular_of_isAbelianRing hreg (isAbelianRing_of_sq_eq_zero hsq)) hsq

/-- The opposite-ring version uses right co-Hopfianity. -/
theorem T_101387_right :
    P_32 R ∧ P_83.right R ∧ P_31 R → P_96.right R ∧ P_96.left R := by
  rintro ⟨hsc, hch, hreg⟩
  obtain ⟨hr, hl⟩ := T_101387 (R := Rᵐᵒᵖ) ⟨P_32.symmetric hsc, hch, P_31.symmetric hreg⟩
  exact ⟨hr, P_96.well_defined (RingEquiv.opOp R).symm hl⟩

end DartLean
