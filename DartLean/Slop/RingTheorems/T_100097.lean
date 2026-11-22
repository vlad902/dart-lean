module

public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingTheorems.T_100097.FiniteLocalSocle

@[expose] public section

universe u

namespace DartLean

/-! # `T_100097` — a finite local ring with simple right socle is Frobenius

**Citation** (`T_100097/CITE.yaml`): T. Y. Lam, *Exercises in Modules and Rings*, Springer (2007),
comment to Exercise 16.2, p. 319 (citing W. Xue): for a finite local ring, `soc(R_R)` is simple
iff `soc(_R R)` is simple, so such rings are Frobenius.

**Statement vs entry.**  Same as the entry; the mirror (`T_100097_mirror`, simple *left* socle)
is proved too (so `symmetric: true` in `LOG.yaml`).

Proof: `FiniteLocalSocle.isSimpleModule_socle` (a cardinality version of the Dieudonné count)
turns the simple right socle into a simple left socle; `Dieudonne.P_19_of_isSimpleModule_socle`
(Lam, *Lectures*, Ex. 16.1: two-sided Artinian with both socles simple ⟹ QF) gives QF, and a
local QF ring is Frobenius (`P_18_of_isLocalRing_of_P_19`). -/

variable {R : Type u} [Ring R]

/-- Finite ∧ local ∧ both socles simple handled by the core; this is the shared endgame. -/
theorem P_18_of_finite_of_isLocalRing_of_P_98_right [Finite R] [IsLocalRing R]
    (hS : P_98.right R) : P_18 R := by
  have : Finite Rᵐᵒᵖ := Finite.of_equiv R MulOpposite.opEquiv
  have : IsArtinianRing R := isArtinian_of_finite
  have : IsArtinianRing Rᵐᵒᵖ := isArtinian_of_finite
  exact P_18_of_isLocalRing_of_P_19 R
    (Dieudonne.P_19_of_isSimpleModule_socle (FiniteLocalSocle.isSimpleModule_socle hS) hS)

/-- **T_100097** (DaRT side codes `0 ∧ 0 ∧ 3 ⟹ 0`): *finite ∧ local ∧ simple right socle ⟹
Frobenius*. -/
@[dart_ring_theorem]
theorem T_100097 : P_43 R ∧ P_23 R ∧ P_98.right R → P_18 R := by
  rintro ⟨hfin, hloc, hS⟩
  have : Finite R := hfin
  have : IsLocalRing R := hloc
  exact P_18_of_finite_of_isLocalRing_of_P_98_right hS

/-- Mirror of **T_100097**: *finite ∧ local ∧ simple left socle ⟹ Frobenius*. -/
theorem T_100097_mirror : P_43 R ∧ P_23 R ∧ P_98.left R → P_18 R := by
  rintro ⟨hfin, hloc, hS⟩
  have : Finite R := hfin
  have : IsLocalRing R := hloc
  have : Finite Rᵐᵒᵖ := Finite.of_equiv R MulOpposite.opEquiv
  have : IsLocalRing Rᵐᵒᵖ := isLocalRing_op R
  have h : P_18 Rᵐᵒᵖ := P_18_of_finite_of_isLocalRing_of_P_98_right
    ((RingProperty.left_iff_right_op R).mp hS)
  exact (SymmetricRingProperty.symmetric_iff R P_18).mpr h

end DartLean
