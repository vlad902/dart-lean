module

public import DartLean.RingProperties.P_43.Def
public import DartLean.RingTheorems.T_8
public import DartLean.RingTheorems.T_109
public import DartLean.Slop.RingTheorems.T_94
public import DartLean.Slop.RingTheorems.T_164
public import DartLean.Slop.RingTheorems.T_270
public import DartLean.Slop.RingTheorems.T_380
public import DartLean.Slop.RingTheorems.T_551
public import DartLean.Slop.RingTheorems.T_552
public import DartLean.Slop.RingTheorems.T_563
public import DartLean.Slop.RingTheorems.T_100097.FiniteLocalSocle

@[expose] public section

universe u

namespace DartLean

/-! # `T_100097` — a finite ring with simple right socle is Frobenius

**Citation** (`T_100097/CITE.yaml`): T. Y. Lam, *Exercises in Modules and Rings*, Springer (2007),
comment to Exercise 16.2, p. 319 (citing W. Xue): for a finite local ring, `soc(R_R)` is simple
iff `soc(_R R)` is simple, so such rings are Frobenius.  Locality is implied by finite ∧ simple
right socle (`T_380`, from `T_164` and `T_563`).

The mirror (`T_100097_mirror`, simple *left* socle) is proved too.

Proof: a finite ring is right semi-Artinian (`T_109`, `T_8`, `T_94`, `T_551`), so its right socle
is essential (`T_552`); being simple, `R_R` is uniform (`T_270`), hence has no nontrivial
idempotents (`T_164`), and it is exchange (`T_563`), so it is local (`T_380`).
`FiniteLocalSocle.isSimpleModule_socle` (a cardinality version of the Dieudonné count)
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

/-- **T_100097** (DaRT side codes `0 ∧ 3 ⟹ 0`): *finite ∧ simple right socle ⟹ Frobenius*. -/
@[dart_ring_theorem]
theorem T_100097 : P_43 R ∧ P_98.right R → P_18 R := by
  rintro ⟨hfin, hS⟩
  have h177 : P_177.right R := T_551 (T_94 (T_8 (.inl (T_109 hfin).1))).1
  have h105 : P_105.right R := T_270 (R := Rᵐᵒᵖ) ⟨T_552 h177, hS⟩
  have := h105.1
  have : Nontrivial R := MulOpposite.unop_injective.nontrivial
  have : Finite R := hfin
  have : IsLocalRing R := T_380.mp ⟨T_563 h177, T_164 (.inr h105)⟩
  exact P_18_of_finite_of_isLocalRing_of_P_98_right hS

/-- Mirror of **T_100097**: *finite ∧ simple left socle ⟹ Frobenius*. -/
theorem T_100097_mirror : P_43 R ∧ P_98.left R → P_18 R := by
  rintro ⟨hfin, hS⟩
  have : Finite R := hfin
  have h : P_18 Rᵐᵒᵖ := T_100097 (R := Rᵐᵒᵖ)
    ⟨Finite.of_equiv R MulOpposite.opEquiv, (RingProperty.left_iff_right_op R).mp hS⟩
  exact (SymmetricRingProperty.symmetric_iff R P_18).mpr h

end DartLean
