module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_127.Def
public import DartLean.Slop.RingProperties.P_130.Def
public import DartLean.Slop.Excellence.MoriNagataKrull

@[expose] public section

universe u

namespace DartLean

/-! # `T_636` — a Noetherian normal domain is a Krull domain

DART `LOG_000636`: *"ring is commutative AND ring is Noetherian on the right AND ring is normal
domain ===> ring is Krull domain"*.

**Citation** (DaRT `CITE_000741`): H. Matsumura, *Commutative Ring Theory*, Cambridge (1986),
Theorem 12.4 (i), p. 88: "A Noetherian normal domain is a Krull ring" (Theorem 12.3 identifies the
defining family with the localizations at height 1 primes, as in DaRT's definition).

**Proof.**  This is the special case `B' = B` of the Mori–Nagata theorem
`isKrullDomainPred_integralClosure` (`DartLean/Slop/Excellence/MoriNagataKrull.lean`): the integral closure of
a Noetherian domain `B` in its fraction field is a Krull domain, and when `B` is integrally closed
that integral closure is `B` itself (`IsIntegralClosure.equiv`).  The Krull conditions transport
along the ring isomorphism (`IsKrullDomainPred.of_ringEquiv`).

**Sides.** `P_127`/`P_130` are `commutative_only`, so the commutativity hypothesis is not used
and the right Noetherian hypothesis is the left one (`RingProperty.left_iff_right_of_isMulCommutative`).
-/

/-- **A Noetherian integrally closed domain is a Krull domain** (Mori–Nagata with `B' = B`). -/
theorem isKrullDomainPred_of_isNoetherianRing (B : Type u) [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [IsIntegrallyClosed B] : IsKrullDomainPred B := by
  have h := isKrullDomainPred_integralClosure (B := B) (FractionRing B)
  let e : integralClosure B (FractionRing B) ≃ₐ[B] B :=
    IsIntegralClosure.equiv B (integralClosure B (FractionRing B)) (FractionRing B) B
  exact IsKrullDomainPred.of_ringEquiv e.toRingEquiv h

variable {R : Type u} [Ring R]

/-- DART `LOG_000636` (side codes `0 ∧ 3 ∧ 0 ⟹ 0`): *commutative ∧ right Noetherian ∧ normal
domain ⟹ Krull domain*. -/
@[dart_ring_theorem]
theorem T_636 : P_1 R ∧ P_64.right R ∧ P_127 R → P_130 R := by
  rintro ⟨-, hnoeth, h127⟩
  have hnoeth : P_64.left R :=
    (RingProperty.left_iff_right_of_isMulCommutative h127.1).mpr hnoeth
  dsimp only [P_127, P_130, P_64, SymmetricRingProperty.coe_apply, RingProperty.left] at *
  obtain ⟨hcomm, hdom, hic⟩ := h127
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hcomm, hdom, isKrullDomainPred_of_isNoetherianRing R⟩

end DartLean
