module

public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_127.Def
public import DartLean.Slop.RingProperties.P_130.Def
public import DartLean.Slop.Excellence.MoriNagataKrull

@[expose] public section

universe u

namespace DartLean

/-! # `T_100102` — a Noetherian normal domain is a Krull domain

**Citation** (`T_100102/CITE.yaml`): P. M. Cohn, *Free Ideal Rings and Localization in General
Rings*, Cambridge (2006), §6.1, p. 337 (a Noetherian integrally closed domain is a Krull domain;
classically Bourbaki, *Commutative Algebra* VII §1.3, Cor. of Prop. 9; Matsumura, *Commutative Ring
Theory*, Theorem 12.4).

**Proof.**  This is the special case `B' = B` of the Mori–Nagata theorem
`isKrullDomainPred_integralClosure` (`DartLean/Slop/Excellence/MoriNagataKrull.lean`): the integral closure of
a Noetherian domain `B` in its fraction field is a Krull domain, and when `B` is integrally closed
that integral closure is `B` itself (`IsIntegralClosure.equiv`).  The Krull conditions transport
along the ring isomorphism (`IsKrullDomainPred.of_ringEquiv`).

**Sides.** `P_127`/`P_130` are `commutative_only`, so the two sides of `P_64` coincide; only
`P_64.left` is used.

**Statement vs entry:** same row.  The Lean core `isKrullDomainPred_of_isNoetherianRing` needs only
one-sided (= two-sided, by commutativity) Noetherianity. -/

/-- **A Noetherian integrally closed domain is a Krull domain** (Mori–Nagata with `B' = B`). -/
theorem isKrullDomainPred_of_isNoetherianRing (B : Type u) [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [IsIntegrallyClosed B] : IsKrullDomainPred B := by
  have h := isKrullDomainPred_integralClosure (B := B) (FractionRing B)
  let e : integralClosure B (FractionRing B) ≃ₐ[B] B :=
    IsIntegralClosure.equiv B (integralClosure B (FractionRing B)) (FractionRing B) B
  exact IsKrullDomainPred.of_ringEquiv e.toRingEquiv h

variable {R : Type u} [Ring R]

/-- **T_100102** (DaRT side codes `1, 0 ⟹ 0`): *Noetherian (both sides) ∧ normal domain ⟹ Krull
domain*. -/
@[dart_ring_theorem]
theorem T_100102 : P_64.left R ∧ P_64.right R ∧ P_127 R → P_130 R := by
  rintro ⟨hnoeth, -, h127⟩
  dsimp only [P_127, P_130, P_64, SymmetricRingProperty.coe_apply, RingProperty.left] at *
  obtain ⟨hcomm, hdom, hic⟩ := h127
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hcomm, hdom, isKrullDomainPred_of_isNoetherianRing R⟩

end DartLean
