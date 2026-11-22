module

public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.Slop.RingProperties.P_169.Def
public import DartLean.Slop.Dimension.CatenaryDimOne
public import DartLean.Slop.Dimension.JacobsonHLocal
public import DartLean.Slop.RingTheorems.T_502

@[expose] public section

universe u

namespace DartLean

/-! # `T_100939` — Jacobson ∧ h-local domain ∧ Noetherian ⟹ universally catenary

**Strengthening.**  The rule as found reads *Jacobson ∧ almost maximal domain (`P_169`) ∧ Noetherian
⟹ universally catenary*; only the h-local property of an almost maximal domain is used, so the
hypothesis `P_169` is weakened to `P_166` (h-local domain; `P_169 ⟹ P_166` is `T_502`).  The
as-found form is `T_100939_of_P_169`.

**Proof.**  A Jacobson h-local domain has dimension `≤ 1` (`JacobsonHLocal.krullDimLE_one`: a nonzero
prime `P` lies in a unique maximal ideal `M`, and `P` is the intersection of the maximal ideals
over it, so `P = M`).  A Noetherian ring of dimension `≤ 1` is universally catenary (H. Matsumura,
*Commutative Ring Theory*, Thm 31.7, Cor. 2; `isUniversallyCatenaryRing_of_krullDimLE_one`).
Jacobson cannot be dropped: a Noetherian local domain that is not universally catenary (Nagata's
example) is h-local.

DaRT's publications were searched; no source states this combination, so `citation: []`. -/

variable {R : Type u} [Ring R]

/-- **T_100939** (matching `T_100939/LOG.yaml`, side codes `0:125 ∧ 0:166 ∧ 2:64 ⟹ 0:132`):
*Jacobson ∧ h-local domain ∧ Noetherian ⟹ universally catenary.* -/
@[dart_ring_theorem]
theorem T_100939 : P_125 R ∧ P_166 R ∧ P_64.left R → P_132 R := by
  rintro ⟨⟨hc, hjac⟩, ⟨_, hdom, hhl⟩, h64⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsJacobsonRing R := hjac
  have : IsDomain R := hdom
  have : IsNoetherianRing R := h64
  have := JacobsonHLocal.krullDimLE_one hhl
  exact ⟨hc, isUniversallyCatenaryRing_of_krullDimLE_one R⟩

/-- **T_100939, mirror** (side codes `0:125 ∧ 0:166 ∧ 3:64 ⟹ 0:132`). -/
theorem T_100939_right : P_125 R ∧ P_166 R ∧ P_64.right R → P_132 R := by
  rintro ⟨h125, h166, h64⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_132).mpr
    (T_100939 (R := Rᵐᵒᵖ) ⟨P_125.symmetric h125, P_166.symmetric h166, h64⟩)

/-- **T_100939 as found** (`0:125 ∧ 0:169 ∧ 2:64 ⟹ 0:132`): *Jacobson ∧ almost maximal domain ∧
Noetherian ⟹ universally catenary*, a corollary via `T_502` (`P_169 ⟹ P_166`). -/
theorem T_100939_of_P_169 : P_125 R ∧ P_169 R ∧ P_64.left R → P_132 R := fun ⟨h125, h169, h64⟩ =>
  T_100939 ⟨h125, T_502 h169, h64⟩

end DartLean
