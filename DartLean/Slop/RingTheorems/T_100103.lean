module

public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.RingProperties.P_5.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100103` — nonsingular + Kasch ⟹ semisimple

**Citation** (`T_100103/CITE.yaml`): B. Stenström, *Rings of Quotients*, Grundlehren 217,
Springer (1975), Chap. XI §5 Example 2, p. 236: a right nonsingular right Kasch ring (Stenström's
"no proper dense right ideals"; for nonsingular rings dense = essential) is semisimple.

**Statement vs entry.**  The theorem is the entry (right-handed hypotheses).  The core
(`KaschNonsingular.isSemisimpleRing_of_kasch_of_nonsingular`) is left-handed; the mirror holds, so
`LOG.yaml` has `symmetric: false`.

Proof: a proper essential left ideal lies in a maximal `T`; left Kasch gives `y ≠ 0` with
`T y = 0`, so `l(y) ⊇ T` is essential and `y ∈ Z_l = 0`.  With no proper essential left ideal,
every left ideal `L` is a summand (`L ⊕ L'` is essential for a complement `L'`). -/

variable {R : Type u} [Ring R]

/-- Left-handed form of `T_100103`. -/
theorem T_100103_left : P_73.left R ∧ P_81.left R → P_5 R := fun ⟨hns, hk⟩ =>
  KaschNonsingular.isSemisimpleRing_of_kasch_of_nonsingular hk hns

/-- **T_100103** (not a DaRT `LOG` id; rule in `T_100103/LOG.yaml`): Stenström, *Rings of Quotients*,
XI §5 Example 2 — a right nonsingular, right Kasch ring is semisimple. -/
@[dart_ring_theorem]
theorem T_100103 : P_73.right R ∧ P_81.right R → P_5 R := fun h =>
  (SymmetricRingProperty.symmetric_iff' R P_5).mpr (T_100103_left (R := Rᵐᵒᵖ) h)

end DartLean
