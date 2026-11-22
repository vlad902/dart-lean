module

public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.CommutativeAlgebra.NormalAscent

@[expose] public section

universe u

namespace DartLean

/-! # `T_100114` — a regular ring is normal

**Citation** (`T_100114/CITE.yaml`): H. Matsumura, *Commutative Ring Theory*, Cambridge (1986),
Theorem 19.4, p. 157: "A regular ring is normal."  (Matsumura proves it via the normality
criterion of Theorem 11.5; the Lean proof below goes through Auslander–Buchsbaum instead.)

Proof: for every prime `p`, `R_p` is a regular local ring, hence a domain and a UFD
(`uniqueFactorizationMonoid_of_isRegularLocalRing`, `DartLean/Slop/CommutativeAlgebra/RegularLocalUFD.lean`), hence
integrally closed.  This is `IsRegularRing.isNormalRing` (`DartLean/Slop/CommutativeAlgebra/NormalAscent.lean`); the
theorem below only unfolds `P_116`/`P_118`.

**Statement vs entry:** identical; no strengthening (regular ⟹ Cohen–Macaulay is already in DaRT). -/

variable {R : Type u} [Ring R]

/-- **T_100114** (DaRT side codes `0 ⟹ 0`): *regular ⟹ normal*. -/
@[dart_ring_theorem]
theorem T_100114 : P_116 R → P_118 R := by
  rintro ⟨hcomm, hreg⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, fun p hp => ?_⟩
  exact IsRegularRing.isNormalRing R p hp

end DartLean
