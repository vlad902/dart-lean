module

public import DartLean.RingProperties.P_114.Def
public import DartLean.RingProperties.P_115.Def
public import DartLean.Slop.CommutativeAlgebra.RegularLocalUFD

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000316`: "ring is regular local ===> ring is unique factorization domain".

This is the **Auslander–Buchsbaum theorem** (1959), correct as DART records it and needing no
extra hypothesis (Matsumura, *Commutative Ring Theory*, Thm. 20.3; Stacks 0AFT).

* the commutativity component is free — `P_115` and `P_114` are both built with
  `SymmetricRingProperty.ofCommRingProperty`, so the conclusion's `IsMulCommutative R` witness is
  the hypothesis's own;
* `IsDomain R` comes from `MathlibPRs.PR28683`'s `instance [IsRegularLocalRing R] : IsDomain R`
  (mathlib4#28683, "regular local ring is a domain");
* `UniqueFactorizationMonoid R` is `DartLean.uniqueFactorizationMonoid_of_isRegularLocalRing`,
  proved in `DartLean/Slop/CommutativeAlgebra/RegularLocalUFD.lean`. -/
@[dart_ring_theorem]
theorem T_316 : P_115 R → P_114 R := by
  dsimp [P_115, P_114]
  rintro ⟨hcomm, hreg⟩
  refine ⟨hcomm, ?_⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have : IsRegularLocalRing R := hreg
  exact ⟨inferInstance, uniqueFactorizationMonoid_of_isRegularLocalRing R⟩

end DartLean
