module

public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.Slop.Excellence.J2LinearlyCompactConsequences

@[expose] public section

universe u

namespace DartLean

/-! # `T_101267` — J-2 ∧ linearly compact ⟹ universally catenary

**Proof** (`J2LC.isUniversallyCatenaryRing_of_isJ2_of_P_170` in
`DartLean/Slop/Excellence/J2LinearlyCompactConsequences.lean`).  `R` is commutative (J-2 is
commutative-only).  For a prime `P`, `R ⧸ P` is a J-2 (finite-type over `R`) linearly compact
domain, hence by the J-2 linearly compact domain core (`J2LC.isNoetherianRing_and_isAdicComplete_of_isJ2_of_P_170`)
a Noetherian complete local domain, hence universally catenary (Cohen structure theorem:
a quotient of a regular local ring; Stacks 0AW6).  Universal catenarity can be checked modulo a
prime below every prime (`IsUniversallyCatenaryRing.of_forall_isPrime_exists_quotient`): chains
of primes of a finite-type `R`-algebra `S` above a prime `Q` live in `S ⧸ (Q ∩ R) S`, a
finite-type `R ⧸ (Q ∩ R)`-algebra.

**Citation.**  No published source is known; neither for the key input (a J-2 linearly compact
domain is Noetherian). -/

variable {R : Type u} [Ring R]

/-- **T_101267**: *J-2 ∧ linearly compact (left) ⟹ universally catenary.* -/
@[dart_ring_theorem]
theorem T_101267 : P_134 R ∧ P_170.left R → P_132 R := by
  rintro ⟨⟨hc, hJ⟩, hLC⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, J2LC.isUniversallyCatenaryRing_of_isJ2_of_P_170 hJ hLC⟩

/-- Mirror of **T_101267** (the ring is commutative, so the sides agree). -/
theorem T_101267_right : P_134 R ∧ P_170.right R → P_132 R := by
  rintro ⟨h134, hLC⟩
  exact T_101267 ⟨h134,
    (RingProperty.left_iff_right_of_isMulCommutative h134.1).mpr hLC⟩

end DartLean
