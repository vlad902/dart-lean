module

public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingProperties.P_139.Def
public import DartLean.Slop.RingProperties.P_171.Def
public import DartLean.Slop.Excellence.J2LinearlyCompactConsequences

@[expose] public section

universe u

namespace DartLean

/-! # `T_101268` — J-2 ∧ maximal ring ⟹ universally Japanese

**Proof** (`J2LC.P_139_of_isJ2_of_P_170` in
`DartLean/Slop/Excellence/J2LinearlyCompactConsequences.lean`).  A maximal ring (`P_171`) is a
commutative linearly compact ring.  For a prime `P`, `R ⧸ P` is a J-2 (finite-type over `R`)
linearly compact domain, hence by the J-2 linearly compact domain core
(`J2LC.isNoetherianRing_and_isAdicComplete_of_isJ2_of_P_170`) a Noetherian complete local domain.
Its prime quotients are again Noetherian complete local domains, hence N-2 (Stacks 032W,
`isN2_of_isAdicComplete`), so `R ⧸ P` is universally Japanese by Nagata's theorem
(`P_139_of_isN2_quotient`, Stacks 0334).  A finite-type domain `S` over `R` is a finite-type
domain over `R ⧸ ker(R → S)`, so `R` is universally Japanese
(`P_139_of_forall_isPrime_exists_quotient`).

**Citation.**  No published source is known; neither for the key input (a J-2 linearly compact
domain is Noetherian). -/

variable {R : Type u} [Ring R]

/-- **T_101268**: *J-2 ∧ maximal ring ⟹ universally Japanese.* -/
@[dart_ring_theorem]
theorem T_101268 : P_134 R ∧ P_171 R → P_139 R := by
  rintro ⟨⟨hc, hJ⟩, ⟨_, hLC⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact J2LC.P_139_of_isJ2_of_P_170 hJ hLC

end DartLean
