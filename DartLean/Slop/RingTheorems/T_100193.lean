module

public import DartLean.Slop.RingTheorems.T_100192

@[expose] public section

universe u

namespace DartLean

/-! # `T_100193` — a left semi-Artinian right V-ring is regular and semi-Artinian on both sides

**Citation** (`T_100193/CITE.yaml`): A. A. Tuganbaev, *Rings Close to Regular*, Kluwer (2002),
Lemma 22.3(5), p. 184 (the side-4 semi-Artinian hypothesis; with Lemma 22.2 and
Proposition 7.14(1)).

**Statement vs entry.**  Same as the entry; it is a special case of the general
`regular_semiArtinian_of_vRing_of_semiArtinian` (`T_100192.lean`): V-ring on either side and
semi-Artinian on either side. -/

variable {R : Type u} [Ring R]

/-- **T_100193**: left semi-Artinian `∧` right V-ring `⟹` von Neumann regular `∧` semi-Artinian on
both sides. -/
@[dart_ring_theorem]
theorem T_100193 (h : P_177.left R ∧ P_75.right R) : P_14 R ∧ P_177.right R ∧ P_177.left R :=
  regular_semiArtinian_of_vRing_of_semiArtinian (Or.inr h.2) (Or.inl h.1)

end DartLean
