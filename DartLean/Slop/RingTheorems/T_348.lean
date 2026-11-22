module

public import DartLean.RingProperties.P_140.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000348`: *"ring is Nagata `<==>` ring is Noetherian on the left and right AND
ring is universally Japanese."*

`P_64` (Noetherian) is a plain `RingProperty`, and DART's side code on it here is 1 ("on the
left and right"), formalized in this repo as `P_64.left R ∧ P_64.right R`.  `P_140` (Nagata) and
`P_139` (universally Japanese) are `SymmetricRingProperty`s built with `ofCommRingProperty`.

**Proof.** This is definitional unfolding plus commutativity.  `P_140` is *defined* as
`ofCommRingProperty (fun R ↦ P_139 R ∧ P_64.left R)`, so the content is entirely in reconciling
the one-sided `P_64.left` of that definition with DART's two-sided `P_64.left ∧ P_64.right`:

* forwards, the commutativity carried by `P_140`'s `ofCommRingProperty` wrapper gives
  `P_64.right R` from `P_64.left R` via `RingProperty.right_of_isMulCommutative`;
* backwards, the needed commutativity is recovered from `P_139 R` itself (which is likewise an
  `ofCommRingProperty` property), and the right-Noetherian half of the hypothesis is discarded.

So the two-sided Noetherian condition in DART's statement is redundant: for a commutative ring
left- and right-Noetherian agree. -/
@[dart_ring_theorem]
theorem T_348 : P_140 R ↔ (P_64.left R ∧ P_64.right R) ∧ P_139 R := by
  dsimp [P_140, P_139]
  constructor
  · rintro ⟨hcomm, hJ, hn⟩
    exact ⟨⟨hn, RingProperty.right_of_isMulCommutative hcomm hn⟩, hJ⟩
  · rintro ⟨⟨hn, -⟩, hJ⟩
    obtain ⟨hcomm, -⟩ := id hJ
    exact ⟨hcomm, hJ, hn⟩

end DartLean
