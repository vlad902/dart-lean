module

public import DartLean.Slop.PI.PIVRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_100316` — a PI ring is a right V-ring iff it is von Neumann regular

**Citation** (`T_100316/CITE.yaml`): A. A. Tuganbaev, *Rings whose nonzero modules have maximal
submodules*, J. Math. Sci. **109** (2002), no. 3, 1589–1640, **6.9** ((1) ⟺ (4), for rings all of
whose right primitive factor rings are Artinian — which holds for PI rings by Kaplansky's theorem;
originally Armendariz–Fisher / Baccella).

**Statement vs. the entry.**  Same row; the left-handed version is `T_100316_left`, and
`T_100316_both` gives the V-ring property on both sides from regularity.

**Proof.**  `⟹`: a left V-ring is a left max ring (`T_387`), so with PI it is strongly π-regular
(`T_100100_of_P_51_left`); prime factors of a π-regular PI ring are simple Artinian, hence
regular, and every factor ring of a V-ring is semiprime, so Fisher–Snider (Pacific J. Math. 54
(1974), Cor. 1.3) gives regularity.  `⟸`: for a maximal left ideal `J`, `R ⧸ ann(R ⧸ J)` is
simple Artinian (Kaplansky) and a regular ring has `P ∩ L = P L`, which makes `R ⧸ J` satisfy
Baer's criterion; Villamayor's criterion finishes (`PIVRing`). -/

variable {R : Type u} [Ring R]

/-- Left-handed **T_100316**: a PI ring is a left V-ring iff it is von Neumann regular. -/
theorem T_100316_left (hPI : P_51 R) : P_75.left R ↔ P_14 R :=
  ⟨PIVRing.isVonNeumannRegular_of_P_51_of_P_75_left hPI,
    PIVRing.P_75_left_of_P_51_of_isVonNeumannRegular hPI⟩

/-- **T_100316** (DaRT side codes `3 ∧ 0 ⟺ 0 ∧ 0`): a PI ring (`PROP_000051`) is a right V-ring
(`PROP_000075` right) iff it is von Neumann regular (`PROP_000014`). -/
@[dart_ring_theorem]
theorem T_100316 :
    P_51 R ∧ P_75.right R ↔ P_51 R ∧ P_14 R :=
  and_congr_right_iff.mpr fun hPI => by
  rw [SymmetricRingProperty.symmetric_iff' R P_14]
  exact T_100316_left (R := Rᵐᵒᵖ) ((SymmetricRingProperty.symmetric_iff' R P_51).mp hPI)

/-- A regular PI ring is a V-ring on both sides. -/
theorem T_100316_both (hPI : P_51 R) (hreg : P_14 R) : P_75.left R ∧ P_75.right R :=
  ⟨(T_100316_left hPI).mpr hreg, ((and_congr_right_iff.mp T_100316 hPI)).mpr hreg⟩

end DartLean
