module

public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.Socle.VRingLeftNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # `T_100314` — semiprime right V-ring: finite left uniform dimension ⟺ left Goldie

**Citation** (`T_100314/CITE.yaml`): A. A. Tuganbaev, *Max rings and V-rings*, Handbook of
Algebra Vol. 3 (2003), 565–584, **3.2(2)**, the "(resp. left)" reading (after G. Baccella,
*Generalized V-rings and von Neumann regular rings*, Rend. Sem. Mat. Univ. Padova **72** (1984)):
the V-ring hypothesis stays on the right, the dimension/Goldie conditions move to the left.

**Statement vs. the entry.**  Same row.  `⟸` is trivial.  `⟹` does not need semiprimeness:
a right V-ring is left nonsingular (Michler–Villamayor 1973, Cor. 2.2 + Lemma 2.3(b),
`isLeftNonsingular_of_P_75_right`), and in a left nonsingular ring of finite left uniform
dimension left annihilators are closed left ideals, hence satisfy ACC
(`P_86_left_of_P_75_right_of_P_85_left`).  This avoids Baccella's
1980 Lemma 4.3, on which the right-hand version (Tuganbaev 3.2(2), right side) depends and which
is false (`not_baccella1980_lemma43`); the right-hand version itself is false too
(`not_tuganbaev2003_3_2_2`; see `docs/errata.md`). -/

variable {R : Type u} [Ring R]

/-- Hard direction of **T_100314** (Baccella 1984): a semiprime right V-ring of finite left uniform
dimension has ACC on left annihilators. -/
theorem T_100314_goldie (_hsp : P_11 R) (hV : P_75.right R) (hdim : P_85.left R) :
    P_86.left R :=
  P_86_left_of_P_75_right_of_P_85_left hV hdim

/-- **T_100314** (DaRT side codes `0 ∧ 3`: `2 ⟺ 2`): for a semiprime (`PROP_000011`) right V-ring
(`PROP_000075` right), finite left uniform dimension (`PROP_000085`) ⟺ left Goldie
(`PROP_000086`). -/
@[dart_ring_theorem]
theorem T_100314 :
    P_11 R ∧ P_75.right R ∧ P_85.left R ↔ P_11 R ∧ P_75.right R ∧ P_86.left R :=
  and_congr_right_iff.mpr fun hsp => and_congr_right_iff.mpr fun hV => ⟨T_100314_goldie hsp hV, fun h => h.1⟩

end DartLean
