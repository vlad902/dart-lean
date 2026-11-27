module

public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.Socle.VRingLeftNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # `T_100314` — right V-ring: finite left uniform dimension ⟺ left Goldie

`T_100314/LOG.yaml`: "ring is finite uniform dimension on the left AND ring is V ring on the right
<==> ring is Goldie on the left AND ring is V ring on the right".

**Citation** (`T_100314/CITE.yaml`): A. A. Tuganbaev, *Max rings and V-rings*, Handbook of
Algebra Vol. 3 (2003), 565–584, **3.2(2)**, the "(resp. left)" reading (after G. Baccella,
*Generalized V-rings and von Neumann regular rings*, Rend. Sem. Mat. Univ. Padova **72** (1984)):
the V-ring hypothesis stays on the right, the dimension/Goldie conditions move to the left.  The
source assumes `R` semiprime, which is implied by right V-ring (`T_100439`, `T_143`).

**Proof.**  `⟸` is trivial.  `⟹`: a right V-ring is left nonsingular (Michler–Villamayor 1973,
Cor. 2.2 + Lemma 2.3(b), `isLeftNonsingular_of_P_75_right`), and in a left nonsingular ring of
finite left uniform dimension left annihilators are closed left ideals, hence satisfy ACC
(`P_86_left_of_P_75_right_of_P_85_left`).  This avoids Baccella's 1980 Lemma 4.3, on which the
right-hand version (Tuganbaev 3.2(2), right side) depends and which is false
(`not_baccella1980_lemma43`); the right-hand version itself is false too
(`not_tuganbaev2003_3_2_2`; see `docs/errata.md`). -/

variable {R : Type u} [Ring R]

/-- **T_100314** (DaRT side codes `2 ∧ 3 ⟺ 2 ∧ 3`): for a right V-ring (`PROP_000075` right),
finite left uniform dimension (`PROP_000085`) ⟺ left Goldie (`PROP_000086`). -/
@[dart_ring_theorem]
theorem T_100314 : P_85.left R ∧ P_75.right R ↔ P_86.left R ∧ P_75.right R :=
  ⟨fun ⟨hdim, hV⟩ => ⟨P_86_left_of_P_75_right_of_P_85_left hV hdim, hV⟩,
    fun ⟨h, hV⟩ => ⟨h.1, hV⟩⟩

end DartLean
