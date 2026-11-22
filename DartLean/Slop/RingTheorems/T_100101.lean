module

public import DartLean.Slop.Socle.MarkovMaxPICore

@[expose] public section

universe u

namespace DartLean

/-! # `T_100101` — semiprime PI ring: right max ring ⟺ π-regular

**Citation** (`T_100101/CITE.yaml`): V. T. Markov, *On B-rings with a polynomial identity*, Trudy
Sem. Petrovsk. **7** (1981) 232–238; Engl. transl. J. Soviet Math. **31** (1985) 3238–3242,
**Theorem 1.5**, (2) ⟺ (10) (for a semiprime PI ring, right max ⟺ π-regular).  Also stated as
A. A. Tuganbaev, *Rings Close to Regular*, Kluwer (2002), Exercise 26.15(2).

**Proof.**  `⟹`: right max ⟹ condition (4) ⟹ strongly π-regular (`MarkovMaxPICore.coreSPR`) ⟹
π-regular (`T_125`).  `⟸`: π-regular ⟹ condition (4) (`centerRegularQuot_of_P_46`, Markov Lemma
2.9) ⟹ right max (`MarkovMaxPICore.coreMax`).

**Generalization.**  None in the statement (see `T_100100` for the companion equivalences). -/

variable {R : Type u} [Ring R]

/-- **T_100101**: a semiprime (`PROP_000011`) PI (`PROP_000051`) ring is a right max ring
(`PROP_000148` right) iff it is π-regular (`PROP_000046`). -/
@[dart_ring_theorem]
theorem T_100101 :
    P_51 R ∧ P_11 R ∧ P_148.right R ↔ P_51 R ∧ P_11 R ∧ P_46 R :=
  and_congr_right_iff.mpr fun hPI => and_congr_right_iff.mpr fun hsp => MarkovMaxPI.P_148_right_iff_P_46_of_core MarkovMaxPICore.coreMax MarkovMaxPICore.coreSPR hsp hPI

end DartLean
