module

public import DartLean.Slop.Socle.MarkovMaxPICore

@[expose] public section

universe u

namespace DartLean

/-! # `T_100165` — PI ring: right max ring ⟺ left max ring

**Citation** (`T_100165/CITE.yaml`): V. T. Markov, *On B-rings with a polynomial identity*, Trudy
Sem. Petrovsk. **7** (1981) 232–238; Engl. transl. J. Soviet Math. **31** (1985) 3238–3242,
**Corollary 1.8** (a right max ring with a polynomial identity is a left max ring and conversely);
also stated as A. A. Tuganbaev, *Rings Close to Regular*, Kluwer (2002), Exercise 26.15(1).

**Proof.**  Markov's route: Thm 1.4 (`R` max ⟺ `R ⧸ J` max ∧ `J` T-nilpotent), Prop. 1.7 (PI:
right T-nilpotent ⟺ left), and Thm 1.5 (1) ⟺ (2) for the semiprime PI ring `R ⧸ J`
(`MarkovMaxPI.P_148_right_iff_left_of_core`).  The core of Thm 1.5 (Markov Lemmas 2.3–2.5) is
`MarkovMaxPICore.coreMax`, proved with Rowen's theorem and Formanek central coordinates in place of
Markov's Azumaya/Artin–Procesi step.

**Generalization.**  None: the statement is exactly the entry. -/

variable {R : Type u} [Ring R]

/-- **T_100165**: a PI ring (`PROP_000051`) is a right max ring iff it is a left max ring
(`PROP_000148` right ⟺ left). -/
@[dart_ring_theorem]
theorem T_100165 :
    P_51 R ∧ P_148.right R ↔ P_51 R ∧ P_148.left R :=
  and_congr_right_iff.mpr fun hPI => MarkovMaxPI.P_148_right_iff_left_of_core MarkovMaxPICore.coreMax hPI

end DartLean
