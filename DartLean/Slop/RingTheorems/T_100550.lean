module

public import DartLean.Slop.FPF.FPFNoetherianIndecomposableQF
public import DartLean.Slop.FPF.FPFSemiprimeGoldie
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_19.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100550` — a directly irreducible Noetherian FPF ring that is not QF is prime

**Citation** (`T_100550/CITE.yaml`): T. G. Faticoni, *FPF rings I: The Noetherian case*,
Comm. Algebra 13 (1985) 2119–2136, Theorem 2.4: a directly irreducible ring that is FPF and
Noetherian (on both sides) is semiprime or quasi-Frobenius; together with C. Faith and S. Page,
*FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS Lecture Note Series 88,
Cambridge University Press (1984), 3.4(1): a directly irreducible semiprime FPF ring is prime.

**Proof.**
* `FPFNoeth.P_11_or_P_19`: such a ring is semiprime or QF (the non-semiprime half is
  `FPFNoeth.P_19_of_P_38_of_not_P_11` in `DartLean/Slop/FPF/FPFNoetherianIndecomposableQF.lean`).
* The QF branch contradicts the hypothesis; in the semiprime branch Faith–Page 3.4(1)
  (`FPFGoldie.P_9_of_fpf_of_P_38`) gives prime. -/

variable {R : Type u} [Ring R]

/-- **T_100550**: *FPF (both sides) ∧ Noetherian (both sides) ∧ directly irreducible ∧ not
quasi-Frobenius ⟹ prime.* -/
@[dart_ring_theorem]
theorem T_100550 :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ (P_64.left R ∧ P_64.right R) ∧ P_38 R ∧ ¬ P_19 R →
      P_9 R := by
  rintro ⟨⟨hl, hr⟩, ⟨hNl, hNr⟩, h38, hQF⟩
  rcases FPFNoeth.P_11_or_P_19 h38 hl hr hNl hNr with hsp | h19
  · exact FPFGoldie.P_9_of_fpf_of_P_38 hsp hl h38
  · exact absurd h19 hQF

end DartLean
