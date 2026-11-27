module

public import DartLean.Slop.FPF.FPFNoetherianSemiprime

@[expose] public section

universe u

namespace DartLean

/-! # `T_100549` — a semiprime Noetherian FPF ring is hereditary on both sides

**Citation** (`T_100549/CITE.yaml`): T. G. Faticoni, *FPF rings I: The Noetherian case*,
Comm. Algebra 13 (1985) 2119–2136, Theorem 2.4 (semiprime part), which rests on C. Faith and
S. Page, *FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS Lecture Note Series 88,
Cambridge University Press (1984), Theorem 4.17: a semiprime Noetherian FPF ring is a finite
product of bounded Dedekind prime rings.

**Proof** (`FPFNoetherianSemiprime.hereditary_of_fpf_noetherian_semiprime`).
* A left Noetherian ring is a finite product `∏ eᵢR` of directly irreducible rings, `eᵢ` central
  idempotents (`FPFNoetherianSemiprime.exists_blocks_le`).
* Each factor is semiprime and Noetherian on both sides, and FPF on both sides
  (`FPFNoetherianSemiprime.P_79_left_corner`: for an `eR`-module `M`, use the faithful `R`-module
  `M × R ⧸ Re`).
* A directly irreducible semiprime left FPF ring is prime (Faith–Page 3.4(1),
  `FPFGoldie.P_9_of_fpf_of_P_38`), so each factor is hereditary on both sides
  (`FPFNoetherianPrime.hereditary_of_fpf_noetherian_prime`), and a finite product of hereditary
  rings is hereditary (`MP_5_P_70`).

FPF and Noetherian are assumed on both sides because
`FPFNoetherianPrime.hereditary_of_fpf_noetherian_prime` needs them (see `docs/errata.md`). -/

variable {R : Type u} [Ring R]

/-- **T_100549**: *FPF (both sides) ∧ Noetherian (both sides) ∧ semiprime ⟹ hereditary (both
sides).* -/
@[dart_ring_theorem]
theorem T_100549 :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ (P_64.left R ∧ P_64.right R) ∧ P_11 R →
      P_70.left R ∧ P_70.right R := by
  rintro ⟨⟨hl, hr⟩, ⟨hNl, hNr⟩, hsp⟩
  exact FPFNoetherianSemiprime.hereditary_of_fpf_noetherian_semiprime hl hr hNl hNr hsp

end DartLean
