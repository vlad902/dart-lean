module

public import DartLean.Slop.FPF.FPFNoetherianOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_100548` — a Noetherian FPF right Kasch ring is quasi-Frobenius

**Citation** (`T_100548/CITE.yaml`): T. G. Faticoni, *FPF rings I: The Noetherian case*,
Comm. Algebra 13 (1985) 2119–2136, Theorem 1.6 (`C(0) = C(N)`); the Kasch step and the assembly
are our own.

**Proof** (`FPFNoeth.P_19_of_kasch`, left-handed; the right-handed row is the same statement for
`Rᵐᵒᵖ`).
* Left Kasch + left Noetherian: if `c` is regular and `R c ≠ R`, a maximal `M ⊇ R c` has
  `R ⧸ M ↪ R`, i.e. `M y = 0` for some `y ≠ 0`, so `c y = 0`; hence `a c = 1`, and
  Dedekind-finiteness makes every regular element a unit (`FPFNoeth.isUnit_of_kasch`).
* `C(N) ⊆ C(0)` (`FPFNoeth.exists_regMod_reg`, Faticoni 1.6(a)) and Goldie's theorem for the
  semiprime Noetherian ring `R ⧸ N`: every essential left ideal of `R ⧸ N` contains a regular
  element, which lifts to `C(N)`, hence to a unit; so `R ⧸ N` is semisimple, `R` is semiprimary,
  and Hopkins–Levitzki makes `R` Artinian (`FPFNoeth.isArtinianRing_of_forall_isUnit`).
* An Artinian left FPF ring is QF (`T_256`).
-/

variable {R : Type u} [Ring R]

/-- **T_100548, mirror** (side codes `1 ∧ 1 ∧ 2 ⟹ 0`): *FPF (both sides) ∧ Noetherian (both sides) ∧
left Kasch ⟹ QF*. -/
theorem T_100548_left :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ (P_64.left R ∧ P_64.right R) ∧ P_81.left R →
      P_19 R :=
  fun ⟨⟨h79l, h79r⟩, ⟨h64l, h64r⟩, h81⟩ => FPFNoeth.P_19_of_kasch h81 h79l h79r h64l h64r

/-- **T_100548** (side codes `1 ∧ 1 ∧ 3 ⟹ 0`): *FPF (both sides) ∧ Noetherian (both sides) ∧ right
Kasch ⟹ QF*. -/
@[dart_ring_theorem]
theorem T_100548 :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ (P_64.left R ∧ P_64.right R) ∧ P_81.right R →
      P_19 R := by
  rintro ⟨⟨h79l, h79r⟩, ⟨h64l, h64r⟩, h81⟩
  have : IsNoetherianRing R := h64l
  have hop : P_19 Rᵐᵒᵖ := FPFNoeth.P_19_of_kasch (R := Rᵐᵒᵖ) h81 h79r
    (P_79.well_defined (RingEquiv.opOp R) h79l) h64r
    (isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R))
  exact (SymmetricRingProperty.symmetric_iff R P_19).mpr hop

end DartLean
