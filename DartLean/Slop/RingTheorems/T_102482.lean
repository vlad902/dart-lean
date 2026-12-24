module

public import DartLean.Slop.Injectivity.BilateralSIHelpers
public import DartLean.Slop.Modules.FinitelyCogenerated
public import DartLean.Slop.RingTheorems.T_102411
public import DartLean.Slop.RingTheorems.T_102553
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_102482` — f.g. left socle ∧ bilateral simple-injectivity ⟹ f.g. right socle

**Statement** (`T_102482/LOG.yaml`, side codes `2:99 ∧ 2:107 ∧ 3:107 ⟹ 3:99`): *a left and
right simple-injective ring with finitely generated left socle has finitely generated right
socle*.

**Proof.**  Work in `A = Rᵐᵒᵖ`, where the hypotheses become `P_107.left A`,
`P_107.right A`, and `(Ring.socle Aᵐᵒᵖ).FG`, and the goal is `(Ring.socle A).FG`.

* `RightSIFgSocle.finite_isotypicComponents` gives that `isotypicComponents A A` is
  finite: under left mininjectivity each isotypic component of the left socle maps into the
  opposite socle.
* Each isotypic component `C` is isomorphic to `ι →₀ W` for a simple left ideal `W`
  (`IsIsotypicOfType.linearEquiv_finsupp`).  Bilateral simple-injectivity makes `ι` finite
  (`BilateralSI.finite_of_bilateral`).  Thus `C` is a finite sum of
  copies of the simple, hence finitely generated, module `W`, so `C.FG`.
* Finally `Ring.socle A = sSup (isotypicComponents A A)` and `Submodule.fg_iSup` over the
  finite index type gives `(Ring.socle A).FG`.

No published source is known; the proof is this project's own.
-/

namespace T102482

open SICountableSocle

variable {A : Type u} [Ring A]

/-- **Core of `T_102482`**: in a left and right simple-injective ring with finitely generated
right socle, the left socle is finitely generated. -/
theorem fg_socle (hsi : P_107.left A) (hsiR : P_107.right A)
    (hfg : (Ring.socle Aᵐᵒᵖ).FG) : (Ring.socle A).FG := by
  classical
  have hfin : (isotypicComponents A A).Finite :=
    RightSIFgSocle.finite_isotypicComponents hsi hfg
  have hcomp : ∀ c : isotypicComponents A A, c.val.FG := by
    intro c
    obtain ⟨W, hW, hcW⟩ := c.property
    let : IsSimpleModule A W := hW
    have hI : IsIsotypicOfType A c.val W := by
      rw [hcW]
      exact IsIsotypicOfType.isotypicComponent A A W
    obtain ⟨ι, ⟨e⟩⟩ := hI.linearEquiv_finsupp
    have hι : Finite ι := BilateralSI.finite_of_bilateral hsi hsiR e
    have hWfin : Module.Finite A W :=
      Module.Finite.iff_fg.mpr (fg_of_isSimpleModule W hW)
    have hfinW : Module.Finite A (ι →₀ W) := Module.Finite.finsupp
    have hcfin : Module.Finite A c.val := Module.Finite.equiv e.symm
    exact Module.Finite.iff_fg.mp hcfin
  have hsup : Ring.socle A = sSup (isotypicComponents A A) :=
    socle_eq_sSup_isotypicComponents
  rw [hsup, sSup_eq_iSup']
  have : Finite (isotypicComponents A A) := hfin
  exact Submodule.fg_iSup _ fun c => hcomp c

end T102482

variable {R : Type u} [Ring R]

/-- **T_102482** (matching `T_102482/LOG.yaml`, side codes `2:99 ∧ 2:107 ∧ 3:107 ⟹ 3:99`):
*finitely generated left socle ∧ left simple-injective ∧ right simple-injective ⟹ finitely
generated right socle.* -/
@[dart_ring_theorem]
theorem T_102482 : P_99.left R ∧ P_107.left R ∧ P_107.right R → P_99.right R := by
  rintro ⟨h99, h107L, h107R⟩
  have h99' : (Ring.socle (Rᵐᵒᵖ)ᵐᵒᵖ).FG := P_99.well_defined (RingEquiv.opOp R) h99
  have h107R' : P_107.right Rᵐᵒᵖ := (P_107.left_iff_right_op R).mp h107L
  exact T102482.fg_socle (A := Rᵐᵒᵖ) h107R h107R' h99'

end DartLean
