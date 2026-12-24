module

public import DartLean.Slop.Modules.FinitelyCogenerated
public import DartLean.Slop.CountableIBNHelpers
public import DartLean.Slop.RingTheorems.T_102411
public import DartLean.Slop.RingTheorems.T_102553
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.RingProperties.P_149.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_102463` — f.g. left socle ∧ right simple-injective ∧ countable ⟹ f.g. right socle

**Statement** (`T_102463/LOG.yaml`, side codes `2:99 ∧ 3:107 ∧ 0:149 ⟹ 3:99`): *a countable,
right simple-injective ring with finitely generated left socle has finitely generated right
socle*.

**Proof.**  Work in `A = Rᵐᵒᵖ`, where the hypotheses are `P_107.left A`, `P_149 A`, and
`(Ring.socle Aᵐᵒᵖ).FG`, and the goal is `(Ring.socle A).FG`.

* `RightSIFgSocle.finite_isotypicComponents` gives that `isotypicComponents A A` is finite:
  under left mininjectivity each isotypic component of the socle maps into the opposite socle.
* Each isotypic component `C` is isomorphic to `ι →₀ W` for a simple left ideal `W`
  (`IsIsotypicOfType.linearEquiv_finsupp`).  Since `A` is countable and left simple-injective,
  `CountableIBN.finite_of_countable` forces `ι` to be finite (the coordinate projections extend
  to right multipliers, embedding `Set ι` into `A`).  Thus `C ≃ₗ (ι →₀ W)` is a finite sum of
  copies of the simple, hence finitely generated, module `W`, so `C.FG`.
* Finally `Ring.socle A = sSup (isotypicComponents A A)` and `Submodule.fg_iSup` over the
  finite index type gives `(Ring.socle A).FG`.

No published source is known; the proof is this project's own.
-/

namespace T102463

open SICountableSocle

variable {A : Type u} [Ring A]

/-- **Core of `T_102463`**: in a countable left simple-injective ring with finitely generated
right socle, the left socle is finitely generated. -/
theorem fg_socle [Countable A] (hsi : P_107.left A)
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
    have hι : Finite ι := CountableIBN.finite_of_countable hsi W c.val e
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

end T102463

variable {R : Type u} [Ring R]

/-- **T_102463** (matching `T_102463/LOG.yaml`, side codes `2:99 ∧ 3:107 ∧ 0:149 ⟹ 3:99`):
*countable ∧ finitely generated left socle ∧ right simple-injective ⟹ finitely generated right
socle.* -/
@[dart_ring_theorem]
theorem T_102463 : P_99.left R ∧ P_107.right R ∧ P_149 R → P_99.right R := by
  rintro ⟨h99, h107, h149⟩
  have h99' : (Ring.socle (Rᵐᵒᵖ)ᵐᵒᵖ).FG := P_99.well_defined (RingEquiv.opOp R) h99
  have : Countable Rᵐᵒᵖ := P_149.symmetric h149
  exact T102463.fg_socle (A := Rᵐᵒᵖ) h107 h99'

end DartLean
