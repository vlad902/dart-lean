module

public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.Injectivity.BilateralSIHelpers
public import DartLean.Slop.RingTheorems.T_102553
public import Mathlib.RingTheory.SimpleModule.Isotypic

@[expose] public section

universe u

namespace DartLean

/-! # `T_102554` — subdirectly irreducible ∧ simple-injective (L) ∧ simple-injective (R) ⟹ f.g. socle (L)

**Statement** (`T_102554/LOG.yaml`, side codes `0:178 ∧ 2:107 ∧ 3:107 ⟹ 2:99`): *in a
subdirectly irreducible, left and right simple-injective ring the left socle is finitely
generated*.

**Proof.**  The left socle is the supremum of the
isotypic components of `_R R` (`SICountableSocle.socle_eq_sSup_isotypicComponents`), which are
pairwise disjoint two-sided ideals; subdirect irreducibility (`P_178`) makes there at most one
(`SICountableSocle.subsingleton_isotypicComponents`).  If there is none the socle is `⊥`;
otherwise the socle is a single isotypic component `C` of some simple left ideal `W`, so
`C ≃ₗ ⊕_ι W`.  Bilateral simple-injectivity makes `ι` finite
(`BilateralSI.finite_of_bilateral`, proved in `BilateralSIHelpers.lean` by the coordinate-sum
argument).  Then `length C = |ι| < ⊤`, so `C` is Noetherian and finitely
generated.

No published source is known; the proof is this project's own.
-/

namespace SIBilateralSocle

variable {R : Type u} [Ring R]

/-- **Core of `T_102554`**: subdirectly irreducible ∧ left simple-injective ∧ right
simple-injective ⟹ finitely generated left socle. -/
theorem fg_socle (h178 : P_178 R) (hL : P_107.left R) (hR : P_107.right R) :
    (Ring.socle R).FG := by
  classical
  have hsub := SICountableSocle.subsingleton_isotypicComponents (R := R) h178
  have hsoc := SICountableSocle.socle_eq_sSup_isotypicComponents (R := R)
  rcases isEmpty_or_nonempty (isotypicComponents R R) with hE | hne
  · have hbot : Ring.socle R = ⊥ := by
      rw [hsoc]
      have hempty : isotypicComponents R R = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => hE.false ⟨x, hx⟩
      rw [hempty, sSup_empty]
    rw [hbot]
    exact Submodule.fg_bot
  · obtain ⟨c⟩ := hne
    have hsup : sSup (isotypicComponents R R) = c.val := by
      apply le_antisymm
      · refine sSup_le fun d hd => ?_
        have hcd : (⟨d, hd⟩ : isotypicComponents R R) = c := Subsingleton.elim _ _
        exact le_of_eq (congrArg Subtype.val hcd)
      · exact le_sSup c.property
    have hsoc_eq : Ring.socle R = c.val := by rw [hsoc, hsup]
    obtain ⟨W, hW, hcW⟩ := c.property
    let _ : IsSimpleModule R W := hW
    have hI : IsIsotypicOfType R c.val W := by
      rw [hcW]
      exact IsIsotypicOfType.isotypicComponent R R W
    obtain ⟨ι, ⟨e⟩⟩ := hI.linearEquiv_finsupp
    have : Finite ι := BilateralSI.finite_of_bilateral hL hR e
    have hlen : Module.length R c.val ≠ ⊤ := by
      rw [e.length_eq, Module.length_finsupp, Module.length_eq_one_iff.mpr hW, mul_one]
      exact ENat.card_lt_top_of_finite.ne
    have : IsFiniteLength R c.val := Module.length_ne_top_iff.mp hlen
    have : IsNoetherian R c.val := (isFiniteLength_iff_isNoetherian_isArtinian.mp this).1
    have hfg : c.val.FG := Module.Finite.iff_fg.mp inferInstance
    rw [hsoc_eq]
    exact hfg

end SIBilateralSocle

variable {R : Type u} [Ring R]

/-- **T_102554** (matching `T_102554/LOG.yaml`, side codes `0:178 ∧ 2:107 ∧ 3:107 ⟹ 2:99`):
*subdirectly irreducible ∧ left simple-injective ∧ right simple-injective ⟹ finitely generated
left socle*. -/
@[dart_ring_theorem]
theorem T_102554 : P_178 R ∧ P_107.left R ∧ P_107.right R → P_99.left R :=
  fun ⟨h178, hL, hR⟩ => SIBilateralSocle.fg_socle h178 hL hR

end DartLean
