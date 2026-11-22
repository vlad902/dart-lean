module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.ChainConditions.GinnMoss

@[expose] public section

universe u

namespace DartLean

/-! # `T_100135` — a two-sided Noetherian ring is Artinian iff its right socle is essential and
finitely generated

**Citation** (`T_100135/CITE.yaml`): C. Faith, *Rings and Things and a Fine Array of Twentieth
Century Associative Algebra*, AMS (1999), Theorem 7.8 (Ginn and Moss), p. 140; the original is
S. M. Ginn and P. B. Moss, *Finitely embedded modules over Noetherian rings*, Bull. Amer. Math.
Soc. 81 (1975), 709–710 (Theorem, case `M = R`).

**Proof** (`DartLean/Slop/ChainConditions/GinnMoss.lean`).  `⟹`: an Artinian ring has an essential socle, and a
Noetherian ring a finitely generated one.  `⟸` is the Ginn–Moss theorem: the annihilator of the
essential socle is nilpotent (Mewborn–Winton), the quotient by it is Artinian (Lenagan's lemma,
proved via Goldie's theorem for prime Noetherian rings), so the ring is Artinian on one side,
hence semiprimary, hence Artinian on the other side too (Hopkins–Levitzki).

**Strengthening.**  The `⟸` direction does not use the "finitely generated socle" hypothesis
(`PROP_000099`, right): it is automatic for a right Noetherian ring.  This is recorded as
`T_100135_of_essential` (two-sided Noetherian ∧ essential right socle ⟹ Artinian on both sides);
the `LOG.yaml` row keeps DaRT's `⟺` shape with both socle conditions. -/

open GinnMoss

/-- `⟸` without the finitely-generated-socle hypothesis: a left and right Noetherian ring with
essential right socle is left and right Artinian (Ginn–Moss). -/
theorem T_100135_of_essential {R : Type u} [Ring R] (hnoeth : P_64.left R ∧ P_64.right R)
    (hess : P_101.right R) : P_63.left R ∧ P_63.right R := by
  obtain ⟨hl, hr⟩ := hnoeth
  have : IsNoetherianRing Rᵐᵒᵖ := hr
  have : IsNoetherianRing R := hl
  have : IsNoetherianRing Rᵐᵒᵖᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R)
  obtain ⟨h1, h2⟩ := isArtinianRing_of_isEssential_socle (B := Rᵐᵒᵖ) hess
  exact ⟨@RingEquiv.isArtinianRing _ _ _ _ (RingEquiv.opOp R).symm h2, h1⟩

/-- **T_100135** (Faith, *Rings and Things*, Thm 7.8; Ginn–Moss): for a left and right Noetherian
ring, Artinian (both sides) ⟺ essential right socle ∧ finitely generated right socle. -/
@[dart_ring_theorem]
theorem T_100135 {R : Type u} [Ring R] :
    P_64.left R ∧ P_64.right R ∧ (P_63.left R ∧ P_63.right R) ↔ P_64.left R ∧ P_64.right R ∧ (P_101.right R ∧ P_99.right R) :=
  and_congr_right_iff.mpr fun hnoeth_0 => and_congr_right_iff.mpr fun hnoeth_1 => by
  have hnoeth : P_64.left R ∧ P_64.right R := ⟨hnoeth_0, hnoeth_1⟩
  refine ⟨fun ⟨_, hr⟩ => ?_, fun h => T_100135_of_essential hnoeth h.1⟩
  have : IsArtinianRing Rᵐᵒᵖ := hr
  have : IsNoetherianRing Rᵐᵒᵖ := hnoeth.2
  exact ⟨isEssential_socle_of_isArtinianRing Rᵐᵒᵖ, IsNoetherian.noetherian _⟩

end DartLean
