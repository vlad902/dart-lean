module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.ChainConditions.GinnMoss

@[expose] public section

universe u

namespace DartLean

/-! # `T_100135` — a ring is Artinian on both sides iff it is Noetherian on both sides with
essential right socle

`T_100135/LOG.yaml`: "ring is Artinian on the left and right <==> ring is essential socle on the
right AND ring is Noetherian on the left and right".

**Citation** (`T_100135/CITE.yaml`): C. Faith, *Rings and Things and a Fine Array of Twentieth
Century Associative Algebra*, AMS (1999), Theorem 7.8 (Ginn and Moss), p. 140; the original is
S. M. Ginn and P. B. Moss, *Finitely embedded modules over Noetherian rings*, Bull. Amer. Math.
Soc. 81 (1975), 709–710 (Theorem, case `M = R`).  The source assumes `R` Noetherian on both sides
(implied on the left of `⟺` by Artinian, Hopkins–Levitzki) and also lists "finitely generated
right socle" (implied by right Noetherian).

**Proof** (`DartLean/Slop/ChainConditions/GinnMoss.lean`).  `⟹`: an Artinian ring is Noetherian
(Hopkins–Levitzki) and has an essential socle.  `⟸` is the Ginn–Moss theorem: the annihilator of
the essential socle is nilpotent (Mewborn–Winton), the quotient by it is Artinian (Lenagan's lemma,
proved via Goldie's theorem for prime Noetherian rings), so the ring is Artinian on one side,
hence semiprimary, hence Artinian on the other side too (Hopkins–Levitzki). -/

open GinnMoss

/-- `⟸` of `T_100135`: a left and right Noetherian ring with
essential right socle is left and right Artinian (Ginn–Moss). -/
theorem T_100135_of_essential {R : Type u} [Ring R] (hnoeth : P_64.left R ∧ P_64.right R)
    (hess : P_101.right R) : P_63.left R ∧ P_63.right R := by
  obtain ⟨hl, hr⟩ := hnoeth
  have : IsNoetherianRing Rᵐᵒᵖ := hr
  have : IsNoetherianRing R := hl
  have : IsNoetherianRing Rᵐᵒᵖᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R)
  obtain ⟨h1, h2⟩ := isArtinianRing_of_isEssential_socle (B := Rᵐᵒᵖ) hess
  exact ⟨@RingEquiv.isArtinianRing _ _ _ _ (RingEquiv.opOp R).symm h2, h1⟩

/-- **T_100135** (Faith, *Rings and Things*, Thm 7.8; Ginn–Moss): Artinian (both sides) ⟺
essential right socle ∧ Noetherian (both sides). -/
@[dart_ring_theorem]
theorem T_100135 {R : Type u} [Ring R] :
    P_63.left R ∧ P_63.right R ↔ P_101.right R ∧ (P_64.left R ∧ P_64.right R) := by
  refine ⟨fun ⟨hl, hr⟩ => ?_, fun ⟨hess, hnoeth⟩ => T_100135_of_essential hnoeth hess⟩
  have : IsArtinianRing R := hl
  have : IsArtinianRing Rᵐᵒᵖ := hr
  exact ⟨isEssential_socle_of_isArtinianRing Rᵐᵒᵖ, (inferInstance : IsNoetherianRing R),
    (inferInstance : IsNoetherianRing Rᵐᵒᵖ)⟩

end DartLean
