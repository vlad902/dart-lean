module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.ChainConditions.GinnMossNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # `T_100266` — a Noetherian, right nonsingular, subdirectly irreducible ring with nonzero
right socle is Artinian

**Citation** (`T_100266/CITE.yaml`): A. W. Chatters and C. R. Hajarnavis, *Rings with Chain
Conditions*, Pitman Research Notes in Mathematics 44 (1980), Theorem 4.17 (Ginn–Moss): a left and
right Noetherian, right nonsingular ring whose right socle meets every nonzero ideal is Artinian.
In a subdirectly irreducible ring with nonzero right socle, the monolith lies in the right socle
(a nonzero ideal) and in every nonzero ideal, so this is a special case.

**Proof** (`DartLean/Slop/ChainConditions/GinnMossNonsingular.lean`, run on `Rᵐᵒᵖ`), not Chatters–Hajarnavis's
Artinian-radical argument: let `A` be the largest finite-length right ideal (a two-sided ideal
containing the right socle).  Since `A` is finitely generated as a left ideal, a complement `C` of
the right annihilator `r(A)` embeds in a finite power of `A`, so `C ≤ A`; an element of the right
socle lying in `l(A)` is then killed on the right by the essential right ideal `r(A) ⊕ C`, hence
is `0` by right nonsingularity, so `l(A) = 0` because the socle meets every nonzero ideal.
Lenagan's lemma (`GinnMoss.isArtinian_quotient_colon`) makes `R ⧸ l(A) = R` left Artinian, hence
semiprimary, hence right Artinian too (Hopkins–Levitzki).

**Strengthening.**  `T_100266_of_socle_meets` proves C-H 4.17 in full (right socle meets every
nonzero two-sided ideal, no subdirect irreducibility); "socle meets every nonzero ideal" is not a
DaRT property, so the `LOG.yaml` row keeps the subdirectly irreducible encoding. -/

/-- **C-H 4.17 (Ginn–Moss)** in full: a left and right Noetherian, right nonsingular ring whose
right socle meets every nonzero two-sided ideal is left and right Artinian. -/
theorem T_100266_of_socle_meets {R : Type u} [Ring R] (hnoeth : P_64.left R ∧ P_64.right R)
    (hns : P_73.right R)
    (hmeet : ∀ J : TwoSidedIdeal Rᵐᵒᵖ, J ≠ ⊥ → ∃ x ∈ J, x ≠ 0 ∧ x ∈ Ring.socle Rᵐᵒᵖ) :
    P_63.left R ∧ P_63.right R := by
  obtain ⟨hl, hr⟩ := hnoeth
  have : IsNoetherianRing Rᵐᵒᵖ := hr
  have : IsNoetherianRing R := hl
  have : IsNoetherianRing Rᵐᵒᵖᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R)
  obtain ⟨h1, h2⟩ := GinnMossNonsingular.isArtinianRing_of_socle_meets (B := Rᵐᵒᵖ) hns hmeet
  exact ⟨@RingEquiv.isArtinianRing _ _ _ _ (RingEquiv.opOp R).symm h2, h1⟩

/-- **T_100266** (Chatters–Hajarnavis, *Rings with Chain Conditions*, Thm 4.17, Ginn–Moss): a left
and right Noetherian, right nonsingular, subdirectly irreducible ring with nonzero right socle is
left and right Artinian. -/
@[dart_ring_theorem]
theorem T_100266 {R : Type u} [Ring R] :
    P_178 R ∧ P_100.right R ∧ P_64.left R ∧ P_64.right R ∧ P_73.right R → P_63.left R ∧ P_63.right R :=
  fun ⟨hsi, hsoc, hnoeth_0, hnoeth_1, hns⟩ => by
  have hnoeth : P_64.left R ∧ P_64.right R := ⟨hnoeth_0, hnoeth_1⟩
  obtain ⟨hl, hr⟩ := hnoeth
  have : IsNoetherianRing Rᵐᵒᵖ := hr
  have : IsNoetherianRing R := hl
  have : IsNoetherianRing Rᵐᵒᵖᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R)
  obtain ⟨h1, h2⟩ := GinnMossNonsingular.isArtinianRing_of_subdirectlyIrreducible (B := Rᵐᵒᵖ)
    hns (P_178.symmetric hsi) hsoc
  exact ⟨@RingEquiv.isArtinianRing _ _ _ _ (RingEquiv.opOp R).symm h2, h1⟩

end DartLean
