module

public import DartLean.RingProperties.P_66.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.QuasiFrobenius.PIRPrimaryQF
public import DartLean.Slop.Divisibility.PIRSocleFactor

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_101200` — left principal ideal ring ∧ right Bezout ⟹ right simple-injective

**Proof.**  By Johnson's decomposition (A. V. Jategaonkar, *Left Principal Ideal Rings*, LNM 123,
Springer 1970, Ch. II Thms 4.1, 4.2) `R ≅ ∏ R ⧸ T i` with primary factors, and right
simple-injectivity is decided on the factors `B` with nonzero right socle, which are left Artinian
(`PIRSocleFactor.P_107_right_of_factors`).  Right Bezout passes to the quotient `B`.  For a local
idempotent `e` of `B` the corner radical is `eJe = (eBe) j` (`B e` is uniserial), and right
Bezout forces `eJe = j (eBe)` (`PIRPrimaryQF.exists_mul_of_isBezout_op`: otherwise an element of
`eJe` right-independent from `j`, spread along the isomorphisms `e ≅ cₗ` of a complete set of
local idempotents, makes a 2-generated right ideal whose generator gives an injective `B × B → B`).
So `e B` is uniserial, the right Dieudonné condition holds, and with `l(J) ⊆ r(J)` (corner socles)
the left one too: `B` is quasi-Frobenius (`PIRPrimaryQF.P_19_of_isBezout_op`), hence right
simple-injective.  In matrix language (`B ≅ M_m(C)` with `C` local and left uniserial): right
Bezout forces `C` to be right uniserial too.

Citation: none found (cf. Jategaonkar LNM 123,
Nicholson–Yousif *Quasi-Frobenius Rings*); the rule is this project's assembly.  The converse
fails: under a left PIR, right simple-injectivity says nothing about the factors with zero right
socle.
-/

variable {R : Type u} [Ring R]

/-- **T_101200** (matching `T_101200/LOG.yaml`, side codes `2:66 ∧ 3:67 ⟹ 3:107`): *a left
principal ideal ring that is right Bezout is right simple-injective.* -/
@[dart_ring_theorem]
theorem T_101200 : P_66.left R ∧ P_67.right R → P_107.right R := by
  rintro ⟨h66, h67⟩
  change IsPrincipalIdealRing R at h66
  change IsBezout Rᵐᵒᵖ at h67
  refine PIRSocleFactor.P_107_right_of_factors fun ι _ T _ φ i W _ s hs hWp hart h100 => ?_
  have : IsPrincipalIdealRing (R ⧸ T i) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
  have : Nontrivial (R ⧸ T i) := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton (R ⧸ T i)ᵐᵒᵖ := MulOpposite.unop_injective.subsingleton
    exact h100 (Subsingleton.elim _ _)
  have hbez : IsBezout (R ⧸ T i)ᵐᵒᵖ :=
    IsBezout.of_surjective (RingHom.op (Ideal.Quotient.mk (T i))) fun y => by
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.unop
      exact ⟨op x, by simp [hx]⟩
  exact PIRPrimaryQF.P_107_right_of_P_19
    (PIRPrimaryQF.P_19_of_isBezout_op (PIRPrimaryQF.setup_of_primary W hs hWp) hbez)

/-- **T_101200, mirror** (side codes `3:66 ∧ 2:67 ⟹ 2:107`): `T_101200` at `Rᵐᵒᵖ`. -/
theorem T_101200_right : P_66.right R ∧ P_67.left R → P_107.left R := fun ⟨h66, h67⟩ ↦
  P_107.well_defined (RingEquiv.opOp R).symm
    (T_101200 (R := Rᵐᵒᵖ) ⟨h66, P_67.well_defined (RingEquiv.opOp R) h67⟩)

end DartLean
