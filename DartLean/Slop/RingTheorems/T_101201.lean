module

public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.QuasiFrobenius.PIRPrimaryQF
public import DartLean.Slop.Divisibility.PIRSocleFactor
public import DartLean.Slop.Divisibility.LeftPIRCS

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_101201` — left principal ideal ring ∧ right CS ⟹ simple-injective on both sides

"ring is principal ideal ring on the left AND ring is CS on the right ===> ring is
simple-injective on the left and right"

Both halves start from Johnson's decomposition (A. V. Jategaonkar, *Left Principal Ideal Rings*,
LNM 123, Springer 1970, Ch. II Thms 4.1, 4.2): `R ≅ ∏ R ⧸ T i` with primary factors `B` (a
nilpotent two-sided `W` with `B ⧸ W` prime), and right CS passes to each factor
(`PIRPrimaryQF.isCSRing_of_pi`).

**Right simple-injective.**  Right simple-injectivity is decided on the factors `B` with nonzero
right socle, which are left Artinian (`PIRSocleFactor.P_107_right_of_factors`).  In `B`: local
columns `B e` are uniserial and `l(J) ⊆ r(J)` (`PIRPrimaryQF.jacobson_mul_eq_zero`, from the
corner `eBe` with `eJe = (eBe) j`), `r(J) ⊆ l(J)`, and right CS makes each `e B` uniform
(`NY422.exists_mul_eq_right`).  So both Dieudonné conditions hold and `B` is quasi-Frobenius
(`PIRPrimaryQF.P_19_of_isCSRing_op`), hence right simple-injective.

**Left simple-injective** (engine: `DartLean/Slop/Divisibility/LeftPIRCS.lean`,
`LeftPIRCS.concl`; `PIRSocleFactor.exists_primary_decomposition`; the conclusion passes back to
the product by `MP_5`).
* `W = 0`: `B` is a prime left Goldie ring.
* `W ≠ 0`: `B` is left Artinian (`LeftPIRCS.isArtinianRing_of_primary_of_cs`).  Right CS and left
  Noetherian give finite right uniform dimension; for `W² ≠ 0` this is the `T_101137` engine
  (`PIRPrimaryOre.isArtinianRing_of_sq_ne_bot`).  For `W² = 0`: an element `c` regular modulo `W`
  with `c W = 0` is impossible (the CS closure `f B` of `W` and `g = 1 - f` make left
  multiplication by `g c` injective on `B ⧸ W`, so `g` generates an essential right ideal of
  `B ⧸ W` and `f ∈ W`); hence `ℓ(W) ⊆ W`, left multiplication by such `c` is injective on `W`, the
  rank trick gives `ℓ(w) ⊆ W` for `W = B w`, and every regular element of `B ⧸ W` is a unit.  So
  `B` is left Artinian and, being right CS, quasi-Frobenius (`PIRPrimaryQF.P_19_of_isCSRing_op`).

  Prime factors are semiprime with finitely generated left socle
  (`SimpleInjectiveRules.P_107_left_and_right_of_semiprime`); the quasi-Frobenius factors are left
  self-injective.  The classical route goes through Goldie's structure theorem, Morita theory and
  matrix units; the formalization replaces those by uniform dimension and the rank trick.

No published source is known; Jategaonkar's LNM 123 contains the structure theory used but not
this statement.
-/

variable {R : Type u} [Ring R]

/-- Right half of **T_101201**: a left principal ideal ring that is right CS is right
simple-injective. -/
theorem T_101201_right_half : P_66.left R ∧ P_110.right R → P_107.right R := by
  rintro ⟨h66, h110⟩
  change IsPrincipalIdealRing R at h66
  have hcs : IsCSRing Rᵐᵒᵖ := isCSRing_of_P_110 (R := Rᵐᵒᵖ) h110
  refine PIRSocleFactor.P_107_right_of_factors fun ι _ T _ φ i W _ s hs hWp hart h100 => ?_
  have : IsPrincipalIdealRing (R ⧸ T i) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
  let ψ : Rᵐᵒᵖ ≃+* ∀ i, (R ⧸ T i)ᵐᵒᵖ :=
    (RingEquiv.op φ).trans (RingEquiv.piMulOpposite fun i => R ⧸ T i)
  have hcs' : IsCSRing (R ⧸ T i)ᵐᵒᵖ :=
    PIRPrimaryQF.isCSRing_of_pi (DartLean.isCSRing_of_ringEquiv' ψ hcs) i
  exact PIRPrimaryQF.P_107_right_of_P_19
    (PIRPrimaryQF.P_19_of_isCSRing_op (PIRPrimaryQF.setup_of_primary W hs hWp) hcs')

/-- **T_101201** (matching `T_101201/LOG.yaml`, side codes `2:66 ∧ 3:110 ⟹ 1:107`): *a left
principal ideal ring that is right CS is simple-injective on both sides.* -/
@[dart_ring_theorem]
theorem T_101201 : P_66.left R ∧ P_110.right R → P_107.left R ∧ P_107.right R := by
  rintro ⟨h66, h110⟩
  refine ⟨?_, T_101201_right_half ⟨h66, h110⟩⟩
  have : IsPrincipalIdealRing R := h66
  exact (LeftPIRCS.concl (isCSRing_of_P_110 (R := Rᵐᵒᵖ) h110)).2.2.2

/-- **T_101201, mirror** (side codes `3:66 ∧ 2:110 ⟹ 1:107`): `T_101201` at `Rᵐᵒᵖ`. -/
theorem T_101201_mirror : P_66.right R ∧ P_110.left R → P_107.left R ∧ P_107.right R :=
  fun ⟨h66, h110⟩ ↦
    have h := T_101201 (R := Rᵐᵒᵖ) ⟨h66, (RingProperty.left_iff_right_op R).mp h110⟩
    ⟨(RingProperty.left_iff_right_op R).mpr h.2, (RingProperty.right_iff_left_op R).mpr h.1⟩

end DartLean
