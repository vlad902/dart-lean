module

public import DartLean.Slop.Rings.R_73.CoeffRing
public import DartLean.Slop.Socle.MaxRingCentralRegular
public import DartLean.Slop.OreExtension.SkewPolynomialConstantCoeff
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingTheorems.T_420
public import DartLean.Slop.Rings.R_21.Properties
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.OreExtension.SkewPolynomialLeftNoetherian
public import DartLean.Slop.Rings.R_73.SkewPolynomialNotSemihereditary
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.OreExtension.SkewPolynomialRightACCP

@[expose] public section

/-! # `R_73`: ring-property facts

Proofs of `P_m` facts about `R_73` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`RING_000073` does not have stable range 1 (`PROP_000027`).**  In `B = 𝒪[Y; α]`
(`bergIso`, `α` injective, `𝒪` a domain) take `a = Y`, `b = 1 + Y²`, `x = -Y`: then
`xa + b = 1`, but `Y + y(1 + Y²)` has positive degree for every `y`, while units have degree `0`
(`R_21.not_isUnit_X_add`). -/
@[dart_ring_property]
theorem not_P_27_R_73 (prm : R_73.Param) : ¬ P_27 (R_73 prm) := fun h => by
  have h' : P_27 (SkewPolynomial (BergO prm)) := P_27.well_defined bergIso.symm h
  exact StableRangeRefute.not_isStableRange1_of_witness (R := SkewPolynomial (BergO prm))
    (SkewPolynomial.X : SkewPolynomial (BergO prm)) (1 + SkewPolynomial.X * SkewPolynomial.X)
    (-SkewPolynomial.X) (by noncomm_ring)
    (fun y => R_21.not_isUnit_X_add phi_bergO_injective y) h'

end

section

/-- **`RING_000073` is left Noetherian (`PROP_000064`, left).**  `B = 𝒪[Y; α]` (`bergIso`) with
`𝒪` Noetherian and `c ∈ 𝒪 α(c)` for every `c` (every `Φ_n`, `n ∈ S`, divides `c` and `α(c)` to the same
order), so the leading-coefficient Hilbert basis argument applies
(`SkewLeftNoetherian.isNoetherianRing_of_mem_span_phi`). -/
@[dart_ring_property]
theorem P_64_left_R_73 (prm : R_73.Param) : P_64.left (R_73 prm) :=
  P_64.well_defined bergIso
    (SkewLeftNoetherian.isNoetherianRing_of_mem_span_phi (by rw [phi_bergO]; exact exists_eq_mul_alphaO))

end

section

/-- **`RING_000073` is not left semihereditary (`PROP_000071`, left).**  In `B = 𝒪[Y; α]`
(`bergIso`) the finitely generated left ideal `BY + BΦ` (`Φ = Φ_{n₀}`, `n₀ ∈ S`) is not projective: its
presentation `B² → I`, `(f, h) ↦ fY + hΦ`, has kernel `B·(α(Φ), -Y)`, and a splitting would force
`α(Φ)` to be a unit of `𝒪` (`R_73.not_P_71_left_of_not_isUnit_phi`). -/
@[dart_ring_property]
theorem not_P_71_left_R_73 (prm : R_73.Param) : ¬ P_71.left (R_73 prm) := fun h =>
  R_73.not_P_71_left_of_not_isUnit_phi (R := BergO prm) phiO_ne_zero
    (by rw [phi_bergO]; exact not_isUnit_alphaO_phiO) (P_71.well_defined bergIso.symm h)

end

section

/-- **`RING_000073` is right coherent (`PROP_000087`, right).**  `B = 𝒪[Y; α]` (`bergIso`) with
`𝒪` (right) Noetherian, and a skew polynomial ring over a right Noetherian ring is right coherent
for any endomorphism (`SkewRightCoherent.P_87_right_of_isNoetherianRing_op`). -/
@[dart_ring_property]
theorem P_87_right_R_73 (prm : R_73.Param) : P_87.right (R_73 prm) := by
  have : IsNoetherianRing (BergO prm)ᵐᵒᵖ :=
    isNoetherianRing_of_ringEquiv (BergO prm) (RingEquiv.toOpposite (BergO prm))
  exact P_87.well_defined (RingEquiv.op bergIso)
    SkewRightCoherent.P_87_right_of_isNoetherianRing_op

end

section

/-- **`RING_000073` has ACC on principal right ideals (`PROP_000088`, right).**  `B = 𝒪[Y; α]`
(`bergIso`) with `𝒪` a Noetherian domain and `α(c) ∈ 𝒪 c`: in a strictly ascending chain
`aB ⊊ a'B`, either the degree drops or the leading coefficient strictly divides
(`SkewRightACCP.P_88_right_of_dvd_phi`). -/
@[dart_ring_property]
theorem P_88_right_R_73 (prm : R_73.Param) : P_88.right (R_73 prm) :=
  P_88.well_defined (RingEquiv.op bergIso)
    (SkewRightACCP.P_88_right_of_dvd_phi phi_bergO_injective
      (by rw [phi_bergO]; exact exists_alphaO_eq_mul))

end

section

/-! ### `RING_000073` is not a max ring, on either side (`PROP_000148`)

The constant-term map `B = 𝒪[Y; α] → 𝒪` is a surjective ring homomorphism
(`SkewPolynomial.constantCoeffHom`), and `𝒪` is a commutative domain in which `Φ_{n₀}` (`n₀ ∈ S`) is a
nonzero non-unit (`ν_{n₀}(Φ_{n₀}⁻¹) = -1`).  A central regular non-unit rules out the max property
(Camillo, `MaxRingCentralRegular`), and max rings pass to quotients. -/

/-- `B ↠ 𝒪`, the constant term. -/
noncomputable def R_73ToO (prm : R_73.Param) : R_73 prm →+* BergO prm :=
  SkewPolynomial.constantCoeffHom.comp bergIso.symm.toRingHom

theorem R_73ToO_surjective (prm : R_73.Param) : Function.Surjective (R_73ToO prm) := fun c =>
  ⟨bergIso (SkewPolynomial.C c), by simp [R_73ToO]⟩

/-- **`RING_000073` is not a left max ring.** -/
@[dart_ring_property]
theorem not_P_148_left_R_73 (prm : R_73.Param) : ¬ P_148.left (R_73 prm) :=
  MaxRingCentralRegular.not_P_148_left_of_surjective (R_73ToO prm) (R_73ToO_surjective prm)
    (d := phiO prm) (fun _ => mul_comm _ _)
    (fun _ hx => (mul_eq_zero.mp hx).resolve_right phiO_ne_zero) not_isUnit_phiO

/-- **`RING_000073` is not a right max ring.** -/
@[dart_ring_property]
theorem not_P_148_right_R_73 (prm : R_73.Param) : ¬ P_148.right (R_73 prm) :=
  MaxRingCentralRegular.not_P_148_right_of_surjective (R_73ToO prm) (R_73ToO_surjective prm)
    (d := phiO prm) (fun _ => mul_comm _ _)
    (fun _ hx => (mul_eq_zero.mp hx).resolve_right phiO_ne_zero) not_isUnit_phiO

end

section

/-- **`RING_000073` is countable (`PROP_000149`).**  `B` is a subring of `A = ℚ(X)[Y; α]`, whose
elements are finitely supported sequences in the countable field `ℚ(X)`. -/
@[dart_ring_property]
theorem P_149_R_73 (prm : R_73.Param) : P_149 (R_73 prm) := by
  change Countable (R_73 prm)
  have h1 : Countable (RatFunc ℚ) := countable_ratFunc_rat
  have h2 : Countable (Multiplicative ℕ) := inferInstanceAs (Countable ℕ)
  have h3 : Countable BergmanA :=
    Function.Injective.countable (f := SkewMonoidAlgebra.coeff)
      (fun a b h => by cases a; cases b; simpa using h)
  exact Function.Injective.countable (f := fun x : R_73 prm => (x : ↥(R_73Sub prm)).val) Subtype.val_injective

end

section

/-- `RING_000073` (Bergman's right-not-left primitive ring) is **Armendariz**, matching DART's `PROP_000155` row.

DART's recorded reason is `Logic (rings) 420: \( "Armendariz" \) <=== \( "reduced" \).`; that rule is `T_420` in this repo (Armendariz,
*A note on extensions of Baer and P.P.-rings*, J. Austral. Math. Soc. **18** (1974), Lemma 1),
and `IsReduced R_73` is already available by instance search. -/
@[dart_ring_property]
theorem P_155_R_73 (prm : R_73.Param) : P_155 (R_73 prm) :=
  T_420 (by dsimp [P_10]; infer_instance)

end

end DartLean
