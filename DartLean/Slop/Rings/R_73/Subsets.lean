module

public import DartLean.Slop.Radicals.PrimitiveJacobson
public import DartLean.Slop.Rings.R_73.P_74
public import DartLean.Slop.RingTheorems.T_279
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

open _root_.Polynomial T_279Aux

/-! # DART's recorded subset of `RING_000073` (Bergman's right-but-not-left primitive ring)

DART records `SUBSET_000001` (Jacobson radical) `= {0}`.

`R_73` is **right** primitive (`P_74_right_R_73`; it is *not* left primitive,
`not_P_74_left_R_73` — that is the whole point of Bergman's example).  A primitive ring on
either side is semiprimitive: a faithful simple right module is annihilated by `J(Rᵐᵒᵖ)`, so
`J(Rᵐᵒᵖ) = 0`, and the Jacobson radical is left-right symmetric.  See
`PrimitiveRing.jacobson_eq_bot_of_right`. -/

/-- **DART's `SUBSET_000001` for `RING_000073`**: `J(R_73) = 0`. -/
@[dart_ring_fact]
theorem R_73_jacobson_eq (prm : R_73.Param) : Ring.jacobson (R_73 prm) = ⊥ :=
  PrimitiveRing.jacobson_eq_bot_of_right (R_73.P_74_right_R_73 prm)

/-! # `RING_000073` has finitely generated socle (`PROP_000099`)

DART records `PROP_000099` as `has_on_left = has_on_right = true` for Bergman's ring `B`, with
the reason *"trivial socle is finitely generated"* on both sides.  So the content is that the
socle is `⊥`, and `⊥` is (freely) finitely generated.

`B` is a **domain** (`P_8_R_73`), and a domain with nonzero left socle is a division ring
(`T_279_isDivisionRing_of_socle`, DART's `LOG_000279`).  `B` is not a division ring: for
`n₀ ∈ S`, `Φ = Φ_{n₀}` is a polynomial, so the constant `Φ ∈ B`, but its inverse in
`A = ℚ(X)[Y; α]` is the constant `Φ⁻¹`, and `ν_{n₀}(Φ⁻¹) = -1 < 0` puts that outside `B`
(`inv_cyclotomic_notMem_bergmanO`, the same non-degeneracy witness `Def.lean` uses for
`R_73Sub ≠ ⊤`).  Hence `soc(B) = ⊥`.

The same argument applies verbatim to `Bᵐᵒᵖ`, which is again a domain and again not a division
ring (division rings are self-opposite, `P_2.symmetric_iff`), so DART's right-hand cell is
covered too.  `P_99` is a plain `RingProperty`, so both sides are stated separately
(`P_99.left`, `P_99.right`). -/

variable (prm : R_73.Param)

/-- Constants coming from **polynomials** lie in `B`: `ν_n(p) ≥ 0` for every `n`. -/
theorem C_polynomial_mem_R_73Sub (p : ℚ[X]) :
    (SkewPolynomial.C (algebraMap ℚ[X] (RatFunc ℚ) p) : BergmanA) ∈ R_73Sub prm := by
  intro i
  rw [SkewPolynomial.coeff_C]
  split_ifs
  · exact polynomial_mem_bergmanO _
  · exact (bergmanO prm).zero_mem

/-- `Φ_{n₀}`, as a constant of `B`. -/
noncomputable def R_73Phi : R_73 prm :=
  ⟨SkewPolynomial.C (algebraMap ℚ[X] (RatFunc ℚ) (cyclotomic prm.n₀ ℚ)),
    C_polynomial_mem_R_73Sub prm _⟩

theorem algebraMap_cyclotomic_ne_zero (n : ℕ) :
    algebraMap ℚ[X] (RatFunc ℚ) (cyclotomic n ℚ) ≠ 0 := fun hz =>
  (cyclotomic.monic n ℚ).ne_zero
    ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (by rw [hz, map_zero]))

theorem R_73Phi_ne_zero : R_73Phi prm ≠ 0 := by
  intro h
  have hval : (SkewPolynomial.C (algebraMap ℚ[X] (RatFunc ℚ) (cyclotomic prm.n₀ ℚ)) :
      BergmanA) = 0 := congrArg Subtype.val h
  exact algebraMap_cyclotomic_ne_zero _ (SkewPolynomial.C_eq_zero.mp hval)

/-- **`B` is not a division ring.**  `Φ_{n₀}` is a nonzero element of `B` whose only inverse in
the ambient `A = ℚ(X)[Y; α]` is the constant `Φ_{n₀}⁻¹`, which is not in `B`. -/
theorem R_73_not_isDivisionRing : ¬ IsDivisionRing (R_73 prm) := by
  intro hdiv
  obtain ⟨u, hu⟩ := hdiv.forall_isUnit (R_73Phi prm) (R_73Phi_ne_zero prm)
  -- `v` is a two-sided inverse of `Φ` in `B`, hence in `A`.
  set c : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) (cyclotomic prm.n₀ ℚ) with hc
  have hc0 : c ≠ 0 := algebraMap_cyclotomic_ne_zero _
  set v : BergmanA := ((u⁻¹ : (R_73 prm)ˣ) : R_73 prm).val with hv
  have hmul : (SkewPolynomial.C c : BergmanA) * v = 1 := by
    have h1 : (u : R_73 prm) * ((u⁻¹ : (R_73 prm)ˣ) : R_73 prm) = 1 := u.mul_inv
    rw [hu] at h1
    exact congrArg Subtype.val h1
  -- In `A`, `C c⁻¹` is also an inverse, so `v = C c⁻¹` by uniqueness of inverses in a monoid.
  have hCinv : (SkewPolynomial.C (c⁻¹) : BergmanA) * SkewPolynomial.C c = 1 := by
    rw [← SkewPolynomial.C_mul, inv_mul_cancel₀ hc0, SkewPolynomial.C_1]
  have hveq : v = SkewPolynomial.C (c⁻¹) := by
    calc v = 1 * v := (one_mul v).symm
      _ = (SkewPolynomial.C (c⁻¹) * SkewPolynomial.C c) * v := by rw [hCinv]
      _ = SkewPolynomial.C (c⁻¹) * (SkewPolynomial.C c * v) := mul_assoc _ _ _
      _ = SkewPolynomial.C (c⁻¹) := by rw [hmul, mul_one]
  -- But `v ∈ B` forces `c⁻¹` to be `ν_{n₀}`-nonnegative, which it is not.
  have hmem : v ∈ R_73Sub prm := ((u⁻¹ : (R_73 prm)ˣ) : R_73 prm).property
  have h0 := hmem 0
  rw [hveq, SkewPolynomial.coeff_C_zero] at h0
  exact inv_cyclotomic_notMem_bergmanO prm.n₀_mem h0

/-- **`B` has zero left socle**: a domain with nonzero socle would be a division ring. -/
@[dart_ring_fact]
theorem R_73_socle_eq : Ring.socle (R_73 prm) = ⊥ := by
  by_contra h
  exact R_73_not_isDivisionRing prm (T_279_isDivisionRing_of_socle (R := R_73 prm) h)

/-- `Bᵐᵒᵖ` is not a division ring either: `P_2` is a `SymmetricRingProperty`. -/
theorem R_73_op_not_isDivisionRing : ¬ IsDivisionRing (R_73 prm)ᵐᵒᵖ := fun h =>
  R_73_not_isDivisionRing prm ((P_2.symmetric_iff (R_73 prm)).mpr h)

/-- **`B` has zero right socle**, by the same argument applied to `Bᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_73_socle_op_eq : Ring.socle (R_73 prm)ᵐᵒᵖ = ⊥ := by
  by_contra h
  exact R_73_op_not_isDivisionRing prm (T_279_isDivisionRing_of_socle (R := (R_73 prm)ᵐᵒᵖ) h)

omit prm in
/-- A unit of a subring `S` of `A = ℚ(X)[Y; α]` is a constant `C r` with `C r⁻¹ ∈ S`. -/
theorem bergmanA_subring_isUnit_iff (S : Subring BergmanA) (x : S) :
    IsUnit x ↔ ∃ r : RatFunc ℚ, r ≠ 0 ∧ SkewPolynomial.C r⁻¹ ∈ S ∧
      (x : BergmanA) = SkewPolynomial.C r := by
  constructor
  · rintro ⟨⟨u, v, huv, hvu⟩, rfl⟩
    have hU : IsUnit (u : BergmanA) :=
      ⟨⟨_, _, congrArg Subtype.val huv, congrArg Subtype.val hvu⟩, rfl⟩
    have hV : IsUnit (v : BergmanA) :=
      ⟨⟨_, _, congrArg Subtype.val hvu, congrArg Subtype.val huv⟩, rfl⟩
    obtain ⟨c, hc, hcu⟩ := SkewPolynomial.isUnit_iff_eq_C_of_divisionRing.mp hU
    obtain ⟨d, -, hdv⟩ := SkewPolynomial.isUnit_iff_eq_C_of_divisionRing.mp hV
    have hcd : c * d = 1 := by
      have h : (u : BergmanA) * (v : BergmanA) = 1 := congrArg Subtype.val huv
      rw [hcu, hdv, ← SkewPolynomial.C_mul, ← SkewPolynomial.C_1] at h
      simpa using congrArg (fun f : BergmanA => f.coeff 0) h
    refine ⟨c, hc, ?_, hcu⟩
    rw [← eq_inv_of_mul_eq_one_right hcd, ← hdv]
    exact v.property
  · rintro ⟨r, hr0, hri, hx⟩
    refine ⟨⟨x, ⟨_, hri⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · change (x : BergmanA) * SkewPolynomial.C r⁻¹ = 1
      rw [hx, ← SkewPolynomial.C_mul, mul_inv_cancel₀ hr0, SkewPolynomial.C_1]
    · change SkewPolynomial.C r⁻¹ * (x : BergmanA) = 1
      rw [hx, ← SkewPolynomial.C_mul, inv_mul_cancel₀ hr0, SkewPolynomial.C_1]

omit prm in
/-- **`SUB_2` for `RING_000073`**: the units of Bergman's ring `B ⊆ A = ℚ(X)[Y; α]` are the
constants `r ∈ ℚ(X)` with `r` and `r⁻¹` both `V`-integral, i.e. `ν(r) = 0` for every `ν ∈ V`.
A unit of `B` is a unit of `A`, hence a nonzero constant (`α` is injective, so degrees add); its
inverse is the constant `r⁻¹`, which must lie in `B`. -/
theorem R_73_mem_units_iff (prm : R_73.Param) (x : R_73 prm) :
    x ∈ units (R_73 prm) ↔ ∃ r ∈ bergmanO prm, r ≠ 0 ∧ r⁻¹ ∈ bergmanO prm ∧
      (R_73Sub prm).subtype x = SkewPolynomial.C r := by
  have hC : ∀ s, SkewPolynomial.C s ∈ R_73Sub prm ↔ s ∈ bergmanO prm := fun s => by
    rw [mem_R_73Sub]
    refine ⟨fun h => by simpa using h 0, fun hs i => ?_⟩
    rw [SkewPolynomial.coeff_C]
    split_ifs
    · exact hs
    · exact (bergmanO prm).zero_mem
  change IsUnit (show ↥(R_73Sub prm) from x) ↔ _
  rw [bergmanA_subring_isUnit_iff]
  constructor
  · rintro ⟨r, hr0, hri, hx⟩
    refine ⟨r, ?_, hr0, (hC _).mp hri, hx⟩
    rw [← hC, ← hx]
    exact (show ↥(R_73Sub prm) from x).property
  · rintro ⟨r, -, hr0, hri, hx⟩
    exact ⟨r, hr0, (hC _).mpr hri, hx⟩

/-- `units (R_73 prm)` as a set (`R_73_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_73_units_eq (prm : R_73.Param) :
    (units (R_73 prm) : Set (R_73 prm)) =
      {x : R_73 prm | ∃ r ∈ bergmanO prm, r ≠ 0 ∧ r⁻¹ ∈ bergmanO prm ∧ (R_73Sub prm).subtype x =
        SkewPolynomial.C r} :=
  Set.ext fun y => R_73_mem_units_iff (x := y)

end DartLean
