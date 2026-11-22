module

public import DartLean.Slop.RingProperties.P_165.Def
public import DartLean.Slop.RingProperties.P_173.Meta
public import DartLean.Slop.RingTheorems.T_507
public import DartLean.Slop.RingProperties.P_168.Def
public import DartLean.Slop.Rings.R_10.Properties

@[expose] public section

universe u

namespace DartLean

/-! # An Artinian chain ring is a maximal valuation ring — `R_10 = ℤ/(pᵏ)` and the witness `ℤ/4`

`MP_14` infrastructure.  The DVR witness
`PSDvrWitness = (ULift ℚ)⟦t⟧` is the natural non-field witness for the
*ideal-lattice* half of the valuation-ring family, but it is useless for the *maximality*
(congruence-solvability) half: a discrete valuation ring is a maximal valuation ring only through
its completeness, whose Lean cost is the `IsAdicComplete` machinery.

An **Artinian** chain ring has no such cost.  `congruenceSolvable_of_isArtinianRing_of_total`
(`T_507`) already says: over a ring whose ideal lattice is a chain *and* Artinian, the family
`b : ι → Ideal A` of a pairwise-solvable system has a least member, and its centre solves the
whole system.  Since both hypotheses are inherited by every quotient, such a ring is not only a
maximal valuation ring (`P_164`) but an **almost** maximal one (`P_165`), and hence — by
Kaplansky's Theorem 12 (`Kaplansky.isFGCRing_of_isAlmostMaximalValuation`, `T_505`) — an **FGC**
ring (`P_168`).

Every `R_10 = ℤ/(pᵏ)` is finite (hence Artinian), local, and a `PreValuationRing`
(`preValuationRing_zmod_pow`), so it is maximal, almost maximal and FGC (`P_164_R_10`,
`P_165_R_10`, `P_168_R_10`).  `R_10U prm` is the same ring in `Type u`; it is *not* a domain,
which is exactly why it complements `PSDvrWitness`.  The `MP_14` witness `Z4Witness = ULift (ℤ/4)`
is its member `p = k = 2`.
-/

section General

variable (A : Type u) [CommRing A]

/-- **An Artinian chain ring is congruence-solvable** (the "maximal" half of `P_164`).  Restates
`congruenceSolvable_of_isArtinianRing_of_total` (`T_507`) with the chain hypothesis in its
`PreValuationRing` form. -/
theorem congruenceSolvable_of_isArtinianRing_of_preValuationRing [IsArtinianRing A]
    [PreValuationRing A] : CongruenceSolvable A :=
  congruenceSolvable_of_isArtinianRing_of_total (Kaplansky.ideal_le_total A)

/-- **An Artinian chain ring is an almost maximal valuation ring.**  Both hypotheses pass to every
quotient (`PreValuationRing` existentially, by `preValuationRing_of_surjective`; Artinian-ness by
Mathlib's instance), so *every* quotient is congruence-solvable — the hypothesis `I ≠ ⊥` of
`IsAlmostMaximalValuation` is not even used. -/
theorem isAlmostMaximalValuation_of_isArtinianRing_of_preValuationRing [IsArtinianRing A]
    [PreValuationRing A] : IsAlmostMaximalValuation A := by
  refine ⟨Kaplansky.ideal_le_total A, fun I _ => ?_⟩
  have : PreValuationRing (A ⧸ I) :=
    preValuationRing_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective inferInstance
  exact congruenceSolvable_of_isArtinianRing_of_preValuationRing (A ⧸ I)

end General

/-! ## Every `R_10 = ℤ/(pᵏ)` is an Artinian chain ring -/

/-- `R_10 = ℤ/(pᵏ)` is a chain ring (`preValuationRing_zmod_pow`). -/
instance R_10.instPreValuationRing (prm : R_10.Param) : PreValuationRing (R_10 prm) :=
  preValuationRing_zmod_pow prm.prime prm.k

instance R_10.instFinite (prm : R_10.Param) : Finite (R_10 prm) :=
  have : NeZero (prm.p ^ prm.k) := ⟨pow_ne_zero _ prm.prime.ne_zero⟩
  inferInstanceAs (Finite (ZMod (prm.p ^ prm.k)))

/-- `p` is a nonzero element of `ℤ/(pᵏ)`, since `k > 1`. -/
theorem R_10.p_ne_zero (prm : R_10.Param) : (prm.p : R_10 prm) ≠ 0 := by
  intro hz
  change (prm.p : ZMod (prm.p ^ prm.k)) = 0 at hz
  have hdvd := (ZMod.natCast_eq_zero_iff prm.p (prm.p ^ prm.k)).mp hz
  have hlt : prm.p < prm.p ^ prm.k := by
    calc prm.p = prm.p ^ 1 := (pow_one _).symm
    _ < prm.p ^ prm.k := Nat.pow_lt_pow_right prm.prime.one_lt prm.one_lt_k
  exact absurd (Nat.le_of_dvd prm.prime.pos hdvd) (not_le.mpr hlt)

/-- `p` is not a unit of `ℤ/(pᵏ)`. -/
theorem R_10.p_not_isUnit (prm : R_10.Param) : ¬ IsUnit (prm.p : R_10 prm) := by
  intro h
  change IsUnit (prm.p : ZMod (prm.p ^ prm.k)) at h
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by have := prm.one_lt_k; omega)] at h
  exact (Nat.Prime.coprime_iff_not_dvd prm.prime).mp h dvd_rfl

/-- **`RING_000010` is a maximal valuation ring** (`PROP_000164`). -/
@[dart_ring_property]
theorem P_164_R_10 (prm : R_10.Param) : P_164 (R_10 prm) :=
  ⟨inferInstance, P_76_left_R_10 prm, congruenceSolvable_of_isArtinianRing_of_preValuationRing _⟩

/-- **`RING_000010` is an almost maximal valuation ring** (`PROP_000165`). -/
@[dart_ring_property]
theorem P_165_R_10 (prm : R_10.Param) : P_165 (R_10 prm) :=
  ⟨inferInstance, isAlmostMaximalValuation_of_isArtinianRing_of_preValuationRing _⟩

/-- **`RING_000010` is an FGC ring** (`PROP_000168`), by Kaplansky's Theorem 12 (`T_505`). -/
@[dart_ring_property]
theorem P_168_R_10 (prm : R_10.Param) : P_168 (R_10 prm) :=
  ⟨inferInstance, Kaplansky.isFGCRing_of_isAlmostMaximalValuation
    (isAlmostMaximalValuation_of_isArtinianRing_of_preValuationRing _)⟩

/-! ## `R_10` in `Type u` -/

/-- `R_10 = ℤ/(pᵏ)`, universe-lifted: a finite local chain ring which is **not** a domain.
Complements `PSDvrWitness` (a DVR, i.e. a chain *domain* which is not Artinian). -/
abbrev R_10U (prm : R_10.Param) : Type u := ULift.{u} (R_10 prm)

namespace R_10U

variable (prm : R_10.Param)

/-- The universe-lifting isomorphism `R_10U prm ≃+* R_10 prm`. -/
def equiv : R_10U.{u} prm ≃+* R_10 prm := ULift.ringEquiv

instance : PreValuationRing (R_10U.{u} prm) where
  cond' a b := by
    obtain ⟨c, hc | hc⟩ := PreValuationRing.cond (equiv.{u} prm a) (equiv.{u} prm b)
    · exact ⟨(equiv prm).symm c, .inl ((equiv prm).injective (by simpa using hc))⟩
    · exact ⟨(equiv prm).symm c, .inr ((equiv prm).injective (by simpa using hc))⟩

instance : IsLocalRing (R_10U.{u} prm) :=
  IsLocalRing.of_surjective' ((equiv.{u} prm).symm : R_10 prm →+* R_10U.{u} prm)
    (equiv.{u} prm).symm.surjective

/-- `p ≠ 0` in `R_10U prm`. -/
theorem p_ne_zero : (ULift.up (prm.p : R_10 prm) : R_10U.{u} prm) ≠ 0 :=
  fun h => R_10.p_ne_zero prm (congrArg ULift.down h)

/-- `p` is not a unit of `R_10U prm`. -/
theorem p_not_isUnit : ¬ IsUnit (ULift.up (prm.p : R_10 prm) : R_10U.{u} prm) :=
  fun h => R_10.p_not_isUnit prm (RingHom.isUnit_map (equiv.{u} prm : R_10U.{u} prm →+* R_10 prm) h)

theorem congruenceSolvable : CongruenceSolvable (R_10U.{u} prm) :=
  congruenceSolvable_of_isArtinianRing_of_preValuationRing _

theorem isAlmostMaximalValuation : IsAlmostMaximalValuation (R_10U.{u} prm) :=
  isAlmostMaximalValuation_of_isArtinianRing_of_preValuationRing _

theorem isFGCRing : IsFGCRing (R_10U.{u} prm) :=
  Kaplansky.isFGCRing_of_isAlmostMaximalValuation (isAlmostMaximalValuation prm)

end R_10U

/-! ## The member `ℤ/4` (`p = k = 2`) -/

/-- `ℤ/4`, universe-lifted: `R_10U` at `R_10.Param.two_two`, spelled `ULift (ZMod 4)`. -/
abbrev Z4Witness : Type u := ULift.{u} (ZMod 4)

/-- The universe-lifting isomorphism `ULift (ℤ/4) ≃+* ℤ/4`. -/
def z4Equiv : Z4Witness.{u} ≃+* ZMod 4 := ULift.ringEquiv

instance : PreValuationRing (ZMod 4) := R_10.instPreValuationRing R_10.Param.two_two

instance : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (R_10 R_10.Param.two_two))

instance : PreValuationRing Z4Witness.{u} :=
  inferInstanceAs (PreValuationRing (R_10U.{u} R_10.Param.two_two))

instance : IsLocalRing Z4Witness.{u} := inferInstanceAs (IsLocalRing (R_10U.{u} R_10.Param.two_two))

/-- `2 : ℤ/4` is nonzero. -/
theorem z4_two_ne_zero : (ULift.up (2 : ZMod 4) : Z4Witness.{u}) ≠ 0 :=
  R_10U.p_ne_zero R_10.Param.two_two

/-- `2 : ℤ/4` is not a unit. -/
theorem z4_two_not_isUnit : ¬ IsUnit (ULift.up (2 : ZMod 4) : Z4Witness.{u}) :=
  R_10U.p_not_isUnit R_10.Param.two_two

theorem congruenceSolvable_z4Witness : CongruenceSolvable Z4Witness.{u} :=
  R_10U.congruenceSolvable R_10.Param.two_two

theorem isAlmostMaximalValuation_z4Witness : IsAlmostMaximalValuation Z4Witness.{u} :=
  R_10U.isAlmostMaximalValuation R_10.Param.two_two

theorem isFGCRing_z4Witness : IsFGCRing Z4Witness.{u} :=
  R_10U.isFGCRing R_10.Param.two_two

end DartLean
