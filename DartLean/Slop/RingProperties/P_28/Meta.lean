module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_28.Def
public import DartLean.Slop.RingProperties.P_20.Meta
public import DartLean.Slop.RingProperties.P_29.Meta

@[expose] public section

universe u

namespace DartLean

/-! ### The centre (`MP_10`) -/

/-- **The centre of a primary ring is primary.**  DART-unrecorded (`METAPROP_000010` has no record
for `PROP_000028`).

`P_28 R` is "`R` is semiprimary and `R ⧸ J(R)` is simple".  Simplicity of `R ⧸ J(R)` alone already
makes `Z(R)` **local** with maximal ideal `Z(R) ∩ J(R)`
(`Center.isLocalRing_center_of_isSimpleRing_quotient` and
`Center.jacobson_center_eq_jacCenter_of_isSimpleRing`, `DartLean/Slop/RingProperties/P_24/
Center.lean`), so:

* `Z(R) ⧸ J(Z(R))` is a field — simple, and semisimple;
* `J(Z(R)) = Z(R) ∩ J(R)` is nilpotent because `J(R)` is (`Center.isNilpotent_jacCenter`).

So `Z(R)` is semiprimary with simple radical quotient.  (Contrast `P_20`, plain semiprimary, where
the centre is no longer local and the nilpotency of `J(Z(R))` is a genuinely harder theorem —
U. A. First, *Semi-invariant subrings*, J. Algebra **381** (2013) 209–232, Thm. 4.6.) -/
@[dart_metaproperty]
theorem MP_10_P_28 : MP_10 P_28 := by
  dsimp [MP_10, P_28, RingProperty.left]
  intro R _ h
  obtain ⟨hsp, hsimple⟩ := h
  have hloc := Center.isLocalRing_center_of_isSimpleRing_quotient hsimple
  have hjac : Ring.jacobson (Subring.center R) = Center.jacCenter R :=
    Center.jacobson_center_eq_jacCenter_of_isSimpleRing hsimple
  have hnil : IsNilpotent (Ring.jacobson (Subring.center R)) := by
    rw [hjac]
    exact Center.isNilpotent_jacCenter hsp.isNilpotent
  have e := Center.quotJacobsonEquivResidue (Subring.center R)
  exact ⟨⟨RingEquiv.isSemisimpleRing e.symm, hnil⟩, IsSimpleRing.of_ringEquiv e.symm inferInstance⟩

/-! ### Full-idempotent corners (`MP_8`) -/

/-- **A full corner of a primary ring is primary.**  DART-unrecorded (`METAPROP_000008` has no
record for `PROP_000028`).

Entirely free: `P_28` is *definitionally* the conjunction `P_20 ∧ P_29` (semiprimary, and
`R ⧸ J(R)` simple), and both conjuncts already have `MP_8` in this repo — `MP_8_P_20`
(`DartLean/Slop/RingProperties/P_20/Meta.lean`, itself a specialization of the fullness-free
`MP_7_P_20`) and `MP_8_P_29` (`DartLean/Slop/RingProperties/P_29/Meta.lean`, where fullness is
used only to rule out `e = 0`).

Fullness cannot be dropped, for exactly the reason recorded in
`not_MP_7_P_28` (`P_28/MetaRefutations.lean`): the zero ring is not simple.

Classical: primary rings are Morita invariant, being "semiprimary with simple radical quotient"
and both halves Morita invariant (Lam, *A First Course in Noncommutative Rings*, GTM **131**,
§§4, 21). -/
@[dart_metaproperty]
theorem MP_8_P_28 : MP_8 P_28 := by
  dsimp [MP_8, P_28, RingProperty.left]
  intro R _ e he hfull h
  exact ⟨MP_8_P_20 he hfull h.1, MP_8_P_29 he hfull h.2⟩

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000028`).

The "commutative shadow" of "primary" is *local with nilpotent maximal ideal*, and such a ring has
**no localizations but itself**: every non-unit is nilpotent, so a submonoid `S` containing a
non-unit already contains `0` and `Localization S` is trivial, which `MP_9`'s standing
`Nontrivial (Localization S)` hypothesis excludes.  Hence `S` consists of units and
`IsLocalization.atUnits` identifies `Localization S` with `R`.

In detail: `R ⧸ J(R)` is simple and commutative, hence a field (`isSimpleRing_iff_isField`), so
`J(R)` is maximal and every `s ∉ J(R)` is a unit — its inverse mod `J(R)` lifts because
`s t - 1 ∈ J(R)` is nilpotent, so `s t = 1 + (s t - 1)` is a unit (`IsNilpotent.isUnit_one_add`);
and every `s ∈ J(R)` is nilpotent because `J(R)` is a nilpotent ideal.

Contrast the neighbouring properties: `MP_9` is **false** for `P_29` (top simple) and `P_20`'s
semilocal cousin `P_24`, and it is only the *nilpotence* of `J(R)` — the extra conjunct that
`P_28` has over `P_29` — that rules the bad localizations out here.  Lam, *A First Course in
Noncommutative Rings*, GTM **131**, §4; Atiyah–Macdonald, Ch. 3. -/
@[dart_metaproperty]
theorem MP_9_P_28 : MP_9 P_28 := by
  dsimp [MP_9, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hsp, hsimple⟩ := h
  have h0 : (0 : R) ∉ S := zero_notMem_of_nontrivial_localization S
  -- every element of the (nilpotent) Jacobson radical is nilpotent
  have hnilmem : ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
    obtain ⟨n, hn⟩ := hsp.isNilpotent
    intro x hx
    have hpow : Ring.jacobson R ^ (n + 1) = ⊥ := by rw [pow_succ, hn, zero_mul]; rfl
    have hmem := Ideal.pow_mem_pow hx (n + 1)
    rw [hpow] at hmem
    exact ⟨n + 1, hmem⟩
  -- `R ⧸ J(R)` is a field, so every `s ∉ J(R)` is a unit
  have hfield : IsField (R ⧸ Ring.jacobson R) := (isSimpleRing_iff_isField _).mp hsimple
  have hunits : S ≤ IsUnit.submonoid R := by
    intro s hs
    change IsUnit s
    by_cases hz : (Ideal.Quotient.mk (Ring.jacobson R) s) = 0
    · exfalso
      rw [Ideal.Quotient.eq_zero_iff_mem] at hz
      obtain ⟨n, hn⟩ := hnilmem s hz
      exact h0 (hn ▸ S.pow_mem hs n)
    · obtain ⟨t, ht⟩ := hfield.mul_inv_cancel hz
      obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
      have hj : s * t' - 1 ∈ Ring.jacobson R := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ht, sub_self]
      have hu : IsUnit (s * t') := by
        have := (hnilmem _ hj).isUnit_one_add
        simpa using this
      exact isUnit_of_mul_isUnit_left hu
  exact P_28.well_defined
    (IsLocalization.atUnits R S (S := Localization S) hunits).toRingEquiv ⟨hsp, hsimple⟩

/-! ### Matrix rings and Morita invariance (`MP_2`/`MP_1`) — both **TRUE** -/

/-- **Matrix rings** (`MP_2`).  DART-unrecorded (`METAPROP_000002` has no record for
`PROP_000028`).

`P_28` is `IsSemiprimaryRing R ∧ IsSimpleRing (R ⧸ J(R))`, i.e. three conditions, each of which
transfers separately:

* `J(Mₙ(R))` is nilpotent — `isNilpotent_ring_jacobson_matrix`, from `J(Mₙ(R)) = Mₙ(J(R))` and
  `Mₙ(I)^k ≤ Mₙ(I^k)` (`DartLean/Slop/Radicals/MatrixJacobson.lean`);
* `Mₙ(R) ⧸ J(Mₙ(R)) ≃+* Mₙ(R ⧸ J(R))` (`matrixQuotJacobsonEquiv`) is **semisimple**, because
  `Mₙ(S)` is semisimple for `S` semisimple (Mathlib's Wedderburn–Artin instance) and
  `RingEquiv.isSemisimpleRing` transports it;
* the same equivalence plus `IsSimpleRing.matrix` gives the **simple** conjunct — this is literally
  `MP_2_P_29`.

So a matrix ring over a primary ring is primary, as expected: "primary" is the Morita-invariant
"`R ⧸ J(R)` simple Artinian and `J(R)` nilpotent" of Lam, *A First Course in Noncommutative
Rings*, 2nd ed., GTM **131**, §23. -/
@[dart_metaproperty]
theorem MP_2_P_28 : MP_2 P_28 := by
  dsimp [MP_2, P_28, RingProperty.left]
  intro R _ n hn h
  obtain ⟨hsp, hsimple⟩ := h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := hsp
  have := hsimple
  refine ⟨⟨?_, isNilpotent_ring_jacobson_matrix hsp.isNilpotent⟩,
    IsSimpleRing.of_ringEquiv (matrixQuotJacobsonEquiv (R := R) (n := Fin n)).symm inferInstance⟩
  exact RingEquiv.isSemisimpleRing (R := Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R))
    (matrixQuotJacobsonEquiv (R := R) (n := Fin n)).symm

/-- **Morita invariance** (`MP_1`).  DART-unrecorded (`METAPROP_000001` has no record for
`PROP_000028`).

Free from `MP_2_P_28` and `MP_8_P_28` via the generic `MP_1_of_MP_2_and_MP_8` bridge
(`DartLean/Slop/Matrix/Morita.lean`): a ring Morita equivalent to `R` is isomorphic to a *full* corner of
some `Mₙ(R)`. -/
@[dart_metaproperty]
theorem MP_1_P_28 : MP_1 P_28 := MP_1_of_MP_2_and_MP_8 MP_2_P_28 MP_8_P_28

/-- **Quotient rings** (`MP_4`).  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000028`).

**Primary passes to (proper) quotients.**  `P_28 R` is `IsSemiprimaryRing R ∧ IsSimpleRing
(R ⧸ J(R))`.  For `f : R ↠ S` with `S` nonzero:

* the semiprimary half is `MP_4_P_20`;
* since `R ⧸ J(R)` is semisimple (the semiprimary half), `J(S) = f(J(R))`, so `S ⧸ J(S)` is a
  surjective image of `R ⧸ J(R)`; it is nonzero because `J(S) ≠ ⊤` (`Ring.jacobson_lt_top`,
  using `S` nontrivial), and a nonzero surjective image of a *simple* ring is simple (its kernel is
  a proper two-sided ideal, hence `⊥`, so the map is an isomorphism).

Unlike `P_20`/`P_24`/`P_25`, here `MP_4`'s hypothesis `I ≠ ⊤` **is** used: it is what makes the
quotient nonzero, and the zero ring is not simple. -/
@[dart_metaproperty]
theorem MP_4_P_28 : MP_4 P_28 := by
  intro R _ I hI hR
  have hR' : P_28.left R := hR
  have hsp : IsSemiprimaryRing R := hR'.1
  have hsimple : IsSimpleRing (R ⧸ Ring.jacobson R) := hR'.2
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hsp.isSemisimpleRing
  have : RingHomSurjective I.ringCon.mk' := ⟨I.ringCon.mk'_surjective⟩
  have hnt : Nontrivial I.ringCon.Quotient := by
    refine ⟨I.ringCon.mk' 1, I.ringCon.mk' 0, fun h => hI ?_⟩
    have hrel : I.ringCon 1 0 := (RingCon.eq I.ringCon).mp h
    rw [TwoSidedIdeal.rel_iff, sub_zero] at hrel
    exact (TwoSidedIdeal.one_mem_iff I).mp hrel
  exact ⟨MP_4_P_20 I hI hR'.1,
    JacobsonQuotient.isSimpleRing_quotient_jacobson I.ringCon.mk'⟩

/-! ### `MP_13` (adic completion) is **TRUE** for `P_28` -/

/-- **`MP_13` is TRUE for `P_28` (primary)**, over noncommutative rings.  DART-unrecorded.
Primary rings are semiprimary, so the `I`-adic filtration stabilizes
(`DartLean.exists_pow_stable_of_isSemiprimaryRing`) and the completion is a proper quotient
`R ⧸ Iᴺ`, primary by `MP_4_P_28`. -/
@[dart_metaproperty]
theorem MP_13_P_28 : MP_13 P_28 :=
  MP_13_of_MP_4_of_isSemiprimaryRing MP_4_P_28 fun hA ↦ hA.1

end DartLean
