module

public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingTheorems.T_388
public import DartLean.Slop.RingTheorems.T_593
public import DartLean.Slop.ChainConditions.BassTheoremP

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The **left perfect ⟹ left max ring** half of `T_390`, isolated as its own declaration.

This is `P_82.left R → P_148.left R`, i.e. the second conjunct of the `⟹` direction of `T_390`.

Proof: `exists_isCoatom_of_isArtinianQuotient_of_isLeftTNilpotent` in `DartLean/Slop/Radicals/TNilpotent.lean`
— Nakayama for a left T-nilpotent radical (Lam, *FCNR* (23.16), p. 342) plus semisimplicity of
`R ⧸ J(R)`. -/
theorem T_390_perfect_imp_max : P_82.left R → P_148.left R := by
  dsimp [P_82, P_148, RingProperty.left]
  rintro ⟨hsemi, hT⟩ M _ _ hnt
  exact exists_isCoatom_of_isArtinianQuotient_of_isLeftTNilpotent hsemi (isLeftTNilpotent_iff_old.mpr hT) M

/-- DART `LOG_000390`: *"ring is perfect on the right `<==>` ring is π-regular AND ring is max
ring on the right AND ring is orthogonally finite."*

DART's citation for this row is `CITE_000221` = **A. A. Tuganbaev, *Rings Close to Regular*,
Kluwer (Math. and its Applications 545), 2002, Remark 26.5, p. 212**, which reads: *"For a ring
`A` the following are equivalent: (1) `A` is a π-regular orthogonally finite right max ring;
(2) `A` is a strongly π-regular orthogonally finite right max ring; (3) `A` is a right perfect
ring."*  The citation is **correct**; note in particular that this is *not* the form of Bass's
Theorem P stated in Lam, *FCNR* (23.20), p. 344 or in Camillo–Fuller, *On Loewy length of rings*,
Pacific J. Math. **53** (1974) 347, both of which use the dual "every nonzero module has a
*minimal* submodule" condition and carry no π-regularity clause.

**Sidedness.** `P_82` (perfect) and `P_148` (max ring) both carry DART side code `3` ("on the
right"), which is this repo's `.right` directly (`.right := toPred Rᵐᵒᵖ`; see the corrected note
in `T_417`'s docstring). `P_46` (π-regular) and `P_39` (orthogonally finite) are
`SymmetricRingProperty`s.  Both one-sided properties carry the same side consistently, so `T_390`
below (DART's literal sentence) is the left-handed core `T_390_mirror` instantiated at `Rᵐᵒᵖ`.

**Status: fully proved.**  The four implications are:

* `perfect ⟹ π-regular` — `IsLeftPerfectRing.exists_pow_eq_pow_succ_mul`
  (`DartLean/Slop/ChainConditions/BassTheoremP.lean`, the powers case of Bass's (1) ⟹ (3)) gives *strong*
  π-regularity, and `isPiRegular_of_exists_pow_eq_pow_succ_mul` (`DartLean/Slop/Regular/PiRegular.lean`)
  converts that to π-regularity via Dischinger's hard step, `P45.exists_regular_witness`.
  Tuganbaev, Theorem 23.2 and Prop. 23.4(3).
* `perfect ⟹ left max ring` — `T_390_perfect_imp_max` above (Nakayama for a left T-nilpotent
  radical, Lam, *FCNR* (23.16), p. 342, plus semisimplicity of `R ⧸ J(R)`).  Tuganbaev,
  Prop. 26.3(1).
* `perfect ⟹ orthogonally finite` — `T_593` applied to the semilocal half of `P_82`.
* `⟸` — the T-nilpotence half of `P_82` comes from the max-ring hypothesis by `T_388` (Hamsher),
  and the semilocal half from `isArtinianRing_quotient_jacobson_of_isPiRegular`
  (`DartLean/Slop/Regular/PiRegular.lean`), which is Tuganbaev, Prop. 23.4(5).

**Weaker hypotheses suffice.**  The `⟸` direction never uses all three
hypotheses at once: `P_148.left` alone gives left T-nilpotence of `J(R)`, and `P_46 ∧ P_39` alone
give semilocality.  So DART's `LOG_000390` `⟸` direction splits into two independent rules,
neither of which is in DART as far as this formalization can tell:

* *π-regular ∧ orthogonally finite ⟹ semilocal* (`PROP_000046 ∧ PROP_000039 ⟹ PROP_000024`);
* *max ring on the right ⟹ T-nilpotent radical* (already recorded as `LOG_000388`). -/
theorem T_390_mirror : P_82.left R ↔ P_46 R ∧ P_148.left R ∧ P_39 R := by
  dsimp [P_82, P_46, P_148, P_39, RingProperty.left]
  constructor
  · rintro ⟨hsemi, hT⟩
    refine ⟨?_, ?_, T_593 (R := R) hsemi⟩
    · -- `perfect ⟹ π-regular`, via Dischinger's hard step
      have hperf : IsLeftPerfectRing R :=
        isLeftPerfectRing_iff_isArtinianRing.mpr ⟨hsemi, isLeftTNilpotent_iff_old.mpr hT⟩
      exact isPiRegular_of_exists_pow_eq_pow_succ_mul
        (IsLeftPerfectRing.exists_pow_eq_pow_succ_mul hperf)
    · -- `perfect ⟹ left max ring`: Lam (23.16) + semisimplicity of `R ⧸ J(R)`.
      exact T_390_perfect_imp_max (R := R) ⟨hsemi, hT⟩
  · rintro ⟨hreg, hmax, horth⟩
    refine ⟨?_, T_388_mirror (R := R) hmax⟩
    · -- `π-regular ∧ orthogonally finite ⟹ semilocal` (Tuganbaev, Prop. 23.4(5));
      -- note the max-ring hypothesis `hmax` is *not* needed for this conjunct
      exact isArtinianRing_quotient_jacobson_of_isPiRegular hreg horth

@[dart_ring_theorem]
theorem T_390 : P_82.right R ↔ P_46 R ∧ P_148.right R ∧ P_39 R := by
  have h46 := SymmetricRingProperty.symmetric_iff R P_46
  have h39 := SymmetricRingProperty.symmetric_iff R P_39
  constructor
  · intro h
    obtain ⟨ha, hb, hc⟩ := (T_390_mirror (R := Rᵐᵒᵖ)).mp h
    exact ⟨h46.mpr ha, hb, h39.mpr hc⟩
  · rintro ⟨ha, hb, hc⟩
    exact (T_390_mirror (R := Rᵐᵒᵖ)).mpr ⟨h46.mp ha, hb, h39.mp hc⟩

end DartLean
