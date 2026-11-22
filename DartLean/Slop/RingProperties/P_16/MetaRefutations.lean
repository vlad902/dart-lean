module

public import DartLean.Slop.RingProperties.P_16.Def
public import DartLean.Slop.Rings.R_100255.Def
public import DartLean.Slop.Matrix.CornerZero
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic.ENatToNat

@[expose] public section

/-! # Metaproperty refutations for `P_16`

Hand-written `not_MP_<k>_P_16` refutations (moved out of `Meta.lean`). -/

namespace DartLean

section

universe u

/-! ## Power series rings (`MP_14`) — REFUTED

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000016`).  `MP_14 P_16` is **false** for *every* nontrivial base ring `R`, by the exact mirror
of the argument behind DART's recorded `METAPROP_000012` = false.

The witness ideal is `(X²) ⊆ R⟦X⟧` (described
noncommutatively as `{f | constantCoeff f = 0 ∧ coeff 1 f = 0}`).  It is proper, `X · r · X` lies
in it for every `r`, but `X` does not — so it fails the elementwise semiprimeness criterion
`semiprime_quotient_iff` outright.  A field is the downstairs witness: its only proper two-sided
ideal is `⊥`, and `a · 1 · a = 0` forces `a = 0` there.

The same ideal refutes `PROP_000017` (fully prime), and the same `(X²)` in `R[X]` is the classical
reason DART records `METAPROP_000012` false for both. -/

/-- A field is fully semiprime: in a proper two-sided ideal `I` of a field, `a * 1 * a ∈ I` with
`a ≠ 0` would put the unit `a * a` in `I`. -/
theorem P_16_qWitness : P_16.left QWitness.{u} := by
  dsimp [P_16, RingProperty.left]
  intro I hI
  refine (semiprime_quotient_iff I).mpr ?_
  intro a ha
  rcases eq_or_ne a 0 with rfl | h0
  · exact I.zero_mem
  · have haa : a * a ∈ I := by simpa using ha 1
    have h1 : (1 : QWitness.{u}) ∈ I := by
      have hm := I.mul_mem_right (a * a) (a * a)⁻¹ haa
      rwa [mul_inv_cancel₀ (mul_ne_zero h0 h0)] at hm
    exact absurd (I.eq_top h1) hI

end

/-- `PROP_000016` does not satisfy `METAPROP_000006` (arbitrary direct products).  DART-unrecorded
(`METAPROP_000006` has no record for `PROP_000016`); Jeon–Kim–Lee 2010 Prop. 3.2(1) claims the
opposite with a broken proof (flagged by Gardner 2013).

By `MP_6_P_16_iff_uniformSandwichBound` it suffices to exhibit, for every `N`, an element of some
fully semiprime ring that is not a sum of `N` sandwiches `u · a · r · a · v`.  One ring serves all
`N`: Laurent series `B((t))` over the simple locally matricial `ℚ`-algebra `B` of
`DartLean/Slop/Rings/R_100255/BratteliTowers.lean` (`R_100255.exists_not_sandwichLen` in
`R_100255/Def.lean`, lifted along `ULift`).  So `∏_ℕ B((t))` is not fully idempotent. -/
@[dart_metaproperty]
theorem not_MP_6_P_16.{u} : ¬ MP_6.{u} P_16 := by
  rw [MP_6_P_16_iff_uniformSandwichBound]
  rintro ⟨N, hN⟩
  obtain ⟨a, ha⟩ := R_100255.exists_not_sandwichLen N
  obtain ⟨u, r, v, h⟩ := hN (ULift.{u} (HahnSeries ℤ R_100255.B)) _
    (P_16.ulift_iff.mpr R_100255.P_16_hahnSeries) (ULift.up a)
  refine ha ⟨fun k => (u k).down, fun k => (r k).down, fun k => (v k).down, ?_⟩
  have h' := congrArg (ULift.ringEquiv : ULift.{u} _ ≃+* _) h
  simp only [map_sum, map_mul] at h'
  exact h'

end DartLean
