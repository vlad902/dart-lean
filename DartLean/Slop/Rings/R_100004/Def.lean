module

public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.Valuation.ValuationRing

@[expose] public section

universe u

namespace DartLean

open IsLocalRing

/-! # `R_100004`: a local ring with a *disconnected* (hence non-local) localization

`MP_9` asks whether `P.left R → P.left (Localization S)` for an arbitrary submonoid `S` of a
commutative ring with `Nontrivial (Localization S)`.  For every "locality-flavoured" property this
fails, and the sharpest failure is already visible for `P_23` (`IsLocalRing`) itself: a localization
of a local ring at a submonoid that is *not* the complement of a prime need not be local.  (The
`Localization.AtPrime` case is of course fine — that is `MP_11`'s setting, not `MP_9`'s.)

The witness built here is the "glued pair" / conductor square
`R = A ×_{A/𝔪} A = {(a, b) ∈ A × A : a - b ∈ 𝔪}`
for a local domain `A` with maximal ideal `𝔪`.  It is the affine algebra of two copies of
`Spec A` glued at their closed points — the arithmetic avatar of `k[x,y]/(xy)` localized at the
origin (indeed `A = k⟦x⟧` gives exactly `k⟦x,y⟧/(xy)`, and `A = ℤ_(p)` gives `ℤ_(p)[t]/(t² - pt)`).

`R` is local (`instIsLocalRingGluedPair`), hence connected.  But inverting the diagonal element
`π·1 = (π, π)` for `0 ≠ π ∈ 𝔪` separates the two branches: `e = (π, 0)/(π, π)` is an idempotent of
`Localization S` with `e ≠ 0` and `e ≠ 1`.  Concretely for `A = k⟦x⟧` the localization is
`k((x)) × k((x))`.  A ring with a nontrivial idempotent is neither local nor directly irreducible,
so this single witness refutes `MP_9` for both `P_23` and `P_38`.

Standard commutative algebra; see e.g. Atiyah–Macdonald Ch. 3 / Stacks 00CM for the prime
correspondence `Spec S⁻¹R ↪ Spec R` that makes the failure inevitable: the primes of `S⁻¹R` are the
primes of `R` missing `S`, and there is no reason for that subposet to have a unique maximal
element even when `Spec R` does.

DART-unrecorded infrastructure.  `R_100004` is the case `A = ℚ⟦x⟧`, i.e. `ℚ⟦x, y⟧/(xy)`. -/

namespace R_100004

variable (A : Type u) [CommRing A] [IsLocalRing A]

/-- `A ×_{A/𝔪} A = {(a, b) : a - b ∈ 𝔪}`, two copies of `Spec A` glued at the closed point. -/
def GluedPair : Subring (A × A) :=
  ((Ideal.Quotient.mk (maximalIdeal A)).comp (RingHom.fst A A)).eqLocus
    ((Ideal.Quotient.mk (maximalIdeal A)).comp (RingHom.snd A A))

variable {A}

@[simp]
theorem mem_gluedPair {x : A × A} : x ∈ GluedPair A ↔ x.1 - x.2 ∈ maximalIdeal A := by
  simp [GluedPair, RingHom.mem_eqLocus, Ideal.Quotient.eq]

/-- The two coordinates of an element of the glued pair differ by an element of `𝔪`, so one is a
unit exactly when the other is. -/
theorem gluedPair_isUnit_fst_iff_snd {x : GluedPair A} :
    IsUnit (x : A × A).1 ↔ IsUnit (x : A × A).2 := by
  have hmem : (x : A × A).1 - (x : A × A).2 ∈ maximalIdeal A := mem_gluedPair.mp x.property
  constructor
  · intro h1
    by_contra hc
    have h2' : (x : A × A).2 ∈ maximalIdeal A := (mem_maximalIdeal _).mpr hc
    refine ((mem_maximalIdeal _).mp ?_) h1
    have hsplit : (x : A × A).1 = ((x : A × A).1 - (x : A × A).2) + (x : A × A).2 := by ring
    rw [hsplit]
    exact Ideal.add_mem _ hmem h2'
  · intro h2
    by_contra hc
    have h1' : (x : A × A).1 ∈ maximalIdeal A := (mem_maximalIdeal _).mpr hc
    refine ((mem_maximalIdeal _).mp ?_) h2
    have hsplit : (x : A × A).2 = (x : A × A).1 - ((x : A × A).1 - (x : A × A).2) := by ring
    rw [hsplit]
    exact Ideal.sub_mem _ h1' hmem

/-- An element of the glued pair is a unit exactly when its first coordinate is: the second
coordinate differs from the first by an element of `𝔪`, and the coordinatewise inverse lands back
in the subring because `a⁻¹ - b⁻¹ = a⁻¹b⁻¹(b - a)`. -/
theorem gluedPair_isUnit_iff {x : GluedPair A} : IsUnit x ↔ IsUnit (x : A × A).1 := by
  constructor
  · intro h
    exact (Prod.isUnit_iff.mp (h.map (GluedPair A).subtype)).1
  · intro h1
    have hmem : (x : A × A).1 - (x : A × A).2 ∈ maximalIdeal A := mem_gluedPair.mp x.property
    have h2 : IsUnit (x : A × A).2 := gluedPair_isUnit_fst_iff_snd.mp h1
    obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp h1
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h2
    have hab : a - b = (a * b) * ((x : A × A).2 - (x : A × A).1) := by
      linear_combination b * ha - a * hb
    have hy : ((a, b) : A × A) ∈ GluedPair A := by
      rw [mem_gluedPair]
      simpa [← hab] using Ideal.mul_mem_left _ (a * b) (neg_mem hmem)
    refine isUnit_iff_exists_inv.mpr ⟨⟨(a, b), hy⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, Subring.coe_one]
    exact Prod.ext_iff.mpr ⟨by simpa using ha, by simpa using hb⟩

instance instIsLocalRingGluedPair : IsLocalRing (GluedPair A) := by
  have : Nontrivial (GluedPair A) := inferInstance
  refine IsLocalRing.of_nonunits_add ?_
  intro x y hx hy
  rw [mem_nonunits_iff, gluedPair_isUnit_iff] at hx hy
  rw [mem_nonunits_iff, gluedPair_isUnit_iff]
  have hx' : (x : A × A).1 ∈ maximalIdeal A := (mem_maximalIdeal _).mpr hx
  have hy' : (y : A × A).1 ∈ maximalIdeal A := (mem_maximalIdeal _).mpr hy
  have hsum : ((x + y : GluedPair A) : A × A).1 = (x : A × A).1 + (y : A × A).1 := rfl
  rw [hsum]
  exact (mem_maximalIdeal _).mp (Ideal.add_mem _ hx' hy')

/-- **The localization of the local ring `A ×_{A/𝔪} A` at the powers of the diagonal `(π, π)`
carries a nontrivial idempotent.**  For `A = k⟦x⟧` and `π = x` the localization is
`k((x)) × k((x))` and the idempotent is `(1, 0)`. -/
theorem gluedPair_localization_nontrivial_idempotent [IsDomain A] {π : A}
    (hu : ¬ IsUnit π) (h0 : π ≠ 0) :
    ∃ (S : Submonoid (GluedPair A)) (_ : Nontrivial (Localization S)) (e : Localization S),
      IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  have hπm : π ∈ maximalIdeal A := (mem_maximalIdeal _).mpr hu
  set s : GluedPair A := ⟨(π, π), by simp⟩ with hsdef
  set u : GluedPair A := ⟨(π, 0), by simpa using hπm⟩ with hudef
  -- every element of the submonoid is a diagonal power `(πⁿ, πⁿ)`
  have hcoe : ∀ c ∈ Submonoid.powers s, ∃ n : ℕ, (c : A × A) = (π ^ n, π ^ n) := by
    rintro c ⟨n, rfl⟩
    exact ⟨n, by simp [hsdef]⟩
  have hne : ∀ c ∈ Submonoid.powers s, ((c : A × A)).1 ≠ 0 := by
    intro c hc
    obtain ⟨n, hn⟩ := hcoe c hc
    simp only [hn]
    exact pow_ne_zero n h0
  -- the localization is nontrivial: `0` is not a power of `(π, π)`
  have hnt : Nontrivial (Localization (Submonoid.powers s)) := by
    refine ⟨1, 0, ?_⟩
    rw [← Localization.mk_one (S := Submonoid.powers s),
      show (0 : Localization (Submonoid.powers s)) = Localization.mk 0 1 by
        rw [Localization.mk_one_eq_algebraMap, map_zero],
      Ne, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    rintro ⟨c, hc⟩
    refine hne c c.property ?_
    have := congrArg (fun z : GluedPair A => (z : A × A).1) hc
    simpa using this
  refine ⟨Submonoid.powers s, hnt, Localization.mk u ⟨s, Submonoid.mem_powers s⟩, ?_, ?_, ?_⟩
  · change Localization.mk u _ * Localization.mk u _ = Localization.mk u _
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    apply Subtype.ext
    simp [hsdef, hudef, Prod.ext_iff]
    ring
  · rw [show (0 : Localization (Submonoid.powers s)) = Localization.mk 0 1 by
        rw [Localization.mk_one_eq_algebraMap, map_zero],
      Ne, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    rintro ⟨c, hc⟩
    refine hne c c.property ?_
    have hfst : ((c : GluedPair A) : A × A).1 * π = 0 := by
      have h := congrArg (fun z : GluedPair A => (z : A × A).1) hc
      simpa [hudef] using h
    rcases mul_eq_zero.mp hfst with h | h
    · exact h
    · exact absurd h h0
  · rw [← Localization.mk_one (S := Submonoid.powers s), Ne, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    rintro ⟨c, hc⟩
    obtain ⟨n, hn⟩ := hcoe c c.property
    have hsnd : π ^ n * π = 0 := by
      have h := congrArg (fun z : GluedPair A => (z : A × A).2) hc
      simpa [hudef, hsdef, hn] using h.symm
    exact (mul_ne_zero (pow_ne_zero n h0) h0) hsnd

end R_100004

/-! ### The concrete witness in `Type u`

`k⟦x⟧` for `k = ULift ℚ` is a discrete valuation ring, in particular a local domain, and `x` is a
nonzero nonunit. -/

/-- `R_100004 = k⟦x⟧ ×_k k⟦x⟧ ≅ k⟦x, y⟧/(xy)` (`k = ULift ℚ`): a local ring in `Type u` whose
localization at the powers of `x` is `k((x)) × k((x))`, which is neither local nor connected. -/
abbrev R_100004 : Type u := R_100004.GluedPair (PowerSeries QWitness.{u})

namespace R_100004

theorem localization_nontrivial_idempotent :
    ∃ (S : Submonoid R_100004.{u}) (_ : Nontrivial (Localization S)) (e : Localization S),
      IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 :=
  gluedPair_localization_nontrivial_idempotent
    (A := PowerSeries QWitness.{u}) (π := PowerSeries.X)
    PowerSeries.prime_X.not_isUnit PowerSeries.X_ne_zero

end R_100004

end DartLean
