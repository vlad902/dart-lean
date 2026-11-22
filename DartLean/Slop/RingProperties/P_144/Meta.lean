module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.Slop.Matrix.Corner
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc
public import DartLean.Slop.Polynomial.PolynomialIdempotentIdeal
import DartLean.Slop.Matrix.Compressible

@[expose] public section

namespace DartLean

universe u

/-! # Metaproperties of `P_144` (compressible)

DART records `PROP_000144` as having `METAPROP_000007` (the corner `eRe` for *any* idempotent
`e`, `MP_7`), from which `METAPROP_000008` (the full-idempotent case, `MP_8`) follows for free via
the generic `MP_8_of_MP_7` bridge.

The general, unconditional fact behind compressibility is `centerCorner e ⊆ cornerCenter e`
(`centerCorner_subset_cornerCenter`, no compressibility hypothesis needed): compressibility is
exactly the assertion of the *reverse* inclusion, for every idempotent.

`MP_7_P_144`'s argument: for an idempotent `f` of `Q = eRe`, the sub-corner `f • Q • f` coincides,
as a subset of `R`, with `f.1 • R • f.1` computed directly (`cornerCenter_corner_eq`) — no
fullness of `e` or idempotency of `f` is needed for *this* part, since `f.1 ∈ eRe` is already
absorbed by `e`. Compressibility of `R`, applied to the idempotent `f.1`, then gives
`cornerCenter f.1 = centerCorner f.1 = f.1 • Z(R) • f.1`; every witness `z ∈ Z(R)` here is
realized *inside* `Q` via `Corner.proj he z ∈ Z(Q)` (`proj_mem_center`, itself the `f = 1` case of
`cornerCenter_corner_eq`). -/

section CompressibleCorner

variable {R : Type u} [Ring R]

theorem idem_mul_center_mul {e z : R} (he : IsIdempotentElem e) (hz : z ∈ Set.center R) :
    e * z * e = e * z := by
  have hze : e * z = z * e := Semigroup.mem_center_iff.mp hz e
  rw [mul_assoc, ← hze, ← mul_assoc, he.eq]

/-- The corner of the identity element `1 : S` is all of `S`, so `cornerCenter 1` (elements of
`1•S•1` commuting with everything in `1•S•1`) is just `Set.center S`. -/
theorem cornerCenter_one {S : Type u} [Ring S] : cornerCenter (1 : S) = Set.center S := by
  ext x
  simp only [cornerCenter, Set.mem_ofPred_eq, Semigroup.mem_center_iff]
  constructor
  · rintro ⟨-, hcomm⟩ g
    have hg : (1 : S) * g * 1 = g := by rw [one_mul, mul_one]
    have heq := hcomm (1 * g * 1) ⟨g, rfl⟩
    rw [hg] at heq
    exact heq.symm
  · intro hcomm
    refine ⟨⟨x, by simp⟩, ?_⟩
    rintro y ⟨r, rfl⟩
    simp only [one_mul, mul_one]
    exact (hcomm r).symm

/-- **The corner-center of an element `f` of the corner ring `he.Corner` matches the
corner-center of `f.1` computed directly in `R`.** Since `f.1 ∈ eRe` is already absorbed by `e`
(`e * f.1 = f.1 = f.1 * e`), the sub-corner `f•(eRe)•f` computed inside `eRe` coincides, as a
subset of `R`, with the corner `f.1•R•f.1` computed directly — no fullness or idempotency of `f`
is needed. -/
theorem cornerCenter_corner_eq {e : R} (he : IsIdempotentElem e) (f : he.Corner) :
    Subtype.val '' cornerCenter (R := he.Corner) f = cornerCenter (R := R) f.val := by
  have hfe : f.val * e = f.val := Corner.val_mul he f
  have hef : e * f.val = f.val := Corner.mul_val he f
  have hstep1 : ∀ r : R, f.val * r * f.val = (f * Corner.proj he r * f : he.Corner).val := by
    intro r
    change f.val * r * f.val = f.val * (Corner.proj he r).val * f.val
    rw [Corner.proj_val]
    calc f.val * r * f.val = f.val * e * r * (e * f.val) := by rw [hfe, hef]
      _ = f.val * (e * r * e) * f.val := by noncomm_ring
  have hstep2 : ∀ q : he.Corner, (f * q * f : he.Corner).val = f.val * q.val * f.val :=
    fun _ => rfl
  have hrange_eq : Set.range (fun r : R => f.val * r * f.val)
      = Subtype.val '' Set.range (fun q : he.Corner => f * q * f) := by
    ext w
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨f * Corner.proj he r * f, ⟨Corner.proj he r, rfl⟩, (hstep1 r).symm⟩
    · rintro ⟨x, ⟨q, rfl⟩, rfl⟩
      exact ⟨q.val, (hstep2 q).symm⟩
  ext w
  simp only [cornerCenter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hxrange, hxcomm⟩, rfl⟩
    refine ⟨by rw [hrange_eq]; exact ⟨x, hxrange, rfl⟩, ?_⟩
    rintro v hv
    rw [hrange_eq] at hv
    obtain ⟨y, hyrange, rfl⟩ := hv
    exact congrArg Subtype.val (hxcomm y hyrange)
  · rintro ⟨hwrange, hwcomm⟩
    rw [hrange_eq] at hwrange
    obtain ⟨x, hxrange, rfl⟩ := hwrange
    refine ⟨x, ⟨hxrange, ?_⟩, rfl⟩
    rintro y hyrange
    apply Subtype.ext
    refine hwcomm y.val ?_
    rw [hrange_eq]
    exact ⟨y, hyrange, rfl⟩

/-- **A central element of `R`, projected into the corner `eRe`, is central in `eRe`.** The `f = 1`
case of `cornerCenter_corner_eq` (`(1 : he.Corner).1 = e`, and `cornerCenter 1 = Set.center _`
by `cornerCenter_one`), combined with the general `centerCorner_subset_cornerCenter`. -/
theorem proj_mem_center {e : R} (he : IsIdempotentElem e) {z : R} (hz : z ∈ Set.center R) :
    Corner.proj he z ∈ Set.center he.Corner := by
  have h1 : (1 : he.Corner).val = e := rfl
  have hkey : Subtype.val '' cornerCenter (R := he.Corner) (1 : he.Corner) = cornerCenter (R := R) e := by
    rw [cornerCenter_corner_eq he 1, h1]
  rw [← cornerCenter_one]
  have hmem : e * z * e ∈ cornerCenter (R := R) e :=
    centerCorner_subset_cornerCenter he ⟨z, hz, rfl⟩
  rw [← hkey] at hmem
  obtain ⟨w, hw, hwe⟩ := hmem
  have hweq : w = Corner.proj he z := by
    apply Subtype.ext
    rw [hwe, Corner.proj_val]
  rwa [hweq] at hw

end CompressibleCorner

/-- **`P_144` (compressible) passes to `eRe` for *any* idempotent `e`.** See the module docstring
for the argument. -/
@[dart_metaproperty]
theorem MP_7_P_144 : MP_7 P_144 := by
  dsimp [MP_7, P_144, RingProperty.left]
  intro R _ e he hcompress f hf
  have hf1 : IsIdempotentElem f.val := congrArg Subtype.val hf
  apply Set.Subset.antisymm _ (centerCorner_subset_cornerCenter hf)
  intro x hx
  have hx' : x.val ∈ cornerCenter (R := R) f.val := by
    rw [← cornerCenter_corner_eq he f]
    exact ⟨x, hx, rfl⟩
  rw [hcompress f.val hf1] at hx'
  obtain ⟨z, hz, hzeq⟩ := hx'
  refine ⟨Corner.proj he z, proj_mem_center he hz, ?_⟩
  apply Subtype.ext
  change f.val * (Corner.proj he z).val * f.val = x.val
  rw [Corner.proj_val, ← hzeq]
  have hfe : f.val * e = f.val := Corner.val_mul he f
  have hef : e * f.val = f.val := Corner.mul_val he f
  calc f.val * (e * z * e) * f.val = (f.val * e) * z * (e * f.val) := by noncomm_ring
    _ = f.val * z * f.val := by rw [hfe, hef]

/-- **Finite corners.** A free specialization of `MP_7_P_144` via the generic `MP_8_of_MP_7`
bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_144 : MP_8 P_144 := MP_8_of_MP_7 MP_7_P_144


/-! ### Localizations (`MP_9`) -/

/-- Every commutative ring is compressible: both `Z(eRe)` and `e Z(R) e` are literally the
image `{e * r * e : r ∈ R}`, since `Set.center R = Set.univ` and the commutation clause in
`cornerCenter` is vacuous. -/
theorem P_144_of_isMulCommutative (R : Type*) [Ring R] (hc : IsMulCommutative R) :
    P_144 R := by
  let _ : CommRing R := IsMulCommutative.instCommRing
  intro e _
  have h1 : cornerCenter e = Set.range (fun r : R => e * r * e) := by
    ext x
    simp only [cornerCenter, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun _ y _ => mul_comm x y
  have h2 : centerCorner e = Set.range (fun r : R => e * r * e) := by
    rw [centerCorner, Set.center_eq_univ R, Set.image_univ]
  rw [h1, h2]

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000144`).  Degenerate but real: the commutative shadow of "compressible" is
"all commutative rings". -/
@[dart_metaproperty]
theorem MP_9_P_144 : MP_9 P_144 :=
  MP_9_of_forall_isMulCommutative P_144 P_144_of_isMulCommutative

/-! ### The centre (`MP_10`) -/

/-- **`MP_10` (centre) for `PROP_000144` (compressible)** — DART-unrecorded
(`METAPROP_000010` has no record for `PROP_000144`).

Degenerate but real, and the exact analogue of `MP_9_P_144` above: `MP_10` only ever evaluates a
property on the **commutative** ring `Z(R)`, and *every* commutative ring is compressible
(`P_144_of_isMulCommutative`: there `Z(eRe) = eRe = e Z(R) e` because everything in sight is the
whole corner), so the hypothesis on `R` goes unused.  Berberian, *Baer and Baer\* Rings*, 3.29. -/
@[dart_metaproperty]
theorem MP_10_P_144 : MP_10 P_144 :=
  MP_10_of_forall_isMulCommutative P_144 P_144_of_isMulCommutative

/-! ### `MP_11`, `MP_15` — both free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated algebras) each conclude the
property for a **commutative** ring, so a property enjoyed by *every* commutative ring gets both
for free, with the hypothesis entirely unused.  Since the property holds for every commutative
ring (`P_144_of_isMulCommutative`), this closes both DART-unrecorded pairs.  `MP_13` is *not*
free: the completion `NCAdicCompletion` of a noncommutative ring need not be commutative, and in
fact it fails: `not_MP_13_P_144` (in `MetaRefutations.lean`, witness `T₂(K[X])` from
`DartLean/Slop/Rings/R_100243/T2Compressible.lean`). -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000144`).  Degenerate, exactly as `MP_9_P_144`/`MP_10_P_144`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_144 : MP_11 P_144 :=
  MP_11_of_forall_isMulCommutative P_144 P_144_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000144`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_144 : MP_15 P_144 :=
  MP_15_of_forall_isMulCommutative P_144 P_144_of_isMulCommutative

/-! ## Products (`MP_5`/`MP_6`) — **TRUE, and true for arbitrary products**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000144`).

Unlike a general *ideal*, an *idempotent* of `∏ᵢRᵢ` is exactly a tuple of idempotents for **any**
index cardinality (`e * e = e` is checked coordinatewise), and both sides of `P_144`'s equation are
built from sets that decompose coordinatewise as well:

* the corner set `e(∏Rᵢ)e` is `∏ᵢ (eᵢRᵢeᵢ)` (`PiCompressible.mem_cornerRange_iff`) — the
  multiplier `r` may be chosen independently in each coordinate;
* the centre of a product is the product of the centres (Mathlib's `Set.center_pi`);
* hence `Z(e(∏Rᵢ)e) = ∏ᵢ Z(eᵢRᵢeᵢ)` (`cornerCenter_pi`) and
  `e·Z(∏Rᵢ)·e = ∏ᵢ eᵢZ(Rᵢ)eᵢ` (`centerCorner_pi`).

For the first of those, the "commutes with the whole corner" condition is tested one coordinate at
a time using `Pi.single i yᵢ`, which is again a corner element because `0 = eⱼ·0·eⱼ` sits in every
other coordinate.  So the equation for the product is the coordinatewise conjunction of the
factors' equations, with no finiteness anywhere. -/

namespace PiCompressible

variable {ι : Type u} (R : ι → Type u) [∀ i, Ring (R i)]

/-- The centre of a product is the product of the centres (Mathlib's `Set.center_pi`, as a
membership criterion). -/
theorem mem_center_pi_iff {x : ∀ i, R i} :
    x ∈ Set.center (∀ i, R i) ↔ ∀ i, x i ∈ Set.center (R i) := by
  rw [Set.center_pi]
  simp

/-- **The corner set of a product is the product of the corner sets**, for any index type: the
multiplier `r` in `e * r * e` may be chosen independently in each coordinate. -/
theorem mem_cornerRange_iff (e : ∀ i, R i) {x : ∀ i, R i} :
    x ∈ Set.range (fun r : (∀ i, R i) => e * r * e) ↔
      ∀ i, x i ∈ Set.range (fun r : R i => e i * r * e i) := by
  constructor
  · rintro ⟨r, rfl⟩ i
    exact ⟨r i, rfl⟩
  · intro h
    choose r hr using h
    exact ⟨r, funext fun i => hr i⟩

/-- `Z(e(∏Rᵢ)e) = ∏ᵢ Z(eᵢRᵢeᵢ)`. -/
theorem cornerCenter_pi (e : ∀ i, R i) :
    cornerCenter e = {x : ∀ i, R i | ∀ i, x i ∈ cornerCenter (e i)} := by
  classical
  ext x
  simp only [cornerCenter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hcomm⟩ i
    refine ⟨(mem_cornerRange_iff R e).mp hx i, ?_⟩
    rintro y ⟨s, rfl⟩
    have hy : (Pi.single i (e i * s * e i) : ∀ j, R j) ∈
        Set.range (fun r : (∀ j, R j) => e * r * e) := by
      rw [mem_cornerRange_iff]
      intro j
      by_cases hj : j = i
      · subst hj
        exact ⟨s, by simp⟩
      · exact ⟨0, by simp [hj]⟩
    have := congrFun (hcomm _ hy) i
    simpa using this
  · intro h
    refine ⟨(mem_cornerRange_iff R e).mpr fun i => (h i).1, ?_⟩
    intro y hy
    have hyi := (mem_cornerRange_iff R e).mp hy
    funext i
    exact (h i).2 (y i) (hyi i)

/-- `e·Z(∏Rᵢ)·e = ∏ᵢ eᵢZ(Rᵢ)eᵢ`. -/
theorem centerCorner_pi (e : ∀ i, R i) :
    centerCorner e = {x : ∀ i, R i | ∀ i, x i ∈ centerCorner (e i)} := by
  classical
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    exact ⟨z i, (mem_center_pi_iff R).mp hz i, rfl⟩
  · intro h
    choose z hz hzx using h
    exact ⟨z, (mem_center_pi_iff R).mpr hz, funext fun i => hzx i⟩

end PiCompressible

/-- **An arbitrary product of compressible rings is compressible.**  See the section docstring:
idempotents, corners and centres all decompose coordinatewise for any index cardinality, so the
equation `Z(eRe) = eZ(R)e` for the product is the conjunction of the factors' equations. -/
@[dart_metaproperty]
theorem MP_6_P_144 : MP_6.{u} P_144 := by
  classical
  dsimp [MP_6, P_144, RingProperty.left]
  intro ι _ R _ h e he
  have hei : ∀ i, IsIdempotentElem (e i) := fun i => congrFun he i
  rw [PiCompressible.cornerCenter_pi, PiCompressible.centerCorner_pi]
  ext x
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun i => by rw [h i (e i) (hei i)]

/-- **Finite products.**  The special case of `MP_6_P_144` via the generic bridge
`MP_5_of_MP_6`. -/
@[dart_metaproperty]
theorem MP_5_P_144 : MP_5.{u} P_144 := MP_5_of_MP_6 MP_6_P_144

/-! ### Quotient rings (`MP_4`) — **REFUTED**

**DART-unrecorded (`METAPROP_000004` has no record for `PROP_000144`).  `MP_4 P_144` is false.  Formalized as `not_MP_4_P_144`
(`DartLean/Slop/RingProperties/P_144/MetaRefutations.lean`, engine `DartLean/Slop/RingProperties/P_144/FreeAlgebraImage.lean`).**

The refutation is an instance of the **free-algebra engine**: every ring is a quotient of a free ring `ℤ⟨X⟩`, and a free ring is a **domain**, so its
only idempotents are `0` and `1` — and for those two the compressibility equation is a tautology
(`P_144_of_isIdempotentElem_trivial` below, which makes this half of the refutation
machine-checked).  Hence `MP_4 P_144` fails for *any* non-compressible ring.

**Witness (both ends DART-recorded).**  `R := ℤ⟨X⟩` for `X` the underlying set of
`A := ` DART's **`RING_000020`**, the triangular ring `[[ℚ, k], [0, k]]` with `k` the field of
constructible numbers; `I := ker(ℤ⟨X⟩ ↠ A)`, a proper two-sided ideal.  `R` is compressible (it is
a domain), and DART records `PROP_000144` **false** on `A`.  Concretely the failure is visible at
`e := E₂₂`.  First, `Z(A) ≅ ℚ` sits diagonally: a central `[a, m; 0, c]` must have `m = 0`
(commute with `E₁₁`) and `a x = x c` for every `x ∈ k` (commute with `[0, x; 0, 0]`), and `x = 1`
forces `a = c`, which then lies in `ℚ`.  But `eAe = [0, 0; 0, k] ≅ k` is commutative, so
`Z(eAe) ≅ k`, while `e Z(A) e ≅ ℚ ⊊ k`.  The general mechanism: in a triangular ring
`[[A, M], [0, B]]` the centre is cut down to the pairs `(a, b)` acting equally on `M`, while the
corner `B` keeps its whole centre.

A second DART-recorded witness with the same shape: **`RING_000087`**, "Berberian's incompressible
Baer ring" `[[ℂ, ℍ], [0, ℍ]]` (Berberian, *Baer \*-Rings*, Springer 1972, §3; this is DART's own
named example of an incompressible ring).  There `Z = ℝ` diagonally while the `E₁₁`-corner is `ℂ`,
so `Z(eRe) = ℂ ⊋ ℝ = e Z(R) e`.

**Cross-check against DART's ring table.** Exactly three rings carry `PROP_000144 = false`
(`RING_000020`, `RING_000087`, `RING_000157 = 𝔽₂[S₄]`); all three are finitely generated rings,
hence quotients of free rings, so every one of them refutes `MP_4` on its own. -/

/-- **A ring whose only idempotents are `0` and `1` is compressible** — in particular every
domain, every local ring, and every free ring `ℤ⟨X⟩` is.  Both corners are degenerate: `eRe = R`
for `e = 1` (`cornerCenter_one`), and `eRe = 0` for `e = 0`.

This is the machine-checked half of the `MP_4` refutation recorded above. -/
theorem P_144_of_isIdempotentElem_trivial {R : Type u} [Ring R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : P_144 R := by
  intro e he
  rcases h e he with rfl | rfl
  · ext x
    constructor
    · rintro ⟨⟨r, hr⟩, -⟩
      exact ⟨0, Set.zero_mem_center, by simp [← hr]⟩
    · rintro ⟨z, -, rfl⟩
      exact ⟨⟨0, by simp⟩, by rintro y ⟨r, rfl⟩; simp⟩
  · rw [cornerCenter_one, centerCorner]
    ext x
    simp


/-! ## Power series rings (`MP_14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000144`).

Idempotents of `R⟦X⟧` are *not* constant in general, but — unlike in `R[X]` — every one of them
is **conjugate to a constant one by a unit of `R⟦X⟧`**.  That is the whole content of this
section, and it is what makes `MP_14` work but not `MP_12` (see the note below):

* if `f ∈ R⟦X⟧` is idempotent with `c := constantCoeff f` (an idempotent of `R`) and
  `e₀ := C c`, then `w := f·e₀ + (1-f)(1-e₀)` satisfies `w·e₀ = f·e₀ = f·w`, and
  `constantCoeff w = c·c + (1-c)(1-c) = 1`, so `w` is a **unit** of `R⟦X⟧`
  (`PowerSeries.isUnit_iff_constantCoeff`, valid for noncommutative `R`) and `f = w e₀ w⁻¹`;
* compressibility is invariant under conjugation by a unit, because conjugation is a ring
  automorphism and both `cornerCenter` and `centerCorner` transport along ring isomorphisms
  (`DartLean.image_cornerCenter'`/`DartLean.image_centerCorner'` in `P_144/Def.lean`);
* for a *constant* idempotent `C c`, everything is computed coefficientwise: the corner set,
  the centre of `R⟦X⟧`, `cornerCenter (C c)` and `centerCorner (C c)` are all "all coefficients
  lie in the corresponding subset of `R`", so `Z(cRc) = cZ(R)c` in `R` gives
  `Z(e₀R⟦X⟧e₀) = e₀Z(R⟦X⟧)e₀` in `R⟦X⟧`.

**`MP_12` (polynomial rings) is *not* settled by this argument**: the same `w` has
`constantCoeff w = 1`, a unit of `R⟦X⟧` but not of `R[X]` in general, and indeed an idempotent of
`R[X]` need not be conjugate to a constant one.  `MP_12_P_144` is proved by a different route; see
the `MP_12` section below. -/

namespace PowerSeriesCompressible

open PowerSeries

variable {R : Type u} [Ring R]

/-- Conjugation by a unit, as a ring automorphism. -/
def conjEquiv (u : Rˣ) : R ≃+* R where
  toFun x := (u : R) * x * (↑u⁻¹ : R)
  invFun x := (↑u⁻¹ : R) * x * (u : R)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]

@[simp] theorem conjEquiv_apply (u : Rˣ) (x : R) : conjEquiv u x = (u : R) * x * (↑u⁻¹ : R) := rfl

/-- Two power series commute as soon as all their coefficients do. -/
theorem mul_comm_of_coeff_comm {x y : R⟦X⟧}
    (h : ∀ i j, coeff i x * coeff j y = coeff j y * coeff i x) : x * y = y * x := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    ← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => coeff p.1 y * coeff p.2 x)]
  exact Finset.sum_congr rfl fun p _ => h p.1 p.2

/-- The centre of `R⟦X⟧` is computed coefficientwise. -/
theorem mem_center_powerSeries_iff {x : R⟦X⟧} :
    x ∈ Set.center R⟦X⟧ ↔ ∀ n, coeff n x ∈ Set.center R := by
  constructor
  · intro hx n
    rw [Semigroup.mem_center_iff]
    intro g
    have h2 := congrArg (coeff n) (Semigroup.mem_center_iff.mp hx (C g))
    rwa [coeff_C_mul, coeff_mul_C] at h2
  · intro h
    rw [Semigroup.mem_center_iff]
    intro g
    exact (mul_comm_of_coeff_comm fun i j =>
      (Semigroup.mem_center_iff.mp (h i) (coeff j g)).symm).symm

/-- The corner set of a *constant* idempotent is computed coefficientwise. -/
theorem mem_cornerRange_powerSeries_iff (c : R) {x : R⟦X⟧} :
    x ∈ Set.range (fun r : R⟦X⟧ => (C c : R⟦X⟧) * r * C c) ↔
      ∀ n, coeff n x ∈ Set.range (fun r : R => c * r * c) := by
  constructor
  · rintro ⟨r, rfl⟩ n
    exact ⟨coeff n r, by rw [coeff_mul_C, coeff_C_mul]⟩
  · intro h
    choose r hr using h
    exact ⟨PowerSeries.mk r, PowerSeries.ext fun n => by
      rw [coeff_mul_C, coeff_C_mul, coeff_mk]; exact hr n⟩

/-- `Z(e₀ R⟦X⟧ e₀)` for a constant idempotent `e₀ = C c`, coefficientwise. -/
theorem cornerCenter_C (c : R) :
    cornerCenter (C c : R⟦X⟧) = {x : R⟦X⟧ | ∀ n, coeff n x ∈ cornerCenter c} := by
  ext x
  simp only [cornerCenter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hcomm⟩ n
    refine ⟨(mem_cornerRange_powerSeries_iff c).mp hx n, ?_⟩
    rintro y ⟨s, rfl⟩
    have hy : (C (c * s * c) : R⟦X⟧) ∈ Set.range (fun r : R⟦X⟧ => (C c : R⟦X⟧) * r * C c) :=
      ⟨C s, by change (C c : R⟦X⟧) * C s * C c = C (c * s * c); rw [← map_mul, ← map_mul]⟩
    have h2 := congrArg (coeff n) (hcomm _ hy)
    rwa [coeff_mul_C, coeff_C_mul] at h2
  · intro h
    refine ⟨(mem_cornerRange_powerSeries_iff c).mpr fun n => (h n).1, ?_⟩
    rintro y hy
    have hyi := (mem_cornerRange_powerSeries_iff c).mp hy
    exact mul_comm_of_coeff_comm fun i j => (h i).2 (coeff j y) (hyi j)

/-- `e₀ Z(R⟦X⟧) e₀` for a constant idempotent `e₀ = C c`, coefficientwise. -/
theorem centerCorner_C (c : R) :
    centerCorner (C c : R⟦X⟧) = {x : R⟦X⟧ | ∀ n, coeff n x ∈ centerCorner c} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩ n
    exact ⟨coeff n z, mem_center_powerSeries_iff.mp hz n, by rw [coeff_mul_C, coeff_C_mul]⟩
  · intro h
    choose z hz hzx using h
    refine ⟨PowerSeries.mk z, mem_center_powerSeries_iff.mpr fun n => by
        rw [coeff_mk]; exact hz n, ?_⟩
    exact PowerSeries.ext fun n => by rw [coeff_mul_C, coeff_C_mul, coeff_mk]; exact hzx n

/-- **Compressibility at a constant idempotent** transfers from `R` to `R⟦X⟧`. -/
theorem compressible_C {c : R} (h : cornerCenter c = centerCorner c) :
    cornerCenter (C c : R⟦X⟧) = centerCorner (C c : R⟦X⟧) := by
  rw [cornerCenter_C, centerCorner_C, h]

/-- **Every idempotent of `R⟦X⟧` is conjugate, by a unit, to the constant idempotent given by its
constant coefficient.**  The conjugator is `w = f e₀ + (1-f)(1-e₀)`, which has constant
coefficient `1` and is therefore a unit of `R⟦X⟧`. -/
theorem exists_conj_constant {f : R⟦X⟧} (hf : IsIdempotentElem f) :
    ∃ u : (R⟦X⟧)ˣ, f = conjEquiv u (C (PowerSeries.constantCoeff f)) := by
  set c : R := PowerSeries.constantCoeff f with hcdef
  have hc : IsIdempotentElem c := hf.map (PowerSeries.constantCoeff (R := R))
  set e₀ : R⟦X⟧ := C c with he₀def
  have he₀ : IsIdempotentElem e₀ := by
    change e₀ * e₀ = e₀
    rw [he₀def, ← map_mul, hc.eq]
  set w : R⟦X⟧ := f * e₀ + (1 - f) * (1 - e₀) with hwdef
  have h1 : (1 - e₀) * e₀ = 0 := by rw [sub_mul, one_mul, he₀.eq, sub_self]
  have h2 : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hf.eq, sub_self]
  have hwe : w * e₀ = f * e₀ := by
    rw [hwdef, add_mul, mul_assoc, he₀.eq, mul_assoc, h1, mul_zero, add_zero]
  have hfw : f * w = f * e₀ := by
    rw [hwdef, mul_add, ← mul_assoc, hf.eq, ← mul_assoc, h2, zero_mul, add_zero]
  have hwc : PowerSeries.constantCoeff w = 1 := by
    have hstep : PowerSeries.constantCoeff w = c * c + (1 - c) * (1 - c) := by
      rw [hwdef, he₀def]
      simp only [map_add, map_mul, map_sub, map_one, PowerSeries.constantCoeff_C, ← hcdef]
    rw [hstep]
    calc c * c + (1 - c) * (1 - c) = c * c + (1 - c - c + c * c) := by noncomm_ring
      _ = c + (1 - c - c + c) := by rw [hc.eq]
      _ = 1 := by abel
  have hu : IsUnit w := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hwc]
    exact isUnit_one
  refine ⟨hu.unit, ?_⟩
  have hinv : w * (↑hu.unit⁻¹ : R⟦X⟧) = 1 := by
    have hmi := hu.unit.mul_inv
    rwa [hu.unit_spec] at hmi
  rw [conjEquiv_apply, hu.unit_spec, hwe, ← hfw, mul_assoc, hinv, mul_one]

end PowerSeriesCompressible

/-- **Power series rings.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000144`).  See the section docstring above for the argument. -/
@[dart_metaproperty]
theorem MP_14_P_144 : MP_14 P_144 := by
  dsimp [MP_14, P_144, RingProperty.left]
  intro R _ h f hf
  obtain ⟨u, hu⟩ := PowerSeriesCompressible.exists_conj_constant hf
  have hc : IsIdempotentElem (PowerSeries.constantCoeff f) :=
    hf.map (PowerSeries.constantCoeff (R := R))
  rw [hu, ← DartLean.image_cornerCenter' (PowerSeriesCompressible.conjEquiv u),
    ← DartLean.image_centerCorner' (PowerSeriesCompressible.conjEquiv u),
    PowerSeriesCompressible.compressible_C (h _ hc)]

/-! ## Polynomial rings (`MP_12`) — **TRUE** (`MP_12_P_144`)

DART-unrecorded (`METAPROP_000012` has no record for `PROP_000144`).

**Conjugacy is the wrong route.**  "Every idempotent of `R[X]` is conjugate to a constant one" is
**false**: for `C = k[t²,t³]` (the cusp, `Pic(C) ⊊ Pic(C[X])`), a non-extended invertible ideal
`I ⊆ C[X]` with `I ⊕ J ≅ C[X]²` gives an idempotent of `M₂(C)[X]` conjugate to no constant one,
yet `M₂(C[X])` is compressible.  So the `MP_14` argument does not transfer.

**The proof.**
* *Density* (`coe_commute_corner`, `coe_mem_cornerCenter`) and the true `MP_14_P_144` give
  `Z(f R[X] f) ⊆ f·Z(R)⟦X⟧` (`exists_center_powerSeries_of_mem_cornerCenter`); this is the only
  use of compressibility.  `MP_12_P_144_of_polynomialWitness` reduces the cell to replacing the
  central power series `z` by a central polynomial.
* *Lemma A* (`PolynomialIdempotentIdeal.C_coeff_zero_mem_span`, any ring): `f(0) ∈ R[X]·f·R[X]`
  for an idempotent `f`.  (Pass to `T = R[X] ⧸ (f)`, shift `Y ↦ Y + π(X)` — a ring hom as `π(X)`
  is central — and use that an idempotent polynomial with zero constant term is `0`.)
* Since `z` is central, `{p | p·z ∈ R[X]}` is a two-sided ideal containing `f`, hence `C f(0)`:
  so `f(0)·z_n = 0` for `n ≫ 0`.  `coeff_mul_center_eq_zero` (every coefficient of `f` lies in
  `R f(0) R`) then gives `f·(z - trunc z) = 0`, so `x = f·p·f` with `p` a central polynomial
  (`polynomialWitness_of_isIdempotentElem`).

Constant idempotents are also handled directly, coefficientwise
(`cornerCenter_C_eq_centerCorner_C_of_P_144`). -/

namespace PolynomialCompressible

open Polynomial

variable {R : Type u} [Ring R]

/-- Two polynomials commute as soon as all their coefficients do. -/
theorem mul_comm_of_coeff_comm {x y : R[X]}
    (h : ∀ i j, x.coeff i * y.coeff j = y.coeff j * x.coeff i) : x * y = y * x := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
    ← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => y.coeff p.1 * x.coeff p.2)]
  exact Finset.sum_congr rfl fun p _ => h p.1 p.2

/-- The centre of `R[X]` is computed coefficientwise. -/
theorem mem_center_polynomial_iff {x : R[X]} :
    x ∈ Set.center R[X] ↔ ∀ n, x.coeff n ∈ Set.center R := by
  constructor
  · intro hx n
    rw [Semigroup.mem_center_iff]
    intro g
    have h2 := congrArg (fun p : R[X] => p.coeff n) (Semigroup.mem_center_iff.mp hx (C g))
    simpa [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C] using h2
  · intro h
    rw [Semigroup.mem_center_iff]
    intro g
    exact (mul_comm_of_coeff_comm fun i j =>
      (Semigroup.mem_center_iff.mp (h i) (g.coeff j)).symm).symm

/-- Rebuild a polynomial from a choice of coefficient witnesses supported on `x.support`. -/
private theorem coeff_supportSum (x : R[X]) (r : ℕ → R) (m : ℕ) :
    (∑ n ∈ x.support, monomial n (r n)).coeff m = if m ∈ x.support then r m else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']

/-- The corner set of a *constant* idempotent is computed coefficientwise. -/
theorem mem_cornerRange_polynomial_iff (c : R) {x : R[X]} :
    x ∈ Set.range (fun r : R[X] => (C c : R[X]) * r * C c) ↔
      ∀ n, x.coeff n ∈ Set.range (fun r : R => c * r * c) := by
  classical
  constructor
  · rintro ⟨r, rfl⟩ n
    exact ⟨r.coeff n, by rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]⟩
  · intro h
    choose r hr using h
    refine ⟨∑ n ∈ x.support, monomial n (r n), AddMonoidAlgebra.ext <| Finsupp.ext fun m => ?_⟩
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, coeff_supportSum]
    by_cases hm : m ∈ x.support
    · simp only [hm, ite_true]; exact hr m
    · simp only [hm, ite_false, mul_zero, zero_mul]
      exact (Polynomial.notMem_support_iff.mp hm).symm

/-- `Z(e₀ R[X] e₀)` for a constant idempotent `e₀ = C c`, coefficientwise. -/
theorem cornerCenter_C (c : R) :
    cornerCenter (C c : R[X]) = {x : R[X] | ∀ n, x.coeff n ∈ cornerCenter c} := by
  ext x
  simp only [cornerCenter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hcomm⟩ n
    refine ⟨(mem_cornerRange_polynomial_iff c).mp hx n, ?_⟩
    rintro y ⟨s, rfl⟩
    have hy : (C (c * s * c) : R[X]) ∈ Set.range (fun r : R[X] => (C c : R[X]) * r * C c) :=
      ⟨C s, by change (C c : R[X]) * C s * C c = C (c * s * c); rw [← map_mul, ← map_mul]⟩
    have h2 := congrArg (fun p : R[X] => p.coeff n) (hcomm (C (c * s * c)) hy)
    simp only [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul] at h2
    exact h2
  · intro h
    refine ⟨(mem_cornerRange_polynomial_iff c).mpr fun n => (h n).1, ?_⟩
    rintro y hy
    have hyi := (mem_cornerRange_polynomial_iff c).mp hy
    exact mul_comm_of_coeff_comm fun i j => (h i).2 (y.coeff j) (hyi j)

/-- `e₀ Z(R[X]) e₀` for a constant idempotent `e₀ = C c`, coefficientwise. -/
theorem centerCorner_C (c : R) :
    centerCorner (C c : R[X]) = {x : R[X] | ∀ n, x.coeff n ∈ centerCorner c} := by
  classical
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩ n
    exact ⟨z.coeff n, mem_center_polynomial_iff.mp hz n, by
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]⟩
  · intro h
    choose z hz hzx using h
    refine ⟨∑ n ∈ x.support, monomial n (z n), mem_center_polynomial_iff.mpr fun m => ?_, ?_⟩
    · rw [coeff_supportSum]
      by_cases hm : m ∈ x.support
      · simpa [hm] using hz m
      · simp only [hm, ite_false]; exact Set.zero_mem_center
    · refine AddMonoidAlgebra.ext <| Finsupp.ext fun m => ?_
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, coeff_supportSum]
      by_cases hm : m ∈ x.support
      · simpa [hm] using hzx m
      · simp only [hm, ite_false, mul_zero, zero_mul]
        exact (Polynomial.notMem_support_iff.mp hm).symm

/-- **Compressibility at a constant idempotent** transfers from `R` to `R[X]`. -/
theorem compressible_C {c : R} (h : cornerCenter c = centerCorner c) :
    cornerCenter (C c : R[X]) = centerCorner (C c : R[X]) := by
  rw [cornerCenter_C, centerCorner_C, h]

end PolynomialCompressible

section Density

open Polynomial PowerSeries

variable {R : Type u} [Ring R]

/-- If every coefficient of `δ` in degrees `≤ n` vanishes, so does every coefficient of `a * δ`. -/
theorem coeff_left_mul_eq_zero {δ : R⟦X⟧} {n : ℕ}
    (h : ∀ j ≤ n, PowerSeries.coeff j δ = 0) (a : R⟦X⟧) :
    ∀ i ≤ n, PowerSeries.coeff i (a * δ) = 0 := by
  intro i hi
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h1 : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
  have hp2 : p.2 ≤ n := by omega
  rw [h p.2 hp2, mul_zero]

/-- If every coefficient of `δ` in degrees `≤ n` vanishes, so does every coefficient of `δ * b`. -/
theorem coeff_right_mul_eq_zero {δ : R⟦X⟧} {n : ℕ}
    (h : ∀ j ≤ n, PowerSeries.coeff j δ = 0) (b : R⟦X⟧) :
    ∀ i ≤ n, PowerSeries.coeff i (δ * b) = 0 := by
  intro i hi
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h1 : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
  have hp1 : p.1 ≤ n := by omega
  rw [h p.1 hp1, zero_mul]

/-- **Density of `R[X]` in `R⟦X⟧`.**  An element of `R[X]` that commutes with the whole corner
`f R[X] f` automatically commutes with the whole (much larger) corner `f R⟦X⟧ f`: commutation is a
coefficientwise identity, and every coefficient of `f g f` is already produced by the polynomial
truncations of `g`. -/
theorem coe_commute_corner {x f : R[X]}
    (h : ∀ g : R[X], x * (f * g * f) = f * g * f * x) (g : R⟦X⟧) :
    (x : R⟦X⟧) * ((f : R⟦X⟧) * g * (f : R⟦X⟧))
      = (f : R⟦X⟧) * g * (f : R⟦X⟧) * (x : R⟦X⟧) := by
  refine PowerSeries.ext fun n => ?_
  set t : R[X] := PowerSeries.trunc (n + 1) g with ht
  set δ : R⟦X⟧ := g - (t : R⟦X⟧) with hδdef
  have hδ : ∀ j ≤ n, PowerSeries.coeff j δ = 0 := by
    intro j hj
    have : (t : R⟦X⟧).coeff j = g.coeff j := by
      simp [ht, Polynomial.coeff_coe, PowerSeries.coeff_trunc, Nat.lt_succ_of_le hj]
    simp [hδdef, this]
  have hg : g = (t : R⟦X⟧) + δ := by rw [hδdef]; abel
  have hzero : ∀ a b : R⟦X⟧, PowerSeries.coeff n (a * δ * b) = 0 :=
    fun a b => coeff_right_mul_eq_zero (coeff_left_mul_eq_zero hδ a) b n le_rfl
  have hL : (x : R⟦X⟧) * ((f : R⟦X⟧) * g * (f : R⟦X⟧))
      = (x : R⟦X⟧) * ((f : R⟦X⟧) * (t : R⟦X⟧) * (f : R⟦X⟧))
        + ((x : R⟦X⟧) * (f : R⟦X⟧)) * δ * (f : R⟦X⟧) := by
    rw [hg]; noncomm_ring
  have hR : (f : R⟦X⟧) * g * (f : R⟦X⟧) * (x : R⟦X⟧)
      = (f : R⟦X⟧) * (t : R⟦X⟧) * (f : R⟦X⟧) * (x : R⟦X⟧)
        + ((f : R⟦X⟧)) * δ * ((f : R⟦X⟧) * (x : R⟦X⟧)) := by
    rw [hg]; noncomm_ring
  have hmid : (x : R⟦X⟧) * ((f : R⟦X⟧) * (t : R⟦X⟧) * (f : R⟦X⟧))
      = (f : R⟦X⟧) * (t : R⟦X⟧) * (f : R⟦X⟧) * (x : R⟦X⟧) := by
    have := congrArg (fun p : R[X] => (p : R⟦X⟧)) (h t)
    simpa [Polynomial.coe_mul, mul_assoc] using this
  rw [hL, hR, map_add, map_add, hzero, hzero, hmid]

/-- The corner-centre of `R[X]` at an idempotent `f` lands inside the corner-centre of `R⟦X⟧`. -/
theorem coe_mem_cornerCenter {x f : R[X]} (hx : x ∈ cornerCenter f) :
    (x : R⟦X⟧) ∈ cornerCenter (f : R⟦X⟧) := by
  obtain ⟨⟨r, hr⟩, hcomm⟩ := hx
  refine ⟨⟨(r : R⟦X⟧), ?_⟩, ?_⟩
  · change (f : R⟦X⟧) * (r : R⟦X⟧) * (f : R⟦X⟧) = (x : R⟦X⟧)
    rw [← Polynomial.coe_mul, ← Polynomial.coe_mul, show f * r * f = x from hr]
  · rintro y ⟨s, rfl⟩
    exact coe_commute_corner (fun g => hcomm (f * g * f) ⟨g, rfl⟩) s

/-- **The sharp reduction of `MP_12 P_144`.**  For a compressible `R` and an idempotent
`f ∈ R[X]`, every element of `Z(f R[X] f)` is `f · z` for a **central power series**
`z ∈ Z(R)⟦X⟧`.  Compressibility of `R[X]` at `f` is therefore exactly the assertion that such a
`z` can always be taken to be a *polynomial*. -/
theorem exists_center_powerSeries_of_mem_cornerCenter (h : P_144 R) {f : R[X]}
    (hf : IsIdempotentElem f) {x : R[X]} (hx : x ∈ cornerCenter f) :
    ∃ z : R⟦X⟧, z ∈ Set.center R⟦X⟧ ∧ (x : R⟦X⟧) = (f : R⟦X⟧) * z := by
  have hf' : IsIdempotentElem (f : R⟦X⟧) := by
    change (f : R⟦X⟧) * (f : R⟦X⟧) = (f : R⟦X⟧)
    rw [← Polynomial.coe_mul, hf.eq]
  have hps : P_144 R⟦X⟧ := MP_14_P_144 h
  have hmem : (x : R⟦X⟧) ∈ centerCorner (f : R⟦X⟧) := by
    rw [← hps _ hf']; exact coe_mem_cornerCenter hx
  obtain ⟨z, hz, hzx⟩ := hmem
  exact ⟨z, hz, by rw [← hzx]; exact idem_mul_center_mul hf' hz⟩

/-- **Every coefficient of an idempotent of `R[X]` is killed by anything central that kills its
constant coefficient.**  Equivalently: all coefficients of `f` lie in the two-sided ideal
`R·f₀·R` generated by the constant coefficient (which is what the strong induction below proves,
without ever forming the quotient — in `R⧸R f₀ R` the image of `f` is an idempotent with zero
constant term, hence `0` by idempotent-pinning).

Consequence: once `f.coeff 0 * z_n = 0` holds for all large `n`, the *whole* tail of `z` is
annihilated by `f`, so `f * z` differs from `f * (a polynomial)` by nothing at all.  This is the
last step of `MP_12_P_144`. -/
theorem coeff_mul_center_eq_zero {f : R[X]} (hf : IsIdempotentElem f) {z : R}
    (hz : z ∈ Set.center R) (h0 : f.coeff 0 * z = 0) : ∀ i, f.coeff i * z = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hcoeff := congrArg (fun p : R[X] => p.coeff i) hf.eq
    simp only [Polynomial.coeff_mul] at hcoeff
    have hsum : (∑ p ∈ Finset.antidiagonal i, f.coeff p.1 * f.coeff p.2) * z = f.coeff i * z := by
      rw [hcoeff]
    rw [← hsum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h1 : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 < i
    · have hih := ih p.1 hp1
      have hcomm : f.coeff p.2 * z = z * f.coeff p.2 := Semigroup.mem_center_iff.mp hz _
      calc f.coeff p.1 * f.coeff p.2 * z
          = f.coeff p.1 * (f.coeff p.2 * z) := by rw [mul_assoc]
        _ = f.coeff p.1 * z * f.coeff p.2 := by rw [hcomm, mul_assoc]
        _ = 0 := by rw [hih, zero_mul]
    · have hp2 : p.2 = 0 := by omega
      have hp1' : p.1 = i := by omega
      rw [hp2, hp1', mul_assoc, h0, mul_zero]

end Density

/-- **The reduction of `MP_12 P_144`.**  `exists_center_powerSeries_of_mem_cornerCenter`
turns compressibility of `R[X]` into the question of whether the *power-series* witness `z`
produced by the (true) `MP_14` argument can be replaced by a **polynomial** one; that holds in
every ring (`polynomialWitness_of_isIdempotentElem`). -/
theorem MP_12_P_144_of_polynomialWitness
    (H : ∀ (S : Type u) [Ring S] (f : Polynomial S), IsIdempotentElem f →
      ∀ z : PowerSeries S, z ∈ Set.center (PowerSeries S) → ∀ x : Polynomial S,
        (x : PowerSeries S) = (f : PowerSeries S) * z →
        ∃ z' : Polynomial S, z' ∈ Set.center (Polynomial S) ∧ x = f * z' * f) :
    MP_12.{u} P_144 := by
  dsimp [MP_12, P_144, RingProperty.left]
  intro R _ h f hf
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter hf)
  intro x hx
  obtain ⟨z, hz, hzx⟩ := exists_center_powerSeries_of_mem_cornerCenter h hf hx
  obtain ⟨z', hz', hx'⟩ := H R f hf z hz x hzx
  exact ⟨z', hz', hx'.symm⟩

/-- **`MP_12` holds at every constant idempotent of `R[X]`**, directly and coefficientwise
(`MP_12_P_144` covers all idempotents). -/
theorem cornerCenter_C_eq_centerCorner_C_of_P_144 {R : Type u} [Ring R] (h : P_144 R)
    (c : R) (hc : IsIdempotentElem c) :
    cornerCenter (Polynomial.C c : Polynomial R) = centerCorner (Polynomial.C c) :=
  PolynomialCompressible.compressible_C (h c hc)

/-- **The polynomial witness exists (any ring).**  If `f ∈ S[X]` is idempotent, `z ∈ Z(S⟦X⟧)`
and `f·z` is a polynomial `x`, then `x = f·p·f` for a *central polynomial* `p`, namely a
truncation of `z`.

The set `J` of polynomials `p` with `p·z ∈ S[X]` is a two-sided ideal (as `z` is central) and
contains `f`, hence contains `C (f 0)` by Lemma A (`C_coeff_zero_mem_span`).  So `f(0)·z_n = 0`
for `n ≫ 0`, `coeff_mul_center_eq_zero` upgrades this to `f_i·z_n = 0` for all `i`, and `f`
kills the tail `z - trunc z`. -/
theorem polynomialWitness_of_isIdempotentElem {S : Type u} [Ring S] (f : Polynomial S)
    (hf : IsIdempotentElem f) (z : PowerSeries S) (hz : z ∈ Set.center (PowerSeries S))
    (x : Polynomial S) (hx : (x : PowerSeries S) = (f : PowerSeries S) * z) :
    ∃ z' : Polynomial S, z' ∈ Set.center (Polynomial S) ∧ x = f * z' * f := by
  have hz' := Semigroup.mem_center_iff.mp hz
  let J : TwoSidedIdeal (Polynomial S) :=
    TwoSidedIdeal.mk' {p | ∃ q : Polynomial S, (p : PowerSeries S) * z = q}
      ⟨0, by simp⟩
      (by
        rintro p p' ⟨q, hq⟩ ⟨q', hq'⟩
        exact ⟨q + q', by rw [Polynomial.coe_add, add_mul, hq, hq', Polynomial.coe_add]⟩)
      (by
        rintro p ⟨q, hq⟩
        refine ⟨-q, ?_⟩
        change Polynomial.coeToPowerSeries.ringHom (-p) * z
          = Polynomial.coeToPowerSeries.ringHom (-q)
        rw [map_neg, map_neg, neg_mul]
        exact congrArg Neg.neg hq)
      (by
        rintro a p ⟨q, hq⟩
        exact ⟨a * q, by rw [Polynomial.coe_mul, mul_assoc, hq, Polynomial.coe_mul]⟩)
      (by
        rintro p b ⟨q, hq⟩
        exact ⟨q * b, by
          rw [Polynomial.coe_mul, mul_assoc, hz', ← mul_assoc, hq, Polynomial.coe_mul]⟩)
  have hJ : ∀ p, p ∈ J ↔ ∃ q : Polynomial S, (p : PowerSeries S) * z = q :=
    fun p => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ p
  have hfJ : f ∈ J := (hJ f).mpr ⟨x, hx.symm⟩
  obtain ⟨q, hq⟩ := (hJ _).mp <|
    (TwoSidedIdeal.span_le.mpr (by simpa using hfJ))
      (PolynomialIdempotentIdeal.C_coeff_zero_mem_span hf)
  have htail : ∀ n, q.natDegree < n → f.coeff 0 * PowerSeries.coeff n z = 0 := by
    intro n hn
    have := congrArg (PowerSeries.coeff n) hq
    rwa [Polynomial.coe_C, PowerSeries.coeff_C_mul, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt hn] at this
  have hzc := PowerSeriesCompressible.mem_center_powerSeries_iff.mp hz
  set p : Polynomial S := PowerSeries.trunc (q.natDegree + 1) z with hp
  have hpc : p ∈ Set.center (Polynomial S) :=
    PolynomialCompressible.mem_center_polynomial_iff.mpr fun n => by
      rw [hp, PowerSeries.coeff_trunc]
      split_ifs
      · exact hzc n
      · exact Set.zero_mem_center
  have hfδ : (f : PowerSeries S) * (z - p) = 0 := by
    ext n
    rw [PowerSeries.coeff_mul, map_zero]
    refine Finset.sum_eq_zero fun ij _ => ?_
    rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_coe, hp, PowerSeries.coeff_trunc]
    split_ifs with h
    · rw [sub_self, mul_zero]
    · rw [sub_zero]
      exact coeff_mul_center_eq_zero hf (hzc _) (htail _ (by omega)) _
  have hxp : x = f * p := by
    apply Polynomial.coe_inj.mp
    rw [mul_sub, sub_eq_zero] at hfδ
    rw [hx, Polynomial.coe_mul, hfδ]
  refine ⟨p, hpc, ?_⟩
  rw [mul_assoc, ← Semigroup.mem_center_iff.mp hpc f, ← mul_assoc, hf.eq, hxp]

/-- **`MP_12` for `PROP_000144` (compressible): TRUE.**  DART-unrecorded (`METAPROP_000012` has
no record for `PROP_000144`).  If `R` is compressible then so is `R[X]`.

For an idempotent `f ∈ R[X]` and `x ∈ Z(f R[X] f)`, density of `R[X]` in `R⟦X⟧` together with
`MP_14_P_144` gives `x = f·z` with `z ∈ Z(R⟦X⟧) = Z(R)⟦X⟧`
(`exists_center_powerSeries_of_mem_cornerCenter`; the only use of compressibility).  The
polynomial witness then exists in any ring (`polynomialWitness_of_isIdempotentElem`), the key
input being Lemma A: `f(0) ∈ R[X]·f·R[X]` for every idempotent `f`
(`PolynomialIdempotentIdeal.C_coeff_zero_mem_span`). -/
@[dart_metaproperty]
theorem MP_12_P_144 : MP_12.{u} P_144 :=
  MP_12_P_144_of_polynomialWitness fun _ _ f hf z hz x hx =>
    polynomialWitness_of_isIdempotentElem f hf z hz x hx

end DartLean
