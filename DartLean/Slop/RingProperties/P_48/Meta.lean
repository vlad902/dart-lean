module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.Regular.MatrixSemipotent
public import DartLean.Slop.Matrix.Morita
public import Mathlib.Algebra.Group.Pi.Units
public import DartLean.Slop.PowerSeries.PowerSeriesRegular

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_48` (`I_0` / semipotent rings)

DART records `PROP_000048` as having `METAPROP_000005` (arbitrary products, `MP_6`, hence `MP_5`
via the generic bridge), `METAPROP_000007` (**any**-idempotent corner `eRe`, `MP_7`, hence `MP_8`
via the generic bridge) — both citing Nicholson, *I-rings*, Trans. AMS **207** (1975), Corollary
1.7. Both are proved directly below, matching DART's own strength (unlike the usual pattern where
only the full-idempotent `MP_8` is recorded and `MP_7` turns out to be a free upgrade, here DART
*already* records the stronger `MP_7` itself).

**`MP_1_P_48` and `MP_2_P_48` are DART-*unrecorded* bonus facts.** DART's `metaproperties.yaml`
has *no* entry for `PROP_000048` under `METAPROP_000001` (Morita invariance) or `METAPROP_000002`
(matrix rings) — neither `true` nor `false` — so these two do not correspond to any
`has_metaproperty: true` record and should not be counted against DART's denominator.
They are formalized here anyway because both are true (semipotence is
Morita invariant, Nicholson, *Lifting idempotents and exchange rings*, Trans. AMS **229** (1977))
and essentially free given `DartLean/Slop/Regular/MatrixSemipotent.lean` plus the `MP_1_of_MP_2_and_MP_8`
bridge in `DartLean/Slop/Matrix/Morita.lean`. Worth reporting upstream as a gap in DART's own data. -/

/-- **Arbitrary products.** `Ring.jacobson (∀ i, R i) = ∀ i, Ring.jacobson (R i)`, pointwise:
`x ∈ J(∏ R i)` iff `1 + y * x * z` is a unit for every `y z : ∏ R i`
(`mem_jacobson_iff_isUnit`), and a family of elements of a product is a unit of the product iff
each coordinate is a unit (`Pi.isUnit_iff`) — so the two-sided-unit characterisation of `J(·)`
transfers to the product coordinatewise in *both* directions, for an arbitrary (even infinite)
index type. This is the ingredient `MP_6_P_48` needs that `MP_6_P_6`'s ad hoc `comap`-along-`eval`
argument only gave in one direction. -/
theorem mem_jacobson_pi_iff {ι : Type u} (R : ι → Type u) [∀ i, Ring (R i)] (x : ∀ i, R i) :
    x ∈ Ring.jacobson (∀ i, R i) ↔ ∀ i, x i ∈ Ring.jacobson (R i) := by
  classical
  simp_rw [mem_jacobson_iff_isUnit]
  constructor
  · intro h i y z
    have hu := h (Function.update (0 : ∀ j, R j) i y) (Function.update (0 : ∀ j, R j) i z)
    have := (Pi.isUnit_iff.mp hu) i
    simpa using this
  · intro h Y Z
    rw [Pi.isUnit_iff]
    intro i
    simpa using h i (Y i) (Z i)

/-- **Arbitrary products.** Given `x` in an ideal `I` of `∀ i, R i` not contained in the Jacobson
radical, `mem_jacobson_pi_iff` finds a coordinate `i₀` where `x i₀ ∉ J(R i₀)`; semipotence of
`R i₀` applied to `Ideal.span {x i₀}` produces a nonzero idempotent `g = r₀ * x i₀`, and
`Pi.single i₀ r₀ * x = Pi.single i₀ g ∈ I` is then a nonzero idempotent of the product (idempotent
and nonzero check coordinatewise, trivial off `i₀`). -/
@[dart_metaproperty]
theorem MP_6_P_48 : MP_6 P_48 := by
  dsimp [MP_6, P_48, RingProperty.left]
  intro ι _ R _ hR I hI
  classical
  obtain ⟨x, hxI, hxJ⟩ : ∃ x ∈ I, x ∉ Ring.jacobson (∀ i, R i) := by
    by_contra hc; push Not at hc; exact hI hc
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ∉ Ring.jacobson (R i) := by
    by_contra hc; push Not at hc; exact hxJ ((mem_jacobson_pi_iff R x).mpr hc)
  have hspan : ¬ Ideal.span ({x i₀} : Set (R i₀)) ≤ Ring.jacobson (R i₀) := fun hle =>
    hi₀ (hle (Ideal.mem_span_singleton_self (x i₀)))
  obtain ⟨g, hgspan, hgg, hg0⟩ := hR i₀ (Ideal.span {x i₀}) hspan
  obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton'.mp hgspan
  refine ⟨Pi.single i₀ g, ?_, ?_, ?_⟩
  · have heq : Pi.single i₀ r₀ * x = Pi.single i₀ g := by
      funext j
      by_cases hj : j = i₀
      · subst hj; simpa using hr₀
      · simp [Pi.single_eq_of_ne hj]
    rw [← heq]
    exact I.mul_mem_left _ hxI
  · funext j
    by_cases hj : j = i₀
    · subst hj; simpa using hgg.eq
    · simp [Pi.single_eq_of_ne hj]
  · intro hcon
    have hval := congrFun hcon i₀
    simp only [Pi.single_eq_same, Pi.zero_apply] at hval
    exact hg0 hval

@[dart_metaproperty]
theorem MP_5_P_48 : MP_5 P_48 := MP_5_of_MP_6 MP_6_P_48

/-- **The corner `eRe` for an arbitrary idempotent, matching DART's own strength.** Given
`K ⊄ J(eRe)` pick `q ∈ K` with `q.1 ∉ J(R)` (`mem_corner_jacobson_iff`). Semipotence of `R` applied
to `Ideal.span {q.1}` gives a nonzero idempotent `g = r * q.1` with `g * e = g` (since `q.1 * e =
q.1`). The unconditional identity `g * (e * g) = (g * e) * g = g * g = g` rules out `e * g = 0`
(else `g = 0`), and `e * g * e = e * g` (again from `g * e = g`) is then a nonzero idempotent —
one computes `(e * g * e)^2 = e * (g * e) * (g * e) = e * g * g = e * g = e * g * e`. Finally
`proj he g ∈ K` by `Corner.proj_mem_of_mem_toIdeal`, since `g ∈ toIdeal he K` (a left multiple of
`q.1 ∈ toIdeal he K`). -/
@[dart_metaproperty]
theorem MP_7_P_48 : MP_7 P_48 := by
  dsimp [MP_7, P_48, RingProperty.left]
  intro R _ e idem h K hK
  obtain ⟨q, hqK, hqJ⟩ : ∃ q ∈ K, q ∉ Ring.jacobson idem.Corner := by
    by_contra hc; push Not at hc; exact hK hc
  have haJ : q.val ∉ Ring.jacobson R := fun hcon => hqJ (mem_corner_jacobson_iff idem |>.mpr hcon)
  have hspan : ¬ Ideal.span ({q.val} : Set R) ≤ Ring.jacobson R := fun hle =>
    haJ (hle (Ideal.mem_span_singleton_self q.val))
  obtain ⟨g, hgspan, hgg, hg0⟩ := h (Ideal.span {q.val}) hspan
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hgspan
  have hge : g * e = g := by rw [← hr, mul_assoc, Corner.val_mul idem q]
  have hkey : g * (e * g) = g := by
    calc g * (e * g) = g * e * g := by rw [mul_assoc]
      _ = g * g := by rw [hge]
      _ = g := hgg
  have hegne : e * g ≠ 0 := by
    intro hcon
    rw [hcon, mul_zero] at hkey
    exact hg0 hkey.symm
  have hproj_eq : e * g * e = e * g := by rw [mul_assoc, hge]
  have hidem : (e * g * e) * (e * g * e) = e * g * e := by
    rw [hproj_eq, mul_assoc e g (e * g), ← mul_assoc g e g, hge, hgg]
  have hgmem : g ∈ Corner.toIdeal idem K := by
    rw [← hr]
    exact Ideal.mul_mem_left _ r (Corner.val_mem_toIdeal idem K hqK)
  have hprojmem := Corner.proj_mem_of_mem_toIdeal idem K hgmem 1
  rw [one_mul] at hprojmem
  refine ⟨Corner.proj idem g, hprojmem, ?_, ?_⟩
  · exact Subtype.ext hidem
  · intro hcon
    have hval : (Corner.proj idem g).val = 0 := congrArg Subtype.val hcon
    exact hegne (hproj_eq ▸ hval)

@[dart_metaproperty]
theorem MP_8_P_48 : MP_8 P_48 := MP_8_of_MP_7 MP_7_P_48

/-- **Matrix rings** (`MP_2`), *not recorded by DART* — see the module docstring.

`P_48`'s predicate is literally the right-hand side of `isSemipotentRing_iff`, so this is a direct
application of `isSemipotentRing_matrix` (`DartLean/Slop/Regular/MatrixSemipotent.lean`): if some entry of
`X` escapes `J(R)` — which `J(Mₙ(R)) = Mₙ(J(R))` guarantees for `X ∉ J(Mₙ(R))` — a nonzero
idempotent `f = c · X i j` of `R` inflates to the row-supported idempotent
`single j i (f * c) * X` of `Mₙ(R)`. -/
@[dart_metaproperty]
theorem MP_2_P_48 : MP_2 P_48 := by
  dsimp [MP_2, P_48, RingProperty.left]
  intro R _ n _ hR
  exact isSemipotentRing_iff.mp (isSemipotentRing_matrix (isSemipotentRing_iff.mpr hR))

/-- **Morita invariance** (`MP_1`), *not recorded by DART* — see the module docstring.

Free from `MP_2_P_48` and `MP_8_P_48` via the generic `MP_1_of_MP_2_and_MP_8` bridge
(`DartLean/Slop/Matrix/Morita.lean`): a ring Morita equivalent to `R` is isomorphic to a *full* corner of
some `Mₙ(R)`. -/
@[dart_metaproperty]
theorem MP_1_P_48 : MP_1 P_48 := MP_1_of_MP_2_and_MP_8 MP_2_P_48 MP_8_P_48

/-! ### Power series rings (`MP_14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000048`).

`P_48` (an `I₀`-ring: every left ideal not inside `J(R)` contains a nonzero idempotent) is a
"modulo the radical" condition, and `R⟦X⟧` reproduces `R`'s picture there exactly:
`f ∈ J(R⟦X⟧) ↔ constantCoeff f ∈ J(R)` (`mem_jacobson_powerSeries_iff`).

Given a left ideal `I` of `R⟦X⟧` with `I ⊄ J(R⟦X⟧)`, pick `g ∈ I` with `g₀ := constantCoeff g ∉
J(R)`.  Then `R g₀ ⊄ J(R)`, so `R` supplies a nonzero idempotent `e = c g₀`.  The series
`y := C c * g` lies in `I` and has `constantCoeff y = e`, and

  `u := y + C (1 - e)`

has constant coefficient `1`, hence is a **unit** of `R⟦X⟧`.  Orthogonality `e(1-e) = 0` gives
`(C e) u = (C e) y`, so the conjugate `q := u⁻¹ (C e) u = u⁻¹ ((C e) y)` is simultaneously an
idempotent (a unit conjugate of `C e`) and an element of the left ideal `I`; its constant
coefficient is `e ≠ 0`, so `q ≠ 0`.

The same "conjugate the constant idempotent into the ideal" trick as in `MP_14_P_47`, and the
power-series mirror of the `P_144` conjugation trick recorded in the `MP_12`/`MP_14` toolkit.
Contrast `MP_12 P_48`, DART-recorded **false**. -/

open PowerSeries in
/-- **Power series rings over an `I₀`-ring are `I₀`-rings.** -/
@[dart_metaproperty]
theorem MP_14_P_48 : MP_14 P_48 := by
  dsimp [MP_14, P_48, RingProperty.left]
  intro R _ hR I hI
  obtain ⟨g, hgI, hgJ⟩ : ∃ g ∈ I, g ∉ Ring.jacobson R⟦X⟧ := by
    by_contra hc
    push Not at hc
    exact hI hc
  have hg0 : constantCoeff g ∉ Ring.jacobson R := fun h =>
    hgJ (mem_jacobson_powerSeries_iff.mpr h)
  have hspan : ¬ (Ideal.span {constantCoeff g} : Ideal R) ≤ Ring.jacobson R := fun h =>
    hg0 (h (Ideal.subset_span rfl))
  obtain ⟨e, heI, he, hene⟩ := hR (Ideal.span {constantCoeff g}) hspan
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp heI
  have hy : constantCoeff (C c * g) = e := by
    rw [map_mul, constantCoeff_C, ← smul_eq_mul, hc]
  obtain ⟨u, hu_def⟩ : ∃ u : R⟦X⟧, u = C c * g + C (1 - e) := ⟨_, rfl⟩
  have huc : constantCoeff u = 1 := by
    rw [hu_def, map_add, hy, constantCoeff_C]; abel
  obtain ⟨w, hw⟩ := isUnit_powerSeries_of_constantCoeff (f := u) (by rw [huc]; exact isUnit_one)
  have hkey : (C e : R⟦X⟧) * u = C e * (C c * g) := by
    rw [hu_def, mul_add, ← map_mul, mul_sub, mul_one, he, sub_self, map_zero, add_zero]
  have hwc : constantCoeff (↑w : R⟦X⟧) = 1 := by rw [hw]; exact huc
  have hwic : constantCoeff (↑w⁻¹ : R⟦X⟧) = 1 := by
    have h1 := congrArg (constantCoeff (R := R)) w.inv_mul
    rw [map_mul, hwc, mul_one, map_one] at h1
    exact h1
  obtain ⟨q, hq_def⟩ : ∃ q : R⟦X⟧, q = (↑w⁻¹ : R⟦X⟧) * C e * (↑w : R⟦X⟧) := ⟨_, rfl⟩
  have hq_alt : q = (↑w⁻¹ : R⟦X⟧) * (C e * (C c * g)) := by
    rw [hq_def, mul_assoc, hw, hkey]
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [hq_alt]
    exact I.mul_mem_left _ (I.mul_mem_left _ (I.mul_mem_left _ hgI))
  · unfold IsIdempotentElem
    rw [hq_def]
    calc (↑w⁻¹ : R⟦X⟧) * C e * ↑w * ((↑w⁻¹ : R⟦X⟧) * C e * ↑w)
        = (↑w⁻¹ : R⟦X⟧) * C e * ((↑w : R⟦X⟧) * (↑w⁻¹ : R⟦X⟧)) * C e * ↑w := by
          simp only [mul_assoc]
      _ = (↑w⁻¹ : R⟦X⟧) * C e * ↑w := by
          rw [w.mul_inv, mul_one, mul_assoc (↑w⁻¹ : R⟦X⟧), ← map_mul, he]
  · intro h0
    rw [hq_def] at h0
    apply hene
    have h1 := congrArg (constantCoeff (R := R)) h0
    rw [map_mul, map_mul, hwc, hwic, one_mul, mul_one, constantCoeff_C, map_zero] at h1
    exact h1

end DartLean
