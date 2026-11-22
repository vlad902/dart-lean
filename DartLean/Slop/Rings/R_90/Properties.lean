module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Injectivity.PIRSimpleInjective
public import DartLean.Slop.Rings.R_90.Elements
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Excellence.FieldExcellentP136
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.Excellence.NotJ2Constructions
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.Rings.R_90.Subsets

@[expose] public section

/-! # `R_90`: ring-property facts

Proofs of `P_m` facts about `R_90` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

noncomputable instance R_90_algebraRat : Algebra ℚ R_90 :=
  inferInstanceAs (Algebra ℚ (MvPolynomial (Fin 2) ℚ ⧸ I_90))

instance R_90_finiteType : Algebra.FiniteType ℚ R_90 :=
  inferInstanceAs (Algebra.FiniteType ℚ (MvPolynomial (Fin 2) ℚ ⧸ I_90))

end


section

/-! ### `RING_000090 = ℚ[x, y]/(x², xy)` lacks stable range 1 (`PROP_000027`)

The retraction `toPoly_90 : R_90 ↠ ℚ[y]` (`x ↦ 0`) sends the unimodular pair `(y, 1 - y²)`
(witnessed by `x := y`) to `(X, 1 - X²)`, and `X + s(1 - X²)` is never a unit of `ℚ[X]`
(`RING_000007` lacks stable range 1). -/

/-- `PROP_000027` (stable range 1) fails for `RING_000090`. -/
@[dart_ring_property]
theorem not_P_27_R_90 : ¬ P_27 R_90 := by
  refine StableRangeRefute.not_isStableRange1_of_hom toPoly_90 y_90 (1 - y_90 ^ 2) y_90
    (by ring) fun s => ?_
  rw [map_sub, map_one, map_pow, toPoly_90_y_90]
  exact StableRangeRefute.not_isUnit_X_add_mul_one_sub_X_sq s

end

section

/-- The socle of `ℚ[x, y]/(x², xy)` is `(x) = ℚ·x`, a one-dimensional `ℚ`-space and hence a
minimal ideal: `R_90` has simple left socle. -/
@[dart_ring_property]
theorem P_98_left_R_90 : P_98.left R_90 := by
  dsimp [P_98, RingProperty.left]
  rw [isSimpleModule_iff_isAtom, R_90_socle_eq]
  exact isAtom_span_x_90

/-- `R_90` has simple right socle, transported from `P_98_left_R_90` by commutativity. -/
@[dart_ring_property]
theorem P_98_right_R_90 : P_98.right R_90 :=
  have hcomm : IsMulCommutative R_90 := P_1_R_90
  RingProperty.right_of_isMulCommutative hcomm P_98_left_R_90

end

section

/-! ### `RING_000090 = ℚ[x, y]/(x², xy)` is not simple-injective (`PROP_000107`, **lacks**)

`l(y) = ann(y) = (x) ⊆ ann(x) = l(x)`, and `(x)` is a minimal ideal, so the map `r y ↦ r x`
(`PIRSimpleInjective.exists_linearMap_span_singleton`) has simple image.  An extension to `R_90`
would give `c` with `x = y c`; applying `toPoly_90` forces `c ∈ (x)`, so `y c = 0 ≠ x`.
The ring is commutative, so the right-handed statement transports from the left one. -/

@[dart_ring_property]
theorem not_P_107_left_R_90 : ¬ P_107.left R_90 := by
  intro h
  have hel := PIRSimpleInjective.elemSI_of_P_107 h
  obtain ⟨c, hc⟩ := hel y_90 x_90 isAtom_span_x_90 (fun z hz => by
    have h1 : toPoly_90 z = 0 := by
      have h2 := congrArg toPoly_90 hz
      rw [map_mul, toPoly_90_y_90, map_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_right Polynomial.X_ne_zero
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp (mem_span_x_90_iff.mpr h1)
    rw [mul_assoc, x_90_sq, mul_zero])
  have h1 : toPoly_90 c = 0 := by
    have h2 := congrArg toPoly_90 hc
    rw [toPoly_90_x_90, map_mul, toPoly_90_y_90] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left Polynomial.X_ne_zero
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp (mem_span_x_90_iff.mpr h1)
  apply x_90_ne_zero
  rw [hc, ← mul_assoc, mul_comm y_90 s, mul_assoc, mul_comm y_90 x_90, x_90_mul_y_90, mul_zero]

@[dart_ring_property]
theorem not_P_107_right_R_90 : ¬ P_107.right R_90 := fun h =>
  not_P_107_left_R_90
    ((RingProperty.left_iff_right_of_isMulCommutative (P := P_107) (R := R_90) inferInstance).mpr h)

end

section

/-- `ℚ[x, y]/(x², xy)` is a Jacobson ring: a quotient of the finitely generated `ℚ`-algebra
`ℚ[x, y]`. -/
@[dart_ring_property]
theorem P_125_R_90 : P_125 R_90 := by
  dsimp [P_125, R_90]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  infer_instance

end

section

/-- `ℚ[x, y]/(x², xy)` is excellent: a finitely generated algebra over a field
(`P_136_of_finiteType_field`). -/
@[dart_ring_property]
theorem P_136_R_90 : P_136 R_90 :=
  P_136_of_finiteType_field R_90 R_90_finiteType

end

section

/-! ### `RING_000090 = ℚ[x, y]/(x², xy)` is J-0 (`PROP_000142`)

The basic open set `D(y)` lies in the regular locus.  At a prime `P ∌ y`, the kernel `(x)` of
`toPoly_90 : R_90 ↠ ℚ[y]` dies in `R_P`, since `y · x = 0` with `y ∉ P`; so `R_P ≅ ℚ[y]_Q` for the
prime `Q = toPoly_90(P)`, which is regular because `ℚ[y]` is a Dedekind domain
(`NotJ2.isRegularLocalRing_comap_of_surjective`).  `D(y)` is nonempty: the prime `(x)`
(`R_90/(x) ≅ ℚ[y]`) does not contain `y`. -/

namespace R_90

theorem ker_le_of_y_notMem (P : Ideal R_90) [P.IsPrime] (hy : y_90 ∉ P) :
    RingHom.ker toPoly_90 ≤ RingHom.ker (algebraMap R_90 (Localization.AtPrime P)) := by
  intro z hz
  rw [ker_toPoly_90_eq] at hz
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff P.primeCompl]
  exact ⟨⟨y_90, hy⟩, by
    change y_90 * (s * x_90) = 0
    rw [mul_left_comm, mul_comm y_90, x_90_mul_y_90, mul_zero]⟩

theorem mem_regularLocus (P : PrimeSpectrum R_90) (hy : y_90 ∉ P.asIdeal) :
    P ∈ regularLocus R_90 := by
  change IsRegularLocalRing (Localization.AtPrime P.asIdeal)
  have hkerP : RingHom.ker toPoly_90 ≤ P.asIdeal := by
    rw [ker_toPoly_90_eq, Ideal.span_le, Set.singleton_subset_iff]
    have : x_90 * x_90 ∈ P.asIdeal := by rw [x_90_sq]; exact P.asIdeal.zero_mem
    exact P.isPrime.mem_of_pow_mem 2 (by rwa [pow_two])
  have hQ : (P.asIdeal.map toPoly_90).IsPrime :=
    Ideal.map_isPrime_of_surjective toPoly_90_surjective hkerP
  have hcomap : (P.asIdeal.map toPoly_90).comap toPoly_90 = P.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ toPoly_90_surjective]
    exact sup_eq_left.mpr (by
      intro z hz
      exact hkerP (by simpa using hz))
  exact NotJ2.isRegularLocalRing_comap_of_surjective toPoly_90 toPoly_90_surjective
    (P.asIdeal.map toPoly_90) P.asIdeal hcomap (ker_le_of_y_notMem P.asIdeal hy)

theorem span_x_isPrime : (Ideal.span {x_90}).IsPrime := by
  rw [← ker_toPoly_90_eq]
  exact RingHom.ker_isPrime toPoly_90

end R_90

open R_90 in
/-- **`RING_000090` is J-0**: `D(y)` is a nonempty open subset of the regular locus. -/
@[dart_ring_property]
theorem P_142_R_90 : P_142 R_90 := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  change ∃ U : Set (PrimeSpectrum R_90), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R_90
  refine ⟨PrimeSpectrum.basicOpen y_90, PrimeSpectrum.isOpen_basicOpen, ?_, ?_⟩
  · refine ⟨⟨Ideal.span {x_90}, span_x_isPrime⟩, ?_⟩
    change y_90 ∉ Ideal.span {x_90}
    rw [mem_span_x_90_iff, toPoly_90_y_90]
    exact Polynomial.X_ne_zero
  · intro P hP
    exact mem_regularLocus P hP

end

section

/-- `ℚ[x, y]/(x², xy)` is countable, being a quotient of the countable ring `ℚ[x, y]`. -/
@[dart_ring_property]
theorem P_149_R_90 : P_149 R_90 := by
  dsimp [P_149]
  exact R_90_countable

end

end DartLean
