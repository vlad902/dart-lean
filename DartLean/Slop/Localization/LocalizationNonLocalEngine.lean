module

public import DartLean.Slop.Radicals.TopSimpleRefutations
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.Completion.MvPowerSeriesComplete
public import DartLean.Slop.CommutativeAlgebra.CompleteLocalDVR
public import DartLean.Slop.CommutativeAlgebra.NormalAscent
public import DartLean.Slop.Framework.LocalFamilyProducts
public import DartLean.Slop.RingTheorems.T_326
public import DartLean.Slop.RingTheorems.T_536
public import DartLean.Slop.RingTheorems.T_529
public import DartLean.Slop.RingTheorems.T_100009
public import DartLean.Slop.RingTheorems.T_506
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.RingTheorems.T_101
public import DartLean.Slop.RingTheorems.T_134
public import DartLean.Slop.RingTheorems.T_133
public import DartLean.Slop.RingTheorems.T_521
public import DartLean.Slop.Matrix.CornerZero

@[expose] public section

universe u

namespace DartLean

namespace LocNonLocal

open PowerSeries

/-- If a ring hom `g : R → P` to a nontrivial ring inverts `M` and kills `x`, then `x / y` is not a
unit of `M⁻¹R`. -/
theorem not_isUnit_mk'_of_map {R T P : Type*} [CommRing R] [CommRing T] [Algebra R T]
    {M : Submonoid R} [IsLocalization M T] [CommRing P] [Nontrivial P] (g : R →+* P)
    (hg : ∀ y : M, IsUnit (g y)) {x : R} (hx : g x = 0) (y : M) :
    ¬ IsUnit (IsLocalization.mk' T x y) := by
  intro hu
  have h := hu.map (IsLocalization.lift (S := T) hg)
  rw [IsLocalization.lift_mk', hx, zero_mul] at h
  exact not_isUnit_zero h

/-- `k⟦x⟧⟦y⟧` for `k = ULift ℚ`. -/
abbrev NLBase : Type u := PowerSeries PiDomainObstruction.QPowerSeries.{u}

/-- `s = x + y ∈ k⟦x⟧⟦y⟧`. -/
noncomputable def nlS : NLBase.{u} := C X + X

theorem constantCoeff_nlS : constantCoeff nlS.{u} = X := by
  simp [nlS]

theorem nlS_ne_zero : nlS.{u} ≠ 0 := fun h => by
  have := constantCoeff_nlS.{u}
  rw [h, map_zero] at this
  exact X_ne_zero this.symm

/-- `T = k⟦x⟧⟦y⟧[1/(x+y)]`: a domain that is not local. -/
abbrev NLWitness : Type u := Localization.Away nlS.{u}

instance : IsDomain NLWitness.{u} :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nlS_ne_zero)

/-- `x / (x + y)`. -/
noncomputable def nlA : NLWitness.{u} :=
  IsLocalization.mk' NLWitness (C X : NLBase.{u}) ⟨nlS, Submonoid.mem_powers _⟩

/-- `y / (x + y)`. -/
noncomputable def nlB : NLWitness.{u} :=
  IsLocalization.mk' NLWitness (X : NLBase.{u}) ⟨nlS, Submonoid.mem_powers _⟩

theorem nlA_add_nlB : nlA.{u} + nlB.{u} = 1 := by
  have hu := IsLocalization.map_units NLWitness.{u}
    (⟨nlS, Submonoid.mem_powers _⟩ : Submonoid.powers nlS.{u})
  apply hu.mul_left_injective
  beta_reduce
  rw [add_mul, one_mul, nlA, nlB, IsLocalization.mk'_spec, IsLocalization.mk'_spec, ← map_add]
  rfl

theorem isUnit_of_mem_powers {R P : Type*} [CommRing R] [CommRing P] (g : R →+* P) {s : R}
    (hs : IsUnit (g s)) (y : Submonoid.powers s) : IsUnit (g y) := by
  obtain ⟨n, hn⟩ := y.property
  rw [← hn, map_pow]
  exact hs.pow n

/-- `y ↦ 0`: `k⟦x⟧⟦y⟧ → k((x))`. -/
noncomputable def psi1 : NLBase.{u} →+* FractionRing PiDomainObstruction.QPowerSeries.{u} :=
  (algebraMap _ _).comp constantCoeff

/-- `x ↦ 0`: `k⟦x⟧⟦y⟧ → k((y))`. -/
noncomputable def psi2 : NLBase.{u} →+* FractionRing (PowerSeries (ULift.{u} ℚ)) :=
  (algebraMap _ _).comp (PowerSeries.map constantCoeff)

theorem not_isUnit_nlB : ¬ IsUnit nlB.{u} := by
  refine not_isUnit_mk'_of_map psi1 (isUnit_of_mem_powers _ ?_) ?_ _
  · rw [isUnit_iff_ne_zero, psi1, RingHom.comp_apply, constantCoeff_nlS, Ne,
      IsFractionRing.to_map_eq_zero_iff]
    exact X_ne_zero
  · simp [psi1]

theorem not_isUnit_nlA : ¬ IsUnit nlA.{u} := by
  refine not_isUnit_mk'_of_map psi2 (isUnit_of_mem_powers _ ?_) ?_ _
  · rw [isUnit_iff_ne_zero, psi2, RingHom.comp_apply, Ne, IsFractionRing.to_map_eq_zero_iff]
    simp [nlS, X_ne_zero]
  · simp [psi2]

theorem not_isLocalRing_nlWitness : ¬ IsLocalRing NLWitness.{u} :=
  TopSimple.not_isLocalRing_of_add_eq_one nlA_add_nlB not_isUnit_nlA not_isUnit_nlB

/-! ### Non-local commutative domains fail clean / exchange / weakly clean / semiperfect / LC -/

section NonLocal

variable {T : Type*} [CommRing T] [IsDomain T] {a b : T} (hab : a + b = 1) (ha : ¬ IsUnit a)
  (hb : ¬ IsUnit b)
include hab ha hb

theorem not_P_47_of_add_eq_one : ¬ P_47.left T := by
  intro h
  obtain ⟨r, s, hr, hs, hrs⟩ := h a b hab
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hr with h0 | h1
  · rw [h0, zero_add] at hrs
    exact hb (IsUnit.of_mul_eq_one s hrs)
  · exact ha (IsUnit.of_mul_eq_one r h1)

theorem not_P_52_of_add_eq_one : ¬ P_52.left T := by
  intro h
  obtain ⟨e, u, he, hu, hae⟩ := h a
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with h0 | h1
  · rw [h0, zero_add] at hae
    exact ha (hae ▸ hu)
  · have : b = -u := by linear_combination hab - hae - h1
    exact hb (this ▸ hu.neg)

theorem not_P_53_of_add_eq_one : ¬ P_53.left T := by
  intro h
  obtain ⟨e, u, r, he, hu, hae⟩ := h a
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with h0 | h1
  · rw [h0, sub_zero, sub_zero, one_mul] at hae
    have : a * (1 - r) = u := by linear_combination hae
    exact ha (isUnit_of_mul_isUnit_left (this ▸ hu))
  · rw [h1, sub_self, zero_mul, zero_mul] at hae
    have : b = -u := by linear_combination hab - hae
    exact hb (this ▸ hu.neg)

theorem not_P_25_of_add_eq_one : ¬ P_25.left T := fun h =>
  not_P_52_of_add_eq_one hab ha hb (T_101 h)

theorem not_P_170_of_add_eq_one : ¬ P_170.left T := fun h =>
  not_P_25_of_add_eq_one hab ha hb (T_521 (P_170.well_defined (RingEquiv.toOpposite T) h))

theorem not_P_171_of_add_eq_one : ¬ P_171.left T := fun ⟨_, h⟩ =>
  not_P_170_of_add_eq_one hab ha hb h

end NonLocal

/-! ### The base: a complete regular local ring has all the local-flavoured properties -/

section Base

open IsLocalRing

variable (B : Type u) [CommRing B] [IsRegularLocalRing B] [IsAdicComplete (maximalIdeal B) B]

omit [IsAdicComplete (maximalIdeal B) B] in
theorem P_115_base : P_115.left B := ⟨inferInstance, inferInstance⟩
omit [IsAdicComplete (maximalIdeal B) B] in
theorem P_129_base : P_129.left B := T_287 (P_115_base B)
theorem P_143_base : P_143.left B := P_143_of_isAdicComplete B
theorem P_150_base : P_150.left B := T_396 (P_143_base B)
omit [IsAdicComplete (maximalIdeal B) B] in
theorem P_118_base : P_118.left B :=
  (T_326.mp ⟨inferInstance, inferInstance, IsRegularLocalRing.isIntegrallyClosed B⟩).2
theorem P_119_base : P_119.left B := T_510 ⟨P_143_base B, P_118_base B⟩
theorem P_120_base : P_120.left B := P_120_of_P_119 (P_119_base B)
theorem P_171_base : P_171.left B :=
  (T_536.mp ⟨Or.inl (inferInstance : IsNoetherianRing B), P_143_base B⟩).2.1
theorem P_170_base : P_170.left B := (P_171_base B).2
theorem P_174_base : P_174.left B := T_529 (P_171_base B)
theorem P_169_base : P_169.left B := T_100009.mp ⟨P_174_base B, (inferInstance : IsDomain B)⟩
omit [IsAdicComplete (maximalIdeal B) B] in
theorem P_166_base : P_166.left B := T_506 ⟨(inferInstance : IsMulCommutative B),
  (inferInstance : IsDomain B),
  (inferInstance : IsLocalRing B)⟩
omit [IsAdicComplete (maximalIdeal B) B] in
theorem P_25_base : P_25.left B := T_96 (inferInstance : IsLocalRing B)
omit [IsAdicComplete (maximalIdeal B) B] in
theorem P_52_base : P_52.left B := T_101 (P_25_base B)
omit [IsAdicComplete (maximalIdeal B) B] in
theorem P_47_base : P_47.left B := T_134 (P_52_base B)
omit [IsAdicComplete (maximalIdeal B) B] in
theorem P_53_base : P_53.left B := T_133 (P_52_base B)

end Base

instance : IsAdicComplete (IsLocalRing.maximalIdeal NLBase.{u}) NLBase.{u} :=
  isAdicComplete_maximalIdeal_powerSeries _


theorem not_P_171_nlWitness : ¬ P_171.left NLWitness.{u} :=
  not_P_171_of_add_eq_one nlA_add_nlB not_isUnit_nlA not_isUnit_nlB

/-! ### The three-variable variant

`R₃ = k⟦x⟧⟦y⟧⟦z⟧ = NLBase⟦z⟧`, `s = x + y` (a constant in `z`), `T₃ = R₃[1/s]`.  Setting `z = 0`
gives a surjection `T₃ ↠ T = NLWitness` whose kernel is a *nonzero* prime (it contains `z`). -/

/-- `k⟦x⟧⟦y⟧⟦z⟧`. -/
abbrev NLBase3 : Type u := PowerSeries NLBase.{u}

/-- `x + y ∈ k⟦x⟧⟦y⟧⟦z⟧`. -/
noncomputable def nlS3 : NLBase3.{u} := C nlS

theorem nlS3_ne_zero : nlS3.{u} ≠ 0 := by
  rw [nlS3, Ne, map_eq_zero_iff _ (C_injective)]
  exact nlS_ne_zero

/-- `T₃ = k⟦x⟧⟦y⟧⟦z⟧[1/(x+y)]`. -/
abbrev NLWitness3 : Type u := Localization.Away nlS3.{u}

instance : IsDomain NLWitness3.{u} :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nlS3_ne_zero)

instance : IsAdicComplete (IsLocalRing.maximalIdeal NLBase3.{u}) NLBase3.{u} :=
  isAdicComplete_maximalIdeal_powerSeries _

theorem powers_nlS3_le : Submonoid.powers nlS3.{u} ≤
    (Submonoid.powers nlS.{u}).comap (constantCoeff : NLBase3.{u} →+* NLBase.{u}) := by
  rw [Submonoid.powers_le]
  exact ⟨1, by simp [nlS3]⟩

/-- `z ↦ 0`: `T₃ → T`. -/
noncomputable def nlPi : NLWitness3.{u} →+* NLWitness.{u} :=
  IsLocalization.map NLWitness.{u} (constantCoeff : NLBase3.{u} →+* NLBase.{u}) powers_nlS3_le

theorem nlPi_surjective : Function.Surjective nlPi.{u} := by
  intro z
  obtain ⟨⟨x, ⟨y, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers nlS.{u}) z
  refine ⟨IsLocalization.mk' NLWitness3 (C x : NLBase3.{u})
    ⟨nlS3 ^ n, pow_mem (Submonoid.mem_powers nlS3) n⟩, ?_⟩
  rw [nlPi, IsLocalization.map_mk']
  dsimp only
  congr 1
  exact Subtype.ext (by simp [nlS3])

theorem nlPi_X : nlPi.{u} (algebraMap NLBase3.{u} NLWitness3.{u} X) = 0 := by
  rw [nlPi, IsLocalization.map_eq, constantCoeff_X, map_zero]

theorem algebraMap_X_ne_zero : algebraMap NLBase3.{u} NLWitness3.{u} X ≠ 0 := by
  rw [Ne, ← map_zero (algebraMap NLBase3.{u} NLWitness3.{u}),
    (IsLocalization.injective NLWitness3.{u}
      (powers_le_nonZeroDivisors_of_noZeroDivisors nlS3_ne_zero)).eq_iff]
  exact X_ne_zero

theorem ker_nlPi_ne_bot : RingHom.ker nlPi.{u} ≠ ⊥ := fun h =>
  algebraMap_X_ne_zero (by
    have : algebraMap NLBase3.{u} NLWitness3.{u} X ∈ RingHom.ker nlPi.{u} := nlPi_X
    rwa [h, Ideal.mem_bot] at this)

/-- `T₃` is not h-local: the nonzero prime `ker (T₃ ↠ T)` lies under the preimages of two
distinct maximal ideals of the non-local ring `T`. -/
theorem not_P_166_nlWitness3 : ¬ P_166.left NLWitness3.{u} := by
  rintro ⟨_, _, -, huniq⟩
  have hP : (RingHom.ker nlPi.{u}).IsPrime := RingHom.ker_isPrime _
  have hne : ∀ {c : NLWitness.{u}}, ¬ IsUnit c → Ideal.span {c} ≠ ⊤ := fun hc h =>
    hc (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨ma, hma, hama⟩ := Ideal.exists_le_maximal _ (hne not_isUnit_nlA)
  obtain ⟨mb, hmb, hbmb⟩ := Ideal.exists_le_maximal _ (hne not_isUnit_nlB)
  have hle : ∀ m : Ideal NLWitness.{u}, RingHom.ker nlPi.{u} ≤ m.comap nlPi := fun m x hx => by
    simp only [Ideal.mem_comap, (RingHom.mem_ker).mp hx, zero_mem]
  obtain ⟨m, -, hm⟩ := huniq _ hP ker_nlPi_ne_bot
  have ea := hm _ ⟨Ideal.comap_isMaximal_of_surjective _ nlPi_surjective, hle ma⟩
  have eb := hm _ ⟨Ideal.comap_isMaximal_of_surjective _ nlPi_surjective, hle mb⟩
  have hab : ma = mb := by
    rw [← Ideal.map_comap_of_surjective _ nlPi_surjective ma,
      ← Ideal.map_comap_of_surjective _ nlPi_surjective mb, ea, eb]
  have h1 : (1 : NLWitness.{u}) ∈ ma := by
    rw [← nlA_add_nlB]
    refine ma.add_mem (hama (Ideal.mem_span_singleton_self _)) ?_
    rw [hab]
    exact hbmb (Ideal.mem_span_singleton_self _)
  exact hma.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- `T₃` fails `P_174`: its quotient by the nonzero ideal `ker (T₃ ↠ T)` is `T`, which is not
linearly compact. -/
theorem not_P_174_nlWitness3 : ¬ P_174.left NLWitness3.{u} := by
  rintro ⟨_, h⟩
  exact not_P_171_nlWitness
    (P_171.well_defined (RingHom.quotientKerEquivOfSurjective nlPi_surjective)
      (h _ ker_nlPi_ne_bot))


end LocNonLocal

end DartLean
