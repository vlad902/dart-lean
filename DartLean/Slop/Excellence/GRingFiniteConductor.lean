module

public import DartLean.Slop.Excellence.GeomRegularFibre
public import DartLean.Slop.Excellence.NagataDimOne

@[expose] public section

universe u

namespace DartLean

open scoped TensorProduct
open IsLocalRing

/-! # G-ring descent along a finite extension that agrees off the closed point

Let `A` be a Noetherian local ring and `A ⊆ B` a finite ring extension whose conductor contains
the maximal ideal `𝔪` of `A`, i.e. `𝔪 B ⊆ A`.  If `B` is a G-ring then so is `A`
(`IsGrothendieckRing.of_finite_of_conductor`).

* **Non-maximal primes `p` of `A`.**  Pick `s ∈ 𝔪 ∖ p`; then `s B ⊆ A`, so `A_s = B_s`, and for
  any prime `P` of `B` over `p` the local ring `B_P` is the localization of `A` at `p`
  (`isLocalization_atPrime_of_conductor`).  Hence `A_p ≅ B_P`.
* **The closed point.**  The closed formal fibre of any Noetherian local ring is geometrically
  regular (`isGeomRegularFibre_maximalIdeal`: Stacks 07PN reduces it to the field `A ⧸ 𝔪`).  For
  `q ≠ 𝔪`, a field `L` over `κ(q)` is a `B`-algebra (`b ↦ φ(s b)/φ(s)`, `condLift`), and
  `L ⊗_A Â ≅ ∏_𝔫 L ⊗_B (B_𝔫)^` (Stacks [07N9](https://stacks.math.columbia.edu/tag/07N9),
  `isRegularRing_tensor_localCompletion_ascend`); each factor is regular because `B_𝔫` has
  geometrically regular formal fibres (`isRegularRing_tensor_localCompletion_of_isLocalization`).

This is the situation of Nagata's example (Stacks [02JE]) `A = k + rad B`.
-/

section Ascend

open MaximalSpectrum

/-- **Regularity of `N ⊗_R R^∧` from the local completions of a finite `R`-algebra `S`.**  For a
Noetherian local ring `R`, a finite `R`-algebra `S` and an `S`-algebra `N`,
`N ⊗_R R^∧ ≅ ∏_𝔫 N ⊗_S (S_𝔫)^∧` (Stacks [07N9](https://stacks.math.columbia.edu/tag/07N9)), so
`N ⊗_R R^∧` is regular as soon as every factor is.  The converse is
`isRegularRing_tensor_localCompletion_descend`. -/
theorem isRegularRing_tensor_localCompletion_ascend
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S]
    (N : Type u) [CommRing N] [Algebra R N] [Algebra S N] [IsScalarTower R S N]
    (h : ∀ i : MaximalSpectrum S,
      IsRegularRing (N ⊗[S] localCompletion (Localization.AtPrime i.asIdeal))) :
    IsRegularRing (N ⊗[R] localCompletion R) := by
  classical
  have : Finite (MaximalSpectrum S) := finite_maximalSpectrum R S
  have : Fintype (MaximalSpectrum S) := Fintype.ofFinite _
  have : IsRegularRing
      (∀ i : MaximalSpectrum S, N ⊗[S] localCompletion (Localization.AtPrime i.asIdeal)) :=
    isRegularRing_pi _
  refine IsRegularRing.of_ringEquiv
    (R := ∀ i : MaximalSpectrum S, N ⊗[S] localCompletion (Localization.AtPrime i.asIdeal)) ?_
  refine RingEquiv.symm ?_
  refine RingEquiv.trans ?_
    (Algebra.TensorProduct.piRight S S N
      (fun i : MaximalSpectrum S ↦ localCompletion (Localization.AtPrime i.asIdeal))).toRingEquiv
  refine RingEquiv.trans ?_
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := N))
      (tensorEquivPi' R S)).toRingEquiv
  exact (Algebra.TensorProduct.cancelBaseChange R S S N (localCompletion R)).toRingEquiv.symm

end Ascend

section ClosedFibre

/-- **The closed formal fibre of a Noetherian local ring is geometrically regular.**  By Stacks
[07PN](https://stacks.math.columbia.edu/tag/07PN) (`IsGeomRegularFibre.of_quotient`) it is the
generic formal fibre of the field `A ⧸ 𝔪`, which is complete. -/
theorem isGeomRegularFibre_maximalIdeal (A : Type u) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] : IsGeomRegularFibre A (maximalIdeal A).ResidueField := by
  let F := A ⧸ maximalIdeal A
  let : Field F := Ideal.Quotient.field _
  have : IsAdicComplete (maximalIdeal F) F := isAdicComplete_maximalIdeal_of_field F
  refine IsGeomRegularFibre.of_quotient (maximalIdeal A) _ ?_
  have : IsLocalization (⊥ : Ideal F).primeCompl F :=
    IsLocalization.self fun x hx ↦ isUnit_iff_ne_zero.mpr (by simpa using hx)
  exact genericFibreGeomRegular_of_isAdicComplete F ⊥ F (maximalIdeal A).ResidueField

end ClosedFibre

section Conductor

variable {A : Type u} [CommRing A] {B : Type u} [CommRing B] [Algebra A B]
  (hinj : Function.Injective (algebraMap A B)) {s : A}
  (hs : ∀ b : B, ∃ a : A, algebraMap A B a = algebraMap A B s * b)
  {L : Type u} [Field L] (φ : A →+* L) (hφ : φ s ≠ 0)

/-- `s b ∈ A`, for `s` in the conductor. -/
noncomputable def condMul (b : B) : A := (hs b).choose

theorem condMul_spec (b : B) : algebraMap A B (condMul hs b) = algebraMap A B s * b :=
  (hs b).choose_spec

include hinj

theorem condMul_algebraMap (a : A) : condMul hs (algebraMap A B a) = s * a :=
  hinj (by rw [condMul_spec hs, map_mul])

theorem condMul_add (b c : B) : condMul hs (b + c) = condMul hs b + condMul hs c :=
  hinj (by rw [condMul_spec hs, map_add, condMul_spec hs, condMul_spec hs, mul_add])

theorem condMul_mul (b c : B) : condMul hs b * condMul hs c = s * condMul hs (b * c) :=
  hinj (by rw [map_mul, map_mul, condMul_spec hs, condMul_spec hs, condMul_spec hs]; ring)

/-- **Extending `φ : A → L` to `B`** when `s` lies in the conductor and `φ s ≠ 0`:
`b ↦ φ(s b) / φ(s)`. -/
noncomputable def condLift : B →+* L where
  toFun b := φ (condMul hs b) * (φ s)⁻¹
  map_one' := by
    rw [show condMul hs (1 : B) = s by simpa using condMul_algebraMap hinj hs 1]
    exact mul_inv_cancel₀ hφ
  map_mul' b c := by
    have h := congrArg φ (condMul_mul hinj hs b c)
    rw [map_mul, map_mul] at h
    field_simp
    rw [h]; ring
  map_zero' := by
    rw [show condMul hs (0 : B) = 0 by simpa using condMul_algebraMap hinj hs 0]
    simp
  map_add' b c := by rw [condMul_add hinj, map_add, add_mul]

theorem condLift_algebraMap (a : A) : condLift hinj hs φ hφ (algebraMap A B a) = φ a := by
  change φ (condMul hs (algebraMap A B a)) * (φ s)⁻¹ = φ a
  rw [condMul_algebraMap hinj, map_mul]
  field_simp

end Conductor

section Localization

variable {A : Type u} [CommRing A] {B : Type u} [CommRing B] [Algebra A B]

/-- **`B_P` is the localization of `A` at `p = P ∩ A`** when some `s ∉ p` lies in the conductor
of `A ⊆ B`: then `A_s = B_s`. -/
theorem isLocalization_atPrime_of_conductor (hinj : Function.Injective (algebraMap A B))
    (P : Ideal B) [P.IsPrime] {s : A} (hsP : algebraMap A B s ∉ P)
    (hs : ∀ b : B, ∃ a : A, algebraMap A B a = algebraMap A B s * b) :
    IsLocalization (P.comap (algebraMap A B)).primeCompl (Localization.AtPrime P) := by
  have hu : ∀ t : B, t ∉ P → IsUnit (algebraMap B (Localization.AtPrime P) t) := fun t ht ↦
    IsLocalization.map_units (M := P.primeCompl) _ ⟨t, ht⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime P)]
    exact hu _ ha
  · intro z
    obtain ⟨⟨b, t⟩, hz⟩ := IsLocalization.surj P.primeCompl z
    obtain ⟨a₁, ha₁⟩ := hs b
    obtain ⟨a₂, ha₂⟩ := hs t
    have ht : (t : B) ∉ P := t.property
    have ha₂P : a₂ ∈ (P.comap (algebraMap A B)).primeCompl := by
      change algebraMap A B a₂ ∉ P
      rw [ha₂]
      exact fun h ↦ (‹P.IsPrime›.mem_or_mem h).elim hsP ht
    refine ⟨⟨a₁, ⟨a₂, ha₂P⟩⟩, ?_⟩
    simp only [IsScalarTower.algebraMap_apply A B (Localization.AtPrime P), ha₁, ha₂, map_mul]
    rw [← hz]; ring
  · intro a₁ a₂ h
    rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime P),
      IsScalarTower.algebraMap_apply A B (Localization.AtPrime P)] at h
    obtain ⟨⟨t, ht⟩, hct⟩ := (IsLocalization.eq_iff_exists P.primeCompl _).mp h
    obtain ⟨c, hc⟩ := hs t
    have hcP : c ∈ (P.comap (algebraMap A B)).primeCompl := by
      change algebraMap A B c ∉ P
      rw [hc]
      exact fun h ↦ (‹P.IsPrime›.mem_or_mem h).elim hsP ht
    refine ⟨⟨c, hcP⟩, hinj ?_⟩
    simp only [map_mul, hc]
    rw [mul_assoc, mul_assoc, hct]

end Localization

/-- **G-ring descent along a finite extension whose conductor contains the maximal ideal.**
Let `A` be a Noetherian local ring and `A → B` a finite injective ring map with `𝔪 B ⊆ A`.  If
`B` is a G-ring, so is `A`.  See the file header. -/
theorem IsGrothendieckRing.of_finite_of_conductor {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {B : Type u} [CommRing B] [Algebra A B] [Module.Finite A B]
    (hinj : Function.Injective (algebraMap A B))
    (hcond : ∀ m ∈ maximalIdeal A, ∀ b : B, ∃ a : A, algebraMap A B a = algebraMap A B m * b)
    (hB : IsGrothendieckRing B) : IsGrothendieckRing A := by
  have : IsNoetherianRing B := hB.1
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  refine ⟨inferInstance, fun p hp ↦ ?_⟩
  by_cases hpm : p = maximalIdeal A
  · subst hpm
    -- the formal fibres of `A` itself
    have hu : (maximalIdeal A).primeCompl ≤ IsUnit.submonoid A := fun x hx ↦
      IsLocalRing.notMem_maximalIdeal.mp hx
    let e : A ≃ₐ[A] Localization.AtPrime (maximalIdeal A) :=
      IsLocalization.atUnits A (maximalIdeal A).primeCompl hu
    refine DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv' e.toRingEquiv ?_
    refine hasGeometricallyRegularFormalFibers_of_fibres fun q hq ↦ ?_
    by_cases hqm : q = maximalIdeal A
    · subst hqm
      exact isGeomRegularFibre_maximalIdeal A
    intro L _ _ _ _ hfin
    obtain ⟨s, hsm, hsq⟩ : ∃ s ∈ maximalIdeal A, s ∉ q :=
      IsConcreteLE.exists_of_lt (lt_of_le_of_ne (le_maximalIdeal hq.ne_top) hqm)
    have hφ : algebraMap A L s ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply A q.ResidueField L]
      refine (map_ne_zero _).mpr fun h ↦ hsq ?_
      exact Ideal.algebraMap_residueField_eq_zero.mp h
    let : Algebra B L := (condLift hinj (hcond s hsm) (algebraMap A L) hφ).toAlgebra
    have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun a ↦
      (condLift_algebraMap hinj (hcond s hsm) (algebraMap A L) hφ a).symm
    have : Module.Finite q.ResidueField L := hfin
    have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.comp A q.ResidueField L
    have : Algebra.EssFiniteType B L := Algebra.EssFiniteType.of_comp A B L
    refine isRegularRing_tensor_localCompletion_ascend A B L fun i ↦ ?_
    exact isRegularRing_tensor_localCompletion_of_isLocalization B i.asIdeal.primeCompl
      (Localization.AtPrime i.asIdeal) (hB.2 i.asIdeal) L
  · -- a non-maximal prime: `A_p ≅ B_P`
    obtain ⟨s, hsm, hsp⟩ : ∃ s ∈ maximalIdeal A, s ∉ p :=
      IsConcreteLE.exists_of_lt (lt_of_le_of_ne (le_maximalIdeal hp.ne_top) hpm)
    obtain ⟨P, -, hP, hPp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal B)
      (fun a ha ↦ by
        have : algebraMap A B a = 0 := ha
        rw [hinj (this.trans (map_zero _).symm)]; exact p.zero_mem)
    have hsP : algebraMap A B s ∉ P := fun h ↦ hsp (hPp ▸ Ideal.mem_comap.mpr h)
    have hloc := isLocalization_atPrime_of_conductor hinj P hsP (hcond s hsm)
    subst hPp
    let e : Localization.AtPrime (P.comap (algebraMap A B)) ≃ₐ[A] Localization.AtPrime P :=
      IsLocalization.algEquiv (P.comap (algebraMap A B)).primeCompl _ _
    exact DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv' e.symm.toRingEquiv (hB.2 P)

end DartLean
