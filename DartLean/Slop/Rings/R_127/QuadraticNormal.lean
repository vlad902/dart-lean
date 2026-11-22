module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

/-!
# `A[√p]` is normal for a prime `p` of an integrally closed domain with `2` invertible

Let `A` be an integrally closed domain in which `2` is a unit, and `p ∈ A` a prime element.
Then `B = A[W]/(W² − p)` is an integrally closed domain.

*Domain*: `W² − p` has no root in `K = Frac A` (a root would be integral over `A`, hence in `A`,
and `p = a²` contradicts primality), so `L = K[W]/(W² − p)` is a field; `B → L` is injective since
`W² − p` is monic (a polynomial over `A` divisible by it over `K` is divisible over `A`).

*Normal*: `L = Frac B`.  For `x = a + bθ ∈ L` integral over `B` (hence over `A`), its conjugate
`a − bθ` is integral too, so `2a` and `a² − b²p` are in `A` (`A` normal); hence `a ∈ A` and
`b²p ∈ A`.  Then `(bp)² = (b²p)p ∈ A`, so `bp ∈ A`; `p ∣ (bp)²` gives `p ∣ bp`, i.e. `b ∈ A`.

Used for Nagata's `RING_000127` (`S[W]/(W² − z)` with `z` prime in the UFD `S`).
-/

namespace DartLean

open Polynomial

/-- **`A[W]/(W² − p)` is an integrally closed domain** for `p` prime in an integrally closed
domain `A` with `2 ∈ Aˣ`. -/
theorem isDomain_isIntegrallyClosed_adjoinRoot_sq_sub {A : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] (h2 : IsUnit (2 : A)) {p : A} (hp : Prime p) :
    IsDomain (AdjoinRoot (X ^ 2 - C p : A[X])) ∧
      IsIntegrallyClosed (AdjoinRoot (X ^ 2 - C p : A[X])) := by
  classical
  set f : A[X] := X ^ 2 - C p with hfdef
  have hfm : f.Monic := monic_X_pow_sub_C p two_ne_zero
  have hfdeg : f.natDegree = 2 := natDegree_X_pow_sub_C p
  let K := FractionRing A
  have hAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  set fK : K[X] := f.map (algebraMap A K) with hfKdef
  have hfKm : fK.Monic := hfm.map _
  have hfKdeg : fK.natDegree = 2 := by rw [hfKdef, natDegree_map_eq_of_injective hAK, hfdeg]
  have hfK : fK = X ^ 2 - C (algebraMap A K p) := by simp [hfKdef, hfdef]
  -- `W² − p` has no root in `K`
  have hnoroot : ∀ r : K, r ^ 2 ≠ algebraMap A K p := by
    intro r hr
    have hint : IsIntegral A r := ⟨f, hfm, by simp [hfdef, eval₂_sub, hr]⟩
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← map_pow, hAK.eq_iff] at hr
    obtain ⟨c, rfl⟩ : p ∣ a := hp.dvd_of_dvd_pow (n := 2) (by rw [hr])
    apply hp.not_isUnit
    have : p * (p * c ^ 2) = p * 1 := by rw [mul_one]; nth_rw 3 [← hr]; ring
    exact IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hp.ne_zero this)
  have hirr : Irreducible fK := by
    rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hfKm (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
    rw [mem_roots hfKm.ne_zero, IsRoot, hfK, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
    exact hnoroot r hr
  have : Fact (Irreducible fK) := ⟨hirr⟩
  let L := AdjoinRoot fK
  let φ : AdjoinRoot f →+* L := AdjoinRoot.map (algebraMap A K) f fK dvd_rfl
  let θ : L := AdjoinRoot.root fK
  let ι : A →+* L := (AdjoinRoot.of fK).comp (algebraMap A K)
  have hφ_of : ∀ a : A, φ (AdjoinRoot.of f a) = ι a := fun a => AdjoinRoot.map_of _ _ _ _ a
  have hφ_root : φ (AdjoinRoot.root f) = θ := AdjoinRoot.map_root _ _ _ _
  have hφ_mk : ∀ g : A[X], φ (AdjoinRoot.mk f g) = AdjoinRoot.mk fK (g.map (algebraMap A K)) := by
    intro g
    have hc : φ.comp (AdjoinRoot.of f) = ι := RingHom.ext hφ_of
    rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, aeval_def, aeval_def, hom_eval₂,
      AdjoinRoot.algebraMap_eq, AdjoinRoot.algebraMap_eq, hc, hφ_root, eval₂_map]
  -- `B → L` is injective
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [hφ_mk, AdjoinRoot.mk_eq_zero] at hx
    rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hfm]
    have h1 : fK ∣ (g %ₘ f).map (algebraMap A K) := by
      rw [modByMonic_eq_sub_mul_div g f, Polynomial.map_sub, Polynomial.map_mul]
      exact dvd_sub hx (dvd_mul_right _ _)
    have h2 : ((g %ₘ f).map (algebraMap A K)).degree < fK.degree := by
      rw [degree_map_eq_of_injective hAK, hfKdef, degree_map_eq_of_injective hAK]
      exact degree_modByMonic_lt g hfm
    have := eq_zero_of_dvd_of_degree_lt h1 h2
    exact (Polynomial.map_eq_zero_iff hAK).mp this
  have hdom : IsDomain (AdjoinRoot f) := hφinj.isDomain φ
  refine ⟨hdom, ?_⟩
  -- normal form in `L`
  have hθ2 : θ ^ 2 = AdjoinRoot.of fK (algebraMap A K p) := by
    have : θ ^ 2 - AdjoinRoot.of fK (algebraMap A K p) = 0 := by
      change AdjoinRoot.root fK ^ 2 - _ = 0
      rw [← AdjoinRoot.mk_X, ← AdjoinRoot.mk_C, ← map_pow, ← map_sub, ← hfK, AdjoinRoot.mk_self]
    exact sub_eq_zero.mp this
  have hL : ∀ z : L, ∃ a b : K, z = AdjoinRoot.of fK a + AdjoinRoot.of fK b * θ := by
    intro z
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    have hdeg : (g %ₘ fK).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt g hfKm (by rintro h; rw [h, natDegree_one] at hfKdeg; omega)
      omega
    refine ⟨(g %ₘ fK).coeff 0, (g %ₘ fK).coeff 1, ?_⟩
    have : AdjoinRoot.mk fK g = AdjoinRoot.mk fK (g %ₘ fK) :=
      AdjoinRoot.mk_eq_mk.mpr ⟨g /ₘ fK, by
        linear_combination (modByMonic_add_div g fK).symm⟩
    rw [this]
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hdeg]
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    ring
  -- `L = Frac B`
  let _ : Algebra (AdjoinRoot f) L := φ.toAlgebra
  have hmapBL : ∀ y, algebraMap (AdjoinRoot f) L y = φ y := fun _ => rfl
  have : FaithfulSMul (AdjoinRoot f) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hφinj
  have hιK : ∀ a : A, ι a = AdjoinRoot.of fK (algebraMap A K a) := fun _ => rfl
  have hofinj : Function.Injective (AdjoinRoot.of fK) := (AdjoinRoot.of fK).injective
  have hFR : IsFractionRing (AdjoinRoot f) L := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, b, rfl⟩ := hL z
    obtain ⟨α, β, hβ, rfl⟩ := IsFractionRing.div_surjective (A := A) a
    obtain ⟨γ, δ, hδ, rfl⟩ := IsFractionRing.div_surjective (A := A) b
    have hβ0 : algebraMap A K β ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hβ
    have hδ0 : algebraMap A K δ ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hδ
    refine ⟨AdjoinRoot.of f (α * δ) + AdjoinRoot.of f (γ * β) * AdjoinRoot.root f,
      AdjoinRoot.of f (β * δ), ?_⟩
    simp only [hmapBL, map_add, map_mul, hφ_of, hφ_root, hιK]
    have h1 : AdjoinRoot.of fK (algebraMap A K β) ≠ 0 := (map_ne_zero_iff _ hofinj).mpr hβ0
    have h2 : AdjoinRoot.of fK (algebraMap A K δ) ≠ 0 := (map_ne_zero_iff _ hofinj).mpr hδ0
    simp only [map_div₀]
    field_simp
  -- integral closure
  refine (isIntegrallyClosed_iff L).mpr fun {x} hx => ?_
  have htower : IsScalarTower A (AdjoinRoot f) L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [hmapBL, AdjoinRoot.algebraMap_eq, hφ_of, hιK, AdjoinRoot.algebraMap_eq']
    rfl
  have : Module.Finite A (AdjoinRoot f) := (AdjoinRoot.powerBasis' hfm).finite
  have : Algebra.IsIntegral A (AdjoinRoot f) := Algebra.IsIntegral.of_finite A _
  have hxA : IsIntegral A x := isIntegral_trans x hx
  -- the conjugation `θ ↦ -θ`
  let i : K →ₐ[A] L := IsScalarTower.toAlgHom A K L
  have hi : ∀ c, i c = AdjoinRoot.of fK c := fun _ => rfl
  have hσ0 : fK.eval₂ (i : K →+* L) (-θ) = 0 := by
    change (f.map (algebraMap A K)).eval₂ (i : K →+* L) (-θ) = 0
    rw [eval₂_map, hfdef]
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, neg_sq]
    rw [hθ2]
    exact sub_self _
  let σ : L →ₐ[A] L := AdjoinRoot.liftAlgHom fK i (-θ) hσ0
  have hσof : ∀ c, σ (AdjoinRoot.of fK c) = AdjoinRoot.of fK c := fun c =>
    AdjoinRoot.liftAlgHom_of _ _ _ _ c
  have hσθ : σ θ = -θ := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hdesc : ∀ c : K, IsIntegral A (AdjoinRoot.of fK c) → ∃ a : A, algebraMap A K a = c := by
    intro c hc
    rw [← hi, isIntegral_algHom_iff i hofinj] at hc
    exact IsIntegrallyClosed.isIntegral_iff.mp hc
  obtain ⟨a, b, rfl⟩ := hL x
  have hσx : σ (AdjoinRoot.of fK a + AdjoinRoot.of fK b * θ)
      = AdjoinRoot.of fK a - AdjoinRoot.of fK b * θ := by
    rw [map_add, map_mul, hσof, hσof, hσθ]; ring
  have hxσ := hxA.map σ
  rw [hσx] at hxσ
  obtain ⟨α, hα⟩ := hdesc (2 * a) (by
    have := hxA.add hxσ
    convert this using 1
    rw [map_mul, map_ofNat]; ring)
  obtain ⟨β, hβ⟩ := hdesc (a ^ 2 - b ^ 2 * algebraMap A K p) (by
    have := hxA.mul hxσ
    convert this using 1
    rw [map_sub, map_mul, map_pow, map_pow, ← hθ2]; ring)
  set a' : A := ↑h2.unit⁻¹ * α with ha'
  have ha : algebraMap A K a' = a := by
    have hu : algebraMap A K (↑h2.unit⁻¹ : A) * 2 = 1 := by
      rw [← map_ofNat (algebraMap A K) 2, ← map_mul, IsUnit.val_inv_mul, map_one]
    rw [ha', map_mul, hα]
    linear_combination a * hu
  set γ : A := a' ^ 2 - β with hγ
  have hγK : algebraMap A K γ = b ^ 2 * algebraMap A K p := by
    rw [hγ, map_sub, map_pow, ha, hβ]; ring
  have hbp : IsIntegral A (b * algebraMap A K p) := by
    refine ⟨X ^ 2 - C (γ * p), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_mul, hγK]; ring
  obtain ⟨δ, hδ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hbp
  have hδ2 : δ ^ 2 = γ * p := hAK (by rw [map_pow, hδ, map_mul, hγK]; ring)
  obtain ⟨ε, rfl⟩ : p ∣ δ := hp.dvd_of_dvd_pow (n := 2) ⟨γ, by rw [hδ2, mul_comm]⟩
  have hpK : algebraMap A K p ≠ 0 := (map_ne_zero_iff _ hAK).mpr hp.ne_zero
  have hb : algebraMap A K ε = b := by
    rw [map_mul, mul_comm] at hδ
    exact mul_right_cancel₀ hpK hδ
  refine ⟨AdjoinRoot.of f a' + AdjoinRoot.of f ε * AdjoinRoot.root f, ?_⟩
  rw [← ha, ← hb]
  simp only [hmapBL, map_add, map_mul, hφ_of, hφ_root, hιK]

end DartLean
