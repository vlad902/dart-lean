module

public import DartLean.Slop.Excellence.MvPolynomialInfiniteN2
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

/-!
# N-2 for unions of Kummer extensions

* `mem_adjoin_of_pow_eq_unit` — **étale step**: `A` normal with fraction field `K`, `E / K` finite
  separable with power basis generator `s`, `s^k = u` a unit of `A`, `k` invertible in `A`. Then
  every `z ∈ E` integral over `A` lies in `A[s]` (the discriminant of the power basis is a unit of
  `A`, via `Algebra.discr_mul_isIntegral_mem_adjoin`).
* `isN2_of_kummer` — let `B ⊆ D` be domains, `D` integral over the N-2 domain `B`, of
  characteristic zero, such that every finite subset of `D` lies (up to multiplication by a power
  of `s`) in `B[s]` for some `s ∈ D` with `s^k ∈ B^×`, `k ∈ B^×`. Then `D` is N-2: for `L / Frac D`
  finite with primitive integral element `θ`, the integral closure of `D` in `L` is `D · C₀`,
  `C₀` the (finite) integral closure of `B` in `Frac(B)(θ)`.
-/

noncomputable section

namespace DartLean
namespace KummerN2

open Polynomial

universe u

/-- **Étale step.** -/
theorem mem_adjoin_of_pow_eq_unit {A K E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field E] [Algebra K E] [Algebra A E]
    [IsScalarTower A K E] [FiniteDimensional K E] [Algebra.IsSeparable K E] (pb : PowerBasis K E)
    {k : ℕ} (hk : IsUnit (k : A)) {u : A} (hu : IsUnit u) (hs : pb.gen ^ k = algebraMap A E u)
    {z : E} (hz : IsIntegral A z) : z ∈ Algebra.adjoin A {pb.gen} := by
  classical
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  set g := pb.gen
  have hgen : IsIntegral A g :=
    ⟨X ^ k - C u, monic_X_pow_sub_C u hk0, by simp [hs]⟩
  have h1 := Algebra.discr_mul_isIntegral_mem_adjoin K (R := A) hgen hz
  suffices hδ : ∃ a : A, algebraMap A K a * Algebra.discr K pb.basis = 1 by
    obtain ⟨a, ha⟩ := hδ
    have hz' : z = a • (Algebra.discr K pb.basis • z) := by
      rw [← algebraMap_smul K a, smul_smul, ha, one_smul]
    rw [hz']
    exact Subalgebra.smul_mem _ h1 a
  -- the derivative of the minimal polynomial at `g` is a unit with integral inverse
  set fA := minpoly A g
  have hfAmon : fA.Monic := minpoly.monic hgen
  have hf : minpoly K g = fA.map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hgen
  have hdvd : fA ∣ X ^ k - C u := by
    have h := minpoly.dvd K g (p := (X ^ k - C u).map (algebraMap A K)) (by
      rw [aeval_map_algebraMap]; simp [hs])
    rw [hf] at h
    exact (Polynomial.map_dvd_map _ (IsFractionRing.injective A K) hfAmon).mp h
  obtain ⟨hA, hfh⟩ := hdvd
  have hkey : aeval g (derivative fA) * aeval g hA = (k : E) * g ^ (k - 1) := by
    have h := congrArg (fun p => aeval g (derivative p)) hfh
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul,
      map_add, map_mul, minpoly.aeval, zero_mul, add_zero, fA] at h
    rw [← h]
    simp
  have hku : IsUnit ((k : A) * u) := hk.mul hu
  set v : A := ↑hku.unit⁻¹
  have hv : (k : A) * u * v = 1 := hku.mul_val_inv
  set w := aeval g (derivative (minpoly K g))
  have hw : w = aeval g (derivative fA) := by
    simp only [w]
    rw [hf, derivative_map, aeval_map_algebraMap]
  set w' := aeval g hA * g * algebraMap A E v
  have hww' : w * w' = 1 := by
    have : w * w' = (k : E) * (g ^ (k - 1) * g) * algebraMap A E v := by
      rw [hw, ← mul_assoc, ← mul_assoc, hkey]; ring
    rw [this, pow_sub_one_mul hk0, hs, ← map_natCast (algebraMap A E), ← map_mul, ← map_mul, hv,
      map_one]
  have hw'int : IsIntegral A w' := by
    refine IsIntegral.of_mem_of_fg _ hgen.fg_adjoin_singleton _ ?_
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (aeval_mem_adjoin_singleton A g)
      (Algebra.self_mem_adjoin_singleton A g)) (Subalgebra.algebraMap_mem _ v)
  obtain ⟨a₀, ha₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm K hw'int)
  have hN : Algebra.norm K w * Algebra.norm K w' = 1 := by
    rw [← map_mul, hww', map_one]
  refine ⟨(-1) ^ (Module.finrank K E * (Module.finrank K E - 1) / 2) * a₀, ?_⟩
  rw [Algebra.discr_powerBasis_eq_norm, map_mul, ha₀, map_pow, map_neg, map_one]
  have h2 : ((-1 : K) ^ (Module.finrank K E * (Module.finrank K E - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨_, mul_two _⟩
  linear_combination ((-1 : K) ^ (Module.finrank K E * (Module.finrank K E - 1) / 2)) ^ 2 * hN + h2

/-- **N-2 for a union of Kummer extensions of an N-2 domain.** -/
theorem isN2_of_kummer {B D : Type u} [CommRing B] [IsDomain B] [CommRing D] [IsDomain D]
    [Algebra B D] [FaithfulSMul B D] [Algebra.IsIntegral B D] [CharZero D] (hB : IsN2 B)
    (hS : ∀ S : Finset D, ∃ (s : D) (k : ℕ) (u : B), IsUnit u ∧ IsUnit (k : B) ∧
      s ^ k = algebraMap B D u ∧ ∀ d ∈ S, ∃ n : ℕ, s ^ n * d ∈ Algebra.adjoin B {s}) :
    IsN2 D := by
  classical
  intro K _ _ _ L _ _ _ _ hfin
  have : FiniteDimensional K L := hfin
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective D K)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Algebra.IsIntegral K L := Algebra.IsIntegral.of_finite K L
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_integral K L
  obtain ⟨θ, hθD, hθ⟩ := InfPolyN2.exists_isIntegral_adjoin_eq_top (D := D) (K := K) (L := L)
  have hθK : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  -- `B → D → L`
  let _ : Algebra B L := ((algebraMap D L).comp (algebraMap B D)).toAlgebra
  have : IsScalarTower B D L := .of_algebraMap_eq fun _ => rfl
  have hDL : Function.Injective (algebraMap D L) := by
    rw [IsScalarTower.algebraMap_eq D K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective D K)
  have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).mpr
    (hDL.comp (FaithfulSMul.algebraMap_injective B D))
  let F := FractionRing B
  let _ : Algebra F L := FractionRing.liftAlgebra B L
  have : IsScalarTower B F L := FractionRing.isScalarTower_liftAlgebra B L
  have hθB : IsIntegral B θ := isIntegral_trans θ hθD
  have hθF : IsIntegral F θ := hθB.tower_top
  -- `L₀ = F(θ)` and `C₀`
  let L₀ := IntermediateField.adjoin F {θ}
  have : FiniteDimensional F L₀ := IntermediateField.adjoin.finiteDimensional hθF
  let C₀ := integralClosure B L₀
  have hC₀ : Module.Finite B C₀ := hB F L₀ inferInstance
  have : IsIntegrallyClosed C₀ := integralClosure.isIntegrallyClosedOfFiniteExtension F
  have : IsFractionRing C₀ L₀ := integralClosure.isFractionRing_of_finite_extension F L₀
  let ψ₀ : C₀ →+* L := (algebraMap L₀ L).comp (algebraMap C₀ L₀)
  have hψ₀B : ∀ b : B, ψ₀ (algebraMap B C₀ b) = algebraMap D L (algebraMap B D b) := fun b => rfl
  obtain ⟨T, hT⟩ := hC₀.fg_top
  set N : Submodule D L := Submodule.span D (ψ₀ '' (T : Set C₀))
  have hN : ∀ c : C₀, ∀ d : D, algebraMap D L d * ψ₀ c ∈ N := by
    intro c
    have hc : c ∈ Submodule.span B (T : Set C₀) := hT ▸ Submodule.mem_top
    induction hc using Submodule.span_induction with
    | mem x hx =>
      intro d
      rw [← Algebra.smul_def]
      exact N.smul_mem d (Submodule.subset_span ⟨x, hx, rfl⟩)
    | zero => intro d; simp
    | add x y _ _ hx hy =>
      intro d
      rw [map_add, mul_add]
      exact N.add_mem (hx d) (hy d)
    | smul b x _ hx =>
      intro d
      rw [Algebra.smul_def, map_mul, hψ₀B, ← mul_assoc, ← map_mul]
      exact hx _
  have heq : (integralClosure D L).toSubmodule = N := by
    apply le_antisymm
    · intro z hz
      have hzD : IsIntegral D z := hz
      obtain ⟨b, hb, q, hbq⟩ := InfPolyN2.exists_mul_eq_eval₂ (D := D) hθK hθ z
      have hb0 : algebraMap D L b ≠ 0 := by
        rw [IsScalarTower.algebraMap_apply D K L, map_ne_zero_iff _ (algebraMap K L).injective]
        exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      obtain ⟨s, k, u, hu, hk, hsk, hSd⟩ := hS (insert b (q.support.image q.coeff))
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
      set s' := algebraMap D L s
      have hu0 : algebraMap B L u ≠ 0 := (hu.map (algebraMap B L)).ne_zero
      have hs'k : s' ^ k = algebraMap B L u := by
        rw [← map_pow, hsk]; rfl
      have hs'0 : s' ≠ 0 := by
        intro h
        apply hu0
        rw [← hs'k, h, zero_pow hk0]
      let E := IntermediateField.adjoin L₀ {s'}
      have hs'E : s' ∈ E := IntermediateField.mem_adjoin_simple_self _ _
      have hadj : ∀ x ∈ Algebra.adjoin B {s}, algebraMap D L x ∈ E := by
        intro x hx
        induction hx using Algebra.adjoin_induction with
        | mem x hx =>
          rw [Set.mem_singleton_iff.mp hx]
          exact hs'E
        | algebraMap r =>
          have : algebraMap D L (algebraMap B D r) = algebraMap L₀ L (algebraMap B L₀ r) := rfl
          rw [this]
          exact E.algebraMap_mem _
        | add x y _ _ hx hy => rw [map_add]; exact E.add_mem hx hy
        | mul x y _ _ hx hy => rw [map_mul]; exact E.mul_mem hx hy
      have hSE : ∀ d ∈ insert b (q.support.image q.coeff), algebraMap D L d ∈ E := by
        intro d hd
        obtain ⟨n, hn⟩ := hSd d hd
        have h := hadj _ hn
        rw [map_mul, map_pow] at h
        have : algebraMap D L d = (s' ^ n)⁻¹ * (s' ^ n * algebraMap D L d) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hs'0), one_mul]
        rw [this]
        exact E.mul_mem (E.inv_mem (pow_mem hs'E n)) h
      have hθE : θ ∈ E := by
        have : θ = algebraMap L₀ L (IntermediateField.AdjoinSimple.gen F θ) := rfl
        rw [this]
        exact E.algebraMap_mem _
      have hzE : z ∈ E := by
        have hq : Polynomial.eval₂ (algebraMap D L) θ q ∈ E := by
          rw [eval₂_eq_sum, Polynomial.sum_def]
          refine E.sum_mem fun i hi => E.mul_mem ?_ (pow_mem hθE _)
          exact hSE _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
        have : z = (algebraMap D L b)⁻¹ * (algebraMap D L b * z) := by
          rw [← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
        rw [this, hbq]
        exact E.mul_mem (E.inv_mem (hSE b (Finset.mem_insert_self _ _))) hq
      -- the étale step over `C₀`
      have : CharZero L₀ := inferInstance
      have hs'int : IsIntegral L₀ s' := by
        refine ⟨X ^ k - C (algebraMap B L₀ u), monic_X_pow_sub_C _ hk0, ?_⟩
        rw [eval₂_sub, eval₂_X_pow, eval₂_C, hs'k, sub_eq_zero]
        rfl
      have : FiniteDimensional L₀ E := IntermediateField.adjoin.finiteDimensional hs'int
      have : Algebra.IsIntegral L₀ E := Algebra.IsIntegral.of_finite L₀ E
      have : Algebra.IsSeparable L₀ E := Algebra.IsSeparable.of_integral L₀ E
      let pb := IntermediateField.adjoin.powerBasis hs'int
      have hgen : pb.gen ^ k = algebraMap C₀ E (algebraMap B C₀ u) := by
        rw [IntermediateField.adjoin.powerBasis_gen]
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow, IntermediateField.AdjoinSimple.coe_gen, hs'k]
        rfl
      have hk' : IsUnit (k : C₀) := by simpa using hk.map (algebraMap B C₀)
      have hu' : IsUnit (algebraMap B C₀ u) := hu.map _
      let zE : E := ⟨z, hzE⟩
      have hzB : IsIntegral B z := isIntegral_trans z hzD
      have hzC : IsIntegral C₀ zE := by
        obtain ⟨p, hpm, hp⟩ := hzB
        refine ⟨p.map (algebraMap B C₀), hpm.map _, ?_⟩
        apply Subtype.val_injective
        rw [eval₂_map]
        have h := Polynomial.hom_eval₂ p ((algebraMap C₀ E).comp (algebraMap B C₀))
          (algebraMap E L) zE
        exact h.trans hp
      have hmem := mem_adjoin_of_pow_eq_unit pb hk' hu' hgen hzC
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨p', hp'⟩ := hmem
      have hz' : z = algebraMap E L (aeval pb.gen p') := by
        rw [show aeval pb.gen p' = zE from hp']
        rfl
      rw [hz', aeval_eq_sum_range, map_sum]
      refine N.sum_mem fun i _ => ?_
      convert hN (p'.coeff i) (s ^ i) using 1
      rw [Algebra.smul_def, map_mul, map_pow, mul_comm, map_pow, IntermediateField.adjoin.powerBasis_gen]
      rfl
    · rw [Submodule.span_le]
      rintro _ ⟨c, -, rfl⟩
      have hc : IsIntegral B (c : L₀) := c.property
      have h : IsIntegral B (ψ₀ c) :=
        (isIntegral_algHom_iff (L₀.val.restrictScalars B) Subtype.val_injective).mpr hc
      exact h.tower_top
  have hfg : (integralClosure D L).toSubmodule.FG := by
    rw [heq]
    exact Submodule.fg_span (T.finite_toSet.image _)
  exact Module.Finite.iff_fg.mpr hfg

end KummerN2
end DartLean
