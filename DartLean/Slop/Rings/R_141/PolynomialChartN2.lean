module

public import DartLean.Slop.Excellence.N2Japanese
public import Aesop.BuiltinRules
public import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

@[expose] public section

/-!
# N-2 from local polynomial charts

* `integralClosure_le_span_of_descent` — **polynomial descent**: `B` a domain with fraction field
  `F`, `P = B[x_σ]`, `K = Frac P`, `L / K` generated (as a `K`-algebra) by a finite set `Θ` of
  elements integral over `B`. Then every `z ∈ L` integral over `P` lies in the `P`-span of
  `{y ∈ F(Θ) | y integral over B}`: with `C₀` the integral closure of `B` in `F(Θ)`, the map
  `C₀[x_σ] → L` is injective (the `x_σ` stay algebraically independent over the algebraic
  extension `C₀ / B`, `AlgebraicIndependent.extendScalars_of_isIntegral`), and `C₀[x_σ]` is normal
  with fraction field `L`.  No separability is needed: `Θ` need not be a single primitive element.
* `isN2_of_charts` — **gluing**: a domain `D` is N-2 if there are N-2
  domains `B_N → D` such that every finite subset of `D` is, after multiplication by some nonzero
  `c ∈ B_N`, contained in `B_N`, and such that for every maximal ideal `𝔪` of `D` there is an
  injective `φ : B_N[x_0, x_1, …] → D` extending `B_N → D` with `D ⊆ φ(P)_{φ(P) ∖ 𝔪}` (a
  *polynomial chart* at `𝔪`). The integral closure of `D` in `L` is then the `D`-span of the
  integral closure `C₀` of `B_N` in `F_N(Θ)`, for `Θ` a `K`-basis
  of `L` scaled to be integral over `B_N`: for `z` integral over `D`, the ideal
  `{d | d z ∈ D·C₀}` contains, for every `𝔪`, an element outside `𝔪` (descent in the chart at
  `𝔪`).
-/

noncomputable section

namespace DartLean
namespace R_141

open Polynomial

universe u v

/-- If `h` is monic over `D` and `s`, `s · hⱼ` lie in the image of `φ : A → D`, then the monic
polynomial `scaleRoots h s` (whose roots are `s` times those of `h`) lifts to a monic polynomial
over `A` of the same degree. -/
theorem exists_monic_lift_scaleRoots {A D : Type*} [CommRing A] [CommRing D] (φ : A →+* D)
    {h : D[X]} (hm : h.Monic) {s : D} (hs : s ∈ φ.range) (hc : ∀ j, s * h.coeff j ∈ φ.range) :
    ∃ q : A[X], q.map φ = h.scaleRoots s ∧ q.natDegree = h.natDegree ∧ q.Monic := by
  have hl : h.scaleRoots s ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    rw [coeff_scaleRoots]
    by_cases hj : j < h.natDegree
    · have : h.coeff j * s ^ (h.natDegree - j) = (s * h.coeff j) * s ^ (h.natDegree - j - 1) := by
        obtain ⟨e, he⟩ : ∃ e, h.natDegree - j = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
          (Nat.sub_pos_of_lt hj)).symm⟩
        rw [he, Nat.add_sub_cancel, pow_succ]
        ring
      rw [this]
      exact (φ.range.mul_mem (hc j) (φ.range.pow_mem hs _) : _)
    · rw [show h.natDegree - j = 0 by omega, pow_zero, mul_one]
      rcases eq_or_lt_of_le (not_lt.mp hj) with hj' | hj'
      · rw [← hj', hm.coeff_natDegree]
        exact ⟨1, map_one φ⟩
      · rw [coeff_eq_zero_of_natDegree_lt hj']
        exact ⟨0, map_zero φ⟩
  obtain ⟨q, hq, hqd, hqm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hl ((monic_scaleRoots_iff s).mpr hm)
  exact ⟨q, hq, hqd.trans (natDegree_scaleRoots h s), hqm⟩

open MvPolynomial in
/-- **Polynomial descent.** -/
theorem integralClosure_le_span_of_descent {σ : Type v} {B : Type u} [CommRing B] [IsDomain B]
    (F K L : Type*) [Field F] [Algebra B F] [IsFractionRing B F] [Field K]
    [Algebra (MvPolynomial σ B) K] [IsFractionRing (MvPolynomial σ B) K] [Field L]
    [Algebra (MvPolynomial σ B) L] [Algebra K L] [IsScalarTower (MvPolynomial σ B) K L]
    [Algebra B L] [IsScalarTower B (MvPolynomial σ B) L] [Algebra F L] [IsScalarTower B F L]
    (Θ : Finset L) (hΘ : Algebra.adjoin K (Θ : Set L) = ⊤) (hint : ∀ θ ∈ Θ, IsIntegral B θ)
    {z : L} (hz : IsIntegral (MvPolynomial σ B) z) :
    z ∈ Submodule.span (MvPolynomial σ B)
      {y : L | IsIntegral B y ∧ y ∈ IntermediateField.adjoin F (Θ : Set L)} := by
  classical
  set D := MvPolynomial σ B
  have hDL : Function.Injective (algebraMap D L) := by
    rw [IsScalarTower.algebraMap_eq D K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective D K)
  let L₀ := IntermediateField.adjoin F (Θ : Set L)
  have : FiniteDimensional F L₀ :=
    IntermediateField.finiteDimensional_adjoin fun θ hθ => (hint θ hθ).tower_top
  let C₀ := integralClosure B L₀
  have : IsIntegrallyClosed C₀ := integralClosure.isIntegrallyClosedOfFiniteExtension F
  let ψ₀ : C₀ →+* L := (algebraMap L₀ L).comp (algebraMap C₀ L₀)
  have hψ₀S : ∀ c : C₀, ψ₀ c ∈ {y : L | IsIntegral B y ∧ y ∈ L₀} := by
    intro c
    refine ⟨?_, (c : L₀).property⟩
    have hc : IsIntegral B (c : L₀) := c.property
    exact (isIntegral_algHom_iff (L₀.val.restrictScalars B) Subtype.val_injective).mpr hc
  -- the variables stay algebraically independent over the algebraic extension `L₀ / F`
  set xs : σ → L := fun i => algebraMap D L (X i)
  have haeval : (MvPolynomial.aeval xs : D →ₐ[B] L) = IsScalarTower.toAlgHom B D L :=
    MvPolynomial.algHom_ext fun i => (MvPolynomial.aeval_X _ _).trans rfl
  have hindB : AlgebraicIndependent B xs := by
    rw [algebraicIndependent_iff_injective_aeval, haeval]
    exact hDL
  have : Algebra.IsAlgebraic B F := IsLocalization.isAlgebraic F (nonZeroDivisors B)
  have hindF : AlgebraicIndependent F xs := hindB.extendScalars F
  have hind : AlgebraicIndependent L₀ xs := hindF.extendScalars L₀
  let R := MvPolynomial σ C₀
  let Ψ : R →+* L := (MvPolynomial.aeval xs : MvPolynomial σ L₀ →ₐ[L₀] L).toRingHom.comp
    (MvPolynomial.map (algebraMap C₀ L₀))
  have hΨinj : Function.Injective Ψ :=
    (show Function.Injective (MvPolynomial.aeval xs : MvPolynomial σ L₀ →ₐ[L₀] L) from hind).comp
      (MvPolynomial.map_injective _ Subtype.val_injective)
  have hΨC : ∀ c : C₀, Ψ (MvPolynomial.C c) = ψ₀ c := fun c =>
    (congrArg (MvPolynomial.aeval (R := L₀) xs) (MvPolynomial.map_C (algebraMap C₀ L₀) c)).trans
      (MvPolynomial.aeval_C xs _)
  have hΨX : ∀ i, Ψ (X i) = xs i := fun i =>
    (congrArg (MvPolynomial.aeval (R := L₀) xs) (MvPolynomial.map_X (algebraMap C₀ L₀) i)).trans
      (MvPolynomial.aeval_X xs i)
  let ιR : D →+* R := MvPolynomial.map (algebraMap B C₀)
  have hΨι : Ψ.comp ιR = algebraMap D L := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply, show ιR (MvPolynomial.C b) = MvPolynomial.C (algebraMap B C₀ b) from
        MvPolynomial.map_C _ _, hΨC]
      exact (show ψ₀ (algebraMap B C₀ b) = algebraMap B L b from rfl).trans
        (by rw [IsScalarTower.algebraMap_apply B D L, MvPolynomial.algebraMap_eq])
    · rw [RingHom.comp_apply, show ιR (X i) = X i from MvPolynomial.map_X _ _, hΨX]
  have hΨι' : ∀ d, Ψ (ιR d) = algebraMap D L d := fun d => congrArg (· d) hΨι
  have hΨmon : ∀ (α : σ →₀ ℕ) (c : C₀),
      Ψ (monomial α c) = algebraMap D L (monomial α 1) * ψ₀ c := by
    intro α c
    rw [show monomial α c = MvPolynomial.C c * ιR (monomial α 1) by
      rw [show ιR (monomial α 1) = monomial α 1 by
        rw [MvPolynomial.map_monomial, map_one], MvPolynomial.C_mul_monomial,
        mul_one], map_mul, hΨι', mul_comm, hΨC]
  let _ : Algebra R L := Ψ.toAlgebra
  let _ : Algebra D R := ιR.toAlgebra
  have : IsScalarTower D R L := .of_algebraMap_eq fun d => (congrArg (· d) hΨι).symm
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hΨinj
  have : IsIntegrallyClosed R := TauCeti.MvPolynomial.isIntegrallyClosed (σ := σ) (R := C₀)
  have : IsFractionRing R L := by
    refine IsFractionRing.of_field R L fun w => ?_
    have hw : w ∈ Algebra.adjoin K (Θ : Set L) := hΘ ▸ Algebra.mem_top
    suffices h : ∃ x y, algebraMap R L y ≠ 0 ∧ w = algebraMap R L x / algebraMap R L y by
      obtain ⟨x, y, -, h⟩ := h
      exact ⟨x, y, h⟩
    induction hw using Algebra.adjoin_induction with
    | mem θ hθ =>
      have hθ₀ : IsIntegral B (⟨θ, IntermediateField.subset_adjoin F _ hθ⟩ : L₀) :=
        (isIntegral_algHom_iff (L₀.val.restrictScalars B) Subtype.val_injective).mp (hint θ hθ)
      refine ⟨MvPolynomial.C ⟨_, hθ₀⟩, 1, by simp, ?_⟩
      rw [map_one, div_one]
      change θ = Ψ (MvPolynomial.C _)
      rw [hΨC]
      rfl
    | algebraMap k =>
      obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := D) k
      have h1 : ∀ d, algebraMap R L (ιR d) = algebraMap D L d := fun d => congrArg (· d) hΨι
      refine ⟨ιR p, ιR q, ?_, ?_⟩
      · rw [h1]
        exact (map_ne_zero_iff _ hDL).mpr (nonZeroDivisors.ne_zero hq)
      · rw [h1, h1, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    | add a b _ _ ha hb =>
      obtain ⟨xa, ya, hya, rfl⟩ := ha
      obtain ⟨xb, yb, hyb, rfl⟩ := hb
      refine ⟨xa * yb + xb * ya, ya * yb, by rw [map_mul]; exact mul_ne_zero hya hyb, ?_⟩
      simp only [map_add, map_mul]
      field_simp
    | mul a b _ _ ha hb =>
      obtain ⟨xa, ya, hya, rfl⟩ := ha
      obtain ⟨xb, yb, hyb, rfl⟩ := hb
      refine ⟨xa * xb, ya * yb, by rw [map_mul]; exact mul_ne_zero hya hyb, ?_⟩
      simp only [map_mul]
      field_simp
  have hzR : IsIntegral R z := hz.tower_top
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzR
  rw [r.as_sum, map_sum]
  refine Submodule.sum_mem _ fun α _ => ?_
  change Ψ _ ∈ _
  rw [hΨmon, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hψ₀S _))

open MvPolynomial in
/-- **N-2 from local polynomial charts.** -/
theorem isN2_of_charts {D : Type u} [CommRing D] [IsDomain D]
    {B : ℕ → Type u} [∀ N, CommRing (B N)] [∀ N, IsDomain (B N)] (β : ∀ N, B N →+* D)
    (hB : ∀ N, IsN2 (B N))
    (hcoeff : ∀ S : Finset D, ∃ N, ∃ c ∈ (β N).range, c ≠ 0 ∧ ∀ d ∈ S, c * d ∈ (β N).range)
    (hchart : ∀ N, ∀ m : Ideal D, m.IsMaximal → ∃ φ : MvPolynomial ℕ (B N) →+* D,
      Function.Injective φ ∧ φ.comp MvPolynomial.C = β N ∧
      ∀ d : D, ∃ p q, φ q ∉ m ∧ φ q * d = φ p) :
    IsN2 D := by
  classical
  intro K _ _ _ L _ _ _ _ hfin
  have : FiniteDimensional K L := hfin
  have hDL : Function.Injective (algebraMap D L) := by
    rw [IsScalarTower.algebraMap_eq D K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective D K)
  -- a `K`-basis of `L`, scaled to be integral over `D`
  let bK := Module.finBasis K L
  obtain ⟨y, hy0, hyint⟩ := exists_integral_multiples D K (Finset.univ.image bK)
  have hint : ∀ i, IsIntegral D (y • bK i) := fun i =>
    hyint _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  choose h hmon hroot using hint
  obtain ⟨N, c, hc, hc0, hcS⟩ :=
    hcoeff (Finset.univ.biUnion fun i => (h i).support.image (h i).coeff)
  let _ : Algebra (B N) D := (β N).toAlgebra
  let _ : Algebra (B N) L := ((algebraMap D L).comp (β N)).toAlgebra
  let _ : Algebra (B N) K := ((algebraMap D K).comp (β N)).toAlgebra
  have : IsScalarTower (B N) D L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (B N) K L :=
    .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply D K L (β N x)
  have hβ : Function.Injective (β N) := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal D
    obtain ⟨φ, hφ, hφC, -⟩ := hchart N m hm
    rw [← hφC]
    exact hφ.comp (MvPolynomial.C_injective ℕ (B N))
  have : FaithfulSMul (B N) L :=
    (faithfulSMul_iff_algebraMap_injective (B N) L).mpr (hDL.comp hβ)
  let F := FractionRing (B N)
  let _ : Algebra F L := FractionRing.liftAlgebra (B N) L
  have : IsScalarTower (B N) F L := FractionRing.isScalarTower_liftAlgebra (B N) L
  -- `θᵢ = c y bᵢ` is integral over `B N`
  have hlift : ∀ i, ∃ q : (B N)[X], q.map (β N) = (h i).scaleRoots c ∧
      q.natDegree = (h i).natDegree ∧ q.Monic := fun i =>
    exists_monic_lift_scaleRoots (β N) (hmon i) hc fun j => by
      by_cases hj0 : (h i).coeff j = 0
      · rw [hj0, mul_zero]; exact zero_mem _
      · exact hcS _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hj0)⟩)
  choose q hqmap _ hqmon using hlift
  set θ : Fin (Module.finrank K L) → L := fun i => algebraMap D L c * (y • bK i)
  have hθint : ∀ i, IsIntegral (B N) (θ i) := fun i => by
    refine ⟨q i, hqmon i, ?_⟩
    rw [show algebraMap (B N) L = (algebraMap D L).comp (β N) from rfl, ← Polynomial.eval₂_map,
      hqmap]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ (hroot i)
  set Θ : Finset L := Finset.univ.image θ
  have hΘint : ∀ t ∈ Θ, IsIntegral (B N) t := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
    exact hθint i
  have hΘ : Algebra.adjoin K (Θ : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [← bK.sum_repr v]
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ ?_ _
    have hcy : algebraMap D L (c * y) ≠ 0 := (map_ne_zero_iff _ hDL).mpr (mul_ne_zero hc0 hy0)
    have hb : bK i = algebraMap K L (algebraMap D K (c * y))⁻¹ * θ i := by
      rw [map_inv₀, ← IsScalarTower.algebraMap_apply, eq_inv_mul_iff_mul_eq₀ hcy]
      simp only [θ, Algebra.smul_def, map_mul]
      ring
    rw [hb]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  -- the span of the integral closure of `B N` in `F(Θ)`
  set Sset : Set L := {y : L | IsIntegral (B N) y ∧ y ∈ IntermediateField.adjoin F (Θ : Set L)}
  set NS : Submodule D L := Submodule.span D Sset
  have hkey : ∀ z : L, IsIntegral D z → z ∈ NS := by
    intro z hz
    by_contra hzN
    set I : Ideal D := NS.colon {z}
    have hI : I ≠ ⊤ := by
      intro hI
      have h1 : (1 : D) ∈ I := hI ▸ Submodule.mem_top
      exact hzN (by simpa using (Submodule.mem_colon.mp h1) z rfl)
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨φ, hφ, hφC, hloc⟩ := hchart N m hm
    set P := MvPolynomial ℕ (B N)
    let _ : Algebra P D := φ.toAlgebra
    let _ : Algebra P K := ((algebraMap D K).comp φ).toAlgebra
    let _ : Algebra P L := ((algebraMap D L).comp φ).toAlgebra
    have : IsScalarTower P D L := .of_algebraMap_eq fun _ => rfl
    have : IsScalarTower P K L :=
      .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply D K L (φ x)
    have : IsScalarTower (B N) P L := .of_algebraMap_eq fun x => by
      change algebraMap D L (β N x) = algebraMap D L (φ (MvPolynomial.C x))
      rw [← hφC]; rfl
    choose p q hq hpq using hloc
    have hPK : Function.Injective (algebraMap P K) :=
      (IsFractionRing.injective D K).comp hφ
    have : FaithfulSMul P K := (faithfulSMul_iff_algebraMap_injective P K).mpr hPK
    have hq0 : ∀ d, φ (q d) ≠ 0 := fun d h0 => hq d (by rw [h0]; exact m.zero_mem)
    have : IsFractionRing P K := by
      refine IsFractionRing.of_field P K fun w => ?_
      obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := D) w
      have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
      refine ⟨p x * q y, q x * p y, ?_⟩
      change _ = algebraMap D K (φ (p x * q y)) / algebraMap D K (φ (q x * p y))
      rw [map_mul φ, map_mul φ, ← hpq x, ← hpq y]
      have h1 : algebraMap D K (φ (q x)) ≠ 0 := by
        rw [map_ne_zero_iff _ (IsFractionRing.injective D K)]; exact hq0 x
      have h2 : algebraMap D K (φ (q y)) ≠ 0 := by
        rw [map_ne_zero_iff _ (IsFractionRing.injective D K)]; exact hq0 y
      have h3 : algebraMap D K y ≠ 0 := by
        rw [map_ne_zero_iff _ (IsFractionRing.injective D K)]; exact hy0
      simp only [map_mul]
      field_simp
    -- clear the denominators of a monic equation of `z` by an element outside `m`
    obtain ⟨h, hmon, hh⟩ := hz
    set Q : P := ∏ j ∈ Finset.range (h.natDegree + 1), q (h.coeff j)
    set t : D := φ Q
    have ht : t ∉ m := by
      have : t ∈ m.primeCompl := by
        simp only [t, Q, map_prod]
        exact Submonoid.prod_mem _ fun j _ => hq _
      exact this
    have htc : ∀ j, t * h.coeff j ∈ φ.range := by
      intro j
      by_cases hj : j ∈ Finset.range (h.natDegree + 1)
      · refine ⟨(∏ k ∈ (Finset.range (h.natDegree + 1)).erase j, q (h.coeff k)) * p (h.coeff j),
          ?_⟩
        simp only [t, Q, ← Finset.prod_erase_mul _ _ hj, map_mul, ← hpq]
        ring
      · rw [Finset.mem_range, not_lt] at hj
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        exact zero_mem _
    obtain ⟨q₀, hq₀, -, hq₀m⟩ := exists_monic_lift_scaleRoots φ hmon ⟨Q, rfl⟩ htc
    have htz : IsIntegral P (algebraMap D L t * z) := by
      refine ⟨q₀, hq₀m, ?_⟩
      rw [show algebraMap P L = (algebraMap D L).comp φ from rfl, ← Polynomial.eval₂_map, hq₀]
      exact Polynomial.scaleRoots_eval₂_eq_zero _ hh
    have hmem := integralClosure_le_span_of_descent F K L Θ hΘ hΘint htz
    have hmem' : algebraMap D L t * z ∈ NS :=
      Submodule.span_le_restrictScalars P D Sset hmem
    have htI : t ∈ I := by
      refine Submodule.mem_colon.mpr fun y hy => ?_
      rw [Set.mem_singleton_iff.mp hy, Algebra.smul_def]
      exact hmem'
    exact ht (hIm htI)
  -- finiteness
  let L₀ := IntermediateField.adjoin F (Θ : Set L)
  have : FiniteDimensional F L₀ :=
    IntermediateField.finiteDimensional_adjoin fun t ht => (hΘint t ht).tower_top
  have hC₀ : Module.Finite (B N) (integralClosure (B N) L₀) := hB N F L₀ inferInstance
  obtain ⟨T, hT⟩ := hC₀.fg_top
  let g : integralClosure (B N) L₀ →ₗ[B N] L :=
    (L₀.val.restrictScalars (B N)).toLinearMap ∘ₗ (integralClosure (B N) L₀).val.toLinearMap
  have hSg : Sset ⊆ Submodule.span D (g '' (T : Set _)) := by
    rintro y ⟨hy, hyL⟩
    have hy0 : IsIntegral (B N) (⟨y, hyL⟩ : L₀) :=
      (isIntegral_algHom_iff (L₀.val.restrictScalars (B N)) Subtype.val_injective).mp hy
    have h1 : y = g ⟨⟨y, hyL⟩, hy0⟩ := rfl
    have h2 : g ⟨⟨y, hyL⟩, hy0⟩ ∈ Submodule.span (B N) (g '' (T : Set _)) := by
      rw [← Submodule.map_span, hT]
      exact Submodule.mem_map_of_mem Submodule.mem_top
    rw [h1]
    exact Submodule.span_le_restrictScalars (B N) D _ h2
  have heq : (integralClosure D L).toSubmodule = Submodule.span D (g '' (T : Set _)) := by
    apply le_antisymm
    · intro z hz
      exact Submodule.span_le.mpr hSg (hkey z hz)
    · rw [Submodule.span_le]
      rintro _ ⟨c, -, rfl⟩
      have h : IsIntegral (B N) (g c) :=
        (isIntegral_algHom_iff (L₀.val.restrictScalars (B N)) Subtype.val_injective).mpr c.property
      exact h.tower_top
  have hfg : (integralClosure D L).toSubmodule.FG := by
    rw [heq]
    exact Submodule.fg_span (T.finite_toSet.image _)
  exact Module.Finite.iff_fg.mpr hfg

end R_141
end DartLean
