module

public import DartLean.Slop.Excellence.N2Japanese
public import DartLean.Slop.RingProperties.P_139.Def
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

/-! # A DVR centred on the closed point of a universally Japanese local domain

`J2LocalDomain.exists_dvr`: let `(B, 𝔪)` be a Noetherian local domain, not a field, which is universally
Japanese (`P_139`; e.g. complete), with fraction field `K`.  There is a finitely generated
`B`-subalgebra `B'' ⊆ K` and a prime `𝔓` of `B''` containing `𝔪 B''` with `B''_𝔓` a DVR.

Proof: write `𝔪 = (z₁, …, z_r)`, take a valuation ring `W ⊆ K` dominating `B` and `z = zᵢ ≠ 0` of
largest valuation, so `C₀ = B[zⱼ/z] ⊆ W` and `1/z ∉ W`.  `B''` = integral closure of `C₀` in `K`
(finite over `C₀`, as `C₀` is Japanese), normal Noetherian, `B'' ⊆ W` so `z` is not a unit of
`B''`, and `𝔪 B'' = z B''`.  A prime `𝔓` minimal over `z B''` has height one (Krull's principal
ideal theorem), so `B''_𝔓` is a one-dimensional normal Noetherian local domain: a DVR.
-/

universe u

namespace DartLean

namespace J2LocalDomain

open IsLocalRing

variable {B K : Type u} [CommRing B] [Field K] [Algebra B K] [IsFractionRing B K]

theorem isFractionRing_subalgebra (S : Subalgebra B K) : IsFractionRing S K :=
  IsFractionRing.of_field S K fun z => by
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    exact ⟨algebraMap B S x, algebraMap B S y, by simp [← IsScalarTower.algebraMap_apply]⟩

/-- The normalized blow-up chart gives a DVR, provided finite-type birational algebras
have finite normalization. -/
theorem exists_dvr_of_finite_normalization [IsDomain B] [IsNoetherianRing B] [IsLocalRing B]
    (hfinNorm : ∀ S : Subalgebra B K, Algebra.FiniteType B S →
      Module.Finite S (integralClosure S K))
    (hnf : ¬ IsField B) :
    ∃ B'' : Subalgebra B K, B''.FG ∧ ∃ 𝔓 : Ideal B'', ∃ _ : 𝔓.IsPrime,
      (maximalIdeal B).map (algebraMap B B'') ≤ 𝔓 ∧
      IsDiscreteValuationRing (Localization.AtPrime 𝔓) := by
  classical
  obtain ⟨g, hg⟩ := (maximalIdeal B).fg_of_isNoetherianRing
  set f := algebraMap B K with hf
  have hinj : Function.Injective f := IsFractionRing.injective B K
  have h𝔪 : maximalIdeal B ≠ ⊥ := fun h => hnf (isField_iff_maximalIdeal_eq.mpr h)
  have hne : (g.filter (· ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply h𝔪
    rw [← hg, Ideal.span_eq_bot]
    intro y hy
    simpa using h hy
  obtain ⟨W, hWB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  set v := W.valuation
  obtain ⟨z, hz, hzmax⟩ := Finset.exists_max_image (g.filter (· ≠ 0)) (fun y => v (f y)) hne
  rw [Finset.mem_filter] at hz
  have hz0 : f z ≠ 0 := (map_ne_zero_iff f hinj).mpr hz.2
  have hzm : z ∈ maximalIdeal B := hg ▸ Ideal.subset_span hz.1
  have hvz : v (f z) < 1 := by
    rw [← show ((⟨f z, hWB z⟩ : W) : K) = f z from rfl, ← W.valuation_lt_one_iff]
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (mem_maximalIdeal z).mp hzm (hloc.map_nonunit z hu)
  have hzinv : (f z)⁻¹ ∉ W := by
    rw [← W.valuation_le_one_iff, map_inv₀, not_le]
    exact one_lt_inv₀ ((Valuation.pos_iff v).mpr hz0) |>.mpr hvz
  have hq : ∀ y ∈ g, f y / f z ∈ W := by
    intro y hy
    rw [← W.valuation_le_one_iff, map_div₀]
    by_cases hy0 : y = 0
    · simp [hy0]
    exact div_le_one_of_le₀ (hzmax y (Finset.mem_filter.mpr ⟨hy, hy0⟩)) zero_le
  -- `C₀ = B[g/z] ⊆ W`
  set Q : Finset K := g.image fun y => f y / f z
  set C₀ := Algebra.adjoin B (Q : Set K)
  let WB : Subalgebra B K :=
    { toSubsemiring := W.toSubring.toSubsemiring
      algebraMap_mem' := hWB }
  have hC₀W : C₀ ≤ WB := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hq y hy
  have hC₀ft : Algebra.FiniteType B C₀ := by
    rw [← Subalgebra.fg_iff_finiteType]; exact ⟨Q, rfl⟩
  have : IsFractionRing C₀ K := isFractionRing_subalgebra C₀
  have hfin : Module.Finite C₀ (integralClosure C₀ K) := hfinNorm C₀ hC₀ft
  -- `B''` = the integral closure of `C₀`
  set B'' : Subalgebra B K := (integralClosure C₀ K).restrictScalars B
  have hmemB'' : ∀ x : K, x ∈ B'' ↔ IsIntegral C₀ x := fun x => Iff.rfl
  have hC₀B'' : ∀ x ∈ C₀, x ∈ B'' := fun x hx =>
    (hmemB'' x).mpr (isIntegral_algebraMap (x := (⟨x, hx⟩ : C₀)))
  have hB''W : ∀ x ∈ B'', x ∈ W := by
    intro x hx
    obtain ⟨p, hpm, hp⟩ := (hmemB'' x).mp hx
    let φ : C₀ →+* W := (Subalgebra.inclusion hC₀W).toRingHom
    have hφ : (algebraMap W K).comp φ = algebraMap C₀ K := rfl
    have hW : IsIntegral W x := ⟨p.map φ, hpm.map φ, by rw [Polynomial.eval₂_map, hφ]; exact hp⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hW
    rw [← hy]; exact y.property
  have hB''fg : B''.FG := by
    obtain ⟨w, hw⟩ := hfin.fg_top
    refine ⟨Q ∪ w.image (fun x : integralClosure C₀ K => (x : K)), le_antisymm ?_ ?_⟩
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
      · exact hC₀B'' x (Algebra.subset_adjoin h)
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h; exact y.property
    · intro x hx
      have hmem : (⟨x, hx⟩ : integralClosure C₀ K) ∈ Submodule.span C₀ (w : Set _) :=
        hw ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun (y : integralClosure C₀ K) _ => (y : K) ∈
        Algebra.adjoin B ((Q ∪ w.image (fun x : integralClosure C₀ K => (x : K)) : Finset K) :
          Set K)) ?_ ?_ ?_ ?_ hmem
      · intro y hy
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)))
      · exact Subalgebra.zero_mem _
      · intro a b _ _ ha hb; exact Subalgebra.add_mem _ ha hb
      · intro c y _ hy
        have hsub : (Q : Set K) ⊆
            ((Q ∪ w.image (fun x : integralClosure C₀ K => (x : K)) : Finset K) : Set K) := by
          intro t ht
          exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp ht))
        have hc := Algebra.adjoin_mono (R := B) hsub c.property
        exact Subalgebra.mul_mem _ hc hy
  refine ⟨B'', hB''fg, ?_⟩
  -- the ring `B''`
  have : Algebra.FiniteType B B'' := (Subalgebra.fg_iff_finiteType B'').mp hB''fg
  have : IsNoetherianRing B'' := Algebra.FiniteType.isNoetherianRing B B''
  have : IsIntegrallyClosed B'' :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (R := C₀) (L := K) K
  set z' : B'' := algebraMap B B'' z
  have hz'K : (z' : K) = f z := rfl
  have hz'0 : z' ≠ 0 := fun h => hz0 (by rw [← hz'K, h]; rfl)
  have hspan : Ideal.span {z'} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨u, hu'⟩ := hu.exists_right_inv
    apply hzinv
    have h1 : f z * (u : K) = 1 := by rw [← hz'K]; exact_mod_cast congrArg Subtype.val hu'
    rw [(mul_eq_one_iff_inv_eq₀ hz0).mp h1]
    exact hB''W _ u.property
  obtain ⟨M, hM, hzM⟩ := Ideal.exists_le_maximal _ hspan
  obtain ⟨𝔓, h𝔓min, -⟩ := Ideal.exists_minimalPrimes_le hzM
  have h𝔓 : 𝔓.IsPrime := h𝔓min.1.1
  refine ⟨𝔓, h𝔓, ?_, ?_⟩
  · -- `𝔪 B'' ⊆ z B'' ⊆ 𝔓`
    refine le_trans ?_ h𝔓min.1.2
    rw [← hg, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    refine ⟨⟨f y / f z, hC₀B'' _ (Algebra.subset_adjoin (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ hy)))⟩, ?_⟩
    apply Subtype.ext
    change f y / f z * f z = f y
    rw [div_mul_cancel₀ _ hz0]
  · -- `B''_𝔓` is a DVR
    have hht : 𝔓.height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {z'}) 𝔓 h𝔓min
    set L := Localization.AtPrime 𝔓
    have : IsIntegrallyClosed L :=
      isIntegrallyClosed_of_isLocalization L 𝔓.primeCompl 𝔓.primeCompl_le_nonZeroDivisors
    have hdim : Ring.KrullDimLE 1 L := by
      rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height 𝔓 L]
      exact_mod_cast hht
    have : Ring.DimensionLEOne L := ⟨fun hne hp => hp.isMaximal_of_ne_bot hne⟩
    have hDD : IsDedekindDomain L := {}
    have hnfL : ¬ IsField L := by
      intro hfield
      have hm := (isField_iff_maximalIdeal_eq.mp hfield)
      have hz𝔓 : z' ∈ 𝔓 := h𝔓min.1.2 (Ideal.mem_span_singleton_self z')
      have : algebraMap B'' L z' ∈ maximalIdeal L := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hz𝔓
      rw [hm, Ideal.mem_bot] at this
      exact hz'0 ((IsLocalization.injective L 𝔓.primeCompl_le_nonZeroDivisors) (by simpa))
    exact ((IsDiscreteValuationRing.TFAE L hnfL).out 3 1).mp hDD

/-- A universally Japanese Noetherian local domain that is not a field has a finite-type
birational chart with a DVR over its closed point. -/
theorem exists_dvr [IsDomain B] [IsNoetherianRing B] [IsLocalRing B] (hB : P_139 B)
    (hnf : ¬ IsField B) :
    ∃ B'' : Subalgebra B K, B''.FG ∧ ∃ 𝔓 : Ideal B'', ∃ _ : 𝔓.IsPrime,
      (maximalIdeal B).map (algebraMap B B'') ≤ 𝔓 ∧
      IsDiscreteValuationRing (Localization.AtPrime 𝔓) := by
  refine exists_dvr_of_finite_normalization (fun S hft => ?_) hnf
  have : IsFractionRing S K := isFractionRing_subalgebra S
  exact (IsN2.of_isJapanese (hB.2 S hft inferInstance)).finite_integralClosure K

end J2LocalDomain

end DartLean
