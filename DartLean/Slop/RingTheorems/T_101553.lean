module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Completion.HenselianGRingCompletion
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Excellence.N2Japanese
public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.Slop.RingTheorems.T_101553.Normal
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import TauCeti.RingTheory.AdicCompletion.Finite
public import TauCeti.RingTheory.Henselian.Basic

@[expose] public section

/-! # T_101553: complete local N-2 domains of dimension at most one are Noetherian

Finite normalization preserves completeness and the dimension bound. In the normal
case, Eisenstein and a normalized trace make the root ideals finitely generated.
An adic Baire argument then gives a principal ideal of definition. The maximal ideal
is principal by the determinant trick applied to the first root space.
-/

/-! ## Finite normalization

Adic completeness and dimension at most one pass to a finite birational extension with a
nonzero conductor, and Noetherianity descends back along it.
-/

namespace DartLean.T101553

open IsLocalRing

section FiniteNormalization

variable {R : Type*} [CommRing R]

/-- Two mutually cofinal ideal-power filtrations give the same adic completeness. -/
theorem isAdicComplete_of_cofinal {I J : Ideal R} [IsAdicComplete I R] (hIJ : I ≤ J)
    {k : ℕ} (hk : 1 ≤ k) (hJI : J ^ k ≤ I) : IsAdicComplete J R := by
  have hpow (n : ℕ) : J ^ (k * n) ≤ I ^ n := by
    rw [pow_mul]
    exact pow_le_pow_left' hJI n
  refine { toIsHausdorff := ⟨?_⟩, toIsPrecomplete := ⟨?_⟩ }
  · intro x hx
    apply IsHausdorff.haus' (I := I) x
    intro n
    have H := hx (k * n)
    simp only [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top] at H ⊢
    exact hpow n H
  · intro f hf
    have hs {i j : ℕ} (hij : i ≤ j) :
        f (k * i) ≡ f (k * j) [SMOD (I ^ i • (⊤ : Submodule R R))] := by
      have H := hf (Nat.mul_le_mul_left k hij)
      simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at H ⊢
      exact hpow i H
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) (M := R) inferInstance hs
    refine ⟨L, fun n => ?_⟩
    have h₁ := hf (show n ≤ k * n by simpa using Nat.mul_le_mul_right n hk)
    have h₂ := hL n
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h₁ h₂ ⊢
    rw [show f n - L = (f n - f (k * n)) + (f (k * n) - L) by abel]
    exact Ideal.add_mem _ h₁ (pow_le_pow_left' hIJ n h₂)

section Birational

variable [IsDomain R]
variable {B K : Type*} [CommRing B] [IsDomain B] [Algebra R B] [Module.Finite R B]
variable [Field K] [Algebra R K] [IsFractionRing R K] [Algebra B K] [IsScalarTower R B K]

omit [IsDomain B] in
/-- A finite birational extension has a common nonzero denominator. -/
theorem exists_conductor (hBK : Function.Injective (algebraMap B K)) :
    ∃ d : R, d ≠ 0 ∧ ∀ b : B, ∃ r : R,
      algebraMap R B r = algebraMap R B d * b := by
  classical
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := B)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R)
    (Finset.univ : Finset (Fin n)) (fun i => algebraMap B K (g i))
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp d.property, fun b => ?_⟩
  have H (b : B) : ∀ _ : b ∈ Submodule.span R (Set.range g),
      IsLocalization.IsInteger R ((d : R) • algebraMap B K b) := by
    intro hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hd i (Finset.mem_univ _)
    | zero => simp [IsLocalization.IsInteger]
    | add x y _ _ hx hy =>
      exact by simpa [map_add, smul_add] using IsLocalization.isInteger_add hx hy
    | smul a x _ hx =>
      change IsLocalization.IsInteger R ((d : R) • IsScalarTower.toAlgHom R B K (a • x))
      rw [map_smul, smul_comm (d : R) a]
      exact IsLocalization.isInteger_smul hx
  obtain ⟨r, hr⟩ := H b (by rw [hg]; trivial)
  refine ⟨r, hBK ?_⟩
  simpa [map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def] using hr

end Birational

section FiniteLocal

variable [IsLocalRing R] [IsDomain R]
variable {B : Type*} [CommRing B] [IsDomain B] [Algebra R B]
variable [Module.Finite R B] [IsLocalRing B]

omit [IsDomain R] in
/-- A finite local birational extension of a complete local domain is complete. -/
theorem isAdicComplete_of_conductor [IsAdicComplete (maximalIdeal R) R]
    (hf : Function.Injective (algebraMap R B)) {d : R} (hd : d ≠ 0)
    (hcond : ∀ b : B, ∃ r : R, algebraMap R B r = algebraMap R B d * b) :
    IsAdicComplete (maximalIdeal B) B := by
  let I := maximalIdeal R
  let J := I.map (algebraMap R B)
  have := IsPrecomplete.of_finite I B
  let f := Algebra.linearMap R B
  let ψ : B →ₗ[R] B := d • LinearMap.id
  let φ : B →ₗ[R] R := (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
    (ψ.codRestrict f.range (fun b => by simpa [f, ψ, Algebra.smul_def] using hcond b))
  have hφ (b : B) : f (φ b) = ψ b :=
    congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply _)
  have hinj : Function.Injective φ := by
    intro b c hbc
    have H := congrArg f hbc
    rw [hφ, hφ] at H
    change d • b = d • c at H
    rw [Algebra.smul_def, Algebra.smul_def] at H
    exact mul_left_cancel₀ (fun h => hd (hf (by simpa using h))) H
  have : IsHausdorff I B := by
    refine ⟨fun b hb => ?_⟩
    apply hinj
    rw [map_zero]
    apply IsHausdorff.haus' (I := I) (φ b)
    intro n
    have H := hb n
    simp only [SModEq.sub_mem, sub_zero] at H ⊢
    have H' := Submodule.mem_map_of_mem (f := φ) H
    rw [Submodule.map_smul'', Submodule.map_top] at H'
    exact (smul_mono_right (I ^ n) (show φ.range ≤ ⊤ from le_top)) H'
  have : IsAdicComplete I B := { toIsHausdorff := ‹_›, toIsPrecomplete := ‹_› }
  have : IsAdicComplete J B := (IsAdicComplete.map_algebraMap_iff (S := B) I B).mpr ‹_›
  have hc : (maximalIdeal B).comap (algebraMap R B) = I :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap R B) (fun x => Algebra.IsIntegral.isIntegral x) _)
  have hJ : J ≤ maximalIdeal B := Ideal.map_le_iff_le_comap.mpr hc.ge
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  have : Module.Finite (R ⧸ I) (B ⧸ J) := Module.Finite.of_restrictScalars_finite R _ _
  have : IsArtinianRing (B ⧸ J) := isArtinian_of_tower (R ⧸ I) inferInstance
  obtain ⟨n, hn⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient J
  exact isAdicComplete_of_cofinal hJ (Nat.succ_pos n)
    ((Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn)

omit [IsLocalRing R] [IsLocalRing B] in
/-- A finite birational extension of an at most one-dimensional domain has dimension at
most one, since every nonzero prime contracts to a nonzero prime. -/
theorem dimensionLEOne_of_conductor [Ring.DimensionLEOne R]
    (hf : Function.Injective (algebraMap R B)) {d : R} (hd : d ≠ 0)
    (hcond : ∀ b : B, ∃ r : R, algebraMap R B r = algebraMap R B d * b) :
    Ring.DimensionLEOne B := by
  refine ⟨fun {P} hP hprime => ?_⟩
  have hprime' : (P.comap (algebraMap R B)).IsPrime := hprime.comap _
  obtain ⟨b, hb, hb0⟩ : ∃ b ∈ P, b ≠ 0 := by
    simpa [eq_bot_iff, IsMemLE.le_iff_mem_imp_mem] using hP
  obtain ⟨r, hr⟩ := hcond b
  have hr0 : r ≠ 0 := by
    intro h
    have hdf : algebraMap R B d ≠ 0 := fun h' => hd (hf (by simpa using h'))
    exact (mul_ne_zero hdf hb0) (by simpa [h] using hr.symm)
  have hnonzero : P.comap (algebraMap R B) ≠ ⊥ := by
    intro he
    have hm : r ∈ P.comap (algebraMap R B) := by
      change algebraMap R B r ∈ P
      rw [hr]
      exact P.mul_mem_left _ hb
    rw [he] at hm
    exact hr0 (by simpa using hm)
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap R B)
    (fun x => Algebra.IsIntegral.isIntegral x) P (hprime'.isMaximal_of_ne_bot hnonzero)

end FiniteLocal

end FiniteNormalization

/-- A finite local extension of one-dimensional domains with a nonzero conductor
descends Noetherianity. Each nonzero ideal contains a principal ideal of the
extension, and its image modulo that principal ideal has finite length. -/
theorem isNoetherianRing_of_finite_normalization {R B : Type*}
    [CommRing R] [CommRing B] [IsDomain R] [IsDomain B] [IsLocalRing R] [IsLocalRing B]
    [Algebra R B] [IsLocalHom (algebraMap R B)] [Module.Finite R B]
    [IsNoetherianRing B] [Ring.KrullDimLE 1 B] (hf : Function.Injective (algebraMap R B))
    {d : R} (hd : d ≠ 0) (hcond : ∀ b : B, ∃ r : R, algebraMap R B r = algebraMap R B d * b) :
    IsNoetherianRing R := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hI : I = ⊥
  · exact hI ▸ Submodule.fg_bot
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff I).mp hI
  let f := Algebra.linearMap R B
  let a := algebraMap R B (y * d)
  let J : Ideal B := Ideal.span {a}
  let N := Submodule.map f I
  have ha : a ≠ 0 := fun h => (mul_ne_zero hy0 hd) (hf (h.trans (map_zero _).symm))
  have hlen : IsFiniteLength B (B ⧸ J) :=
    isFiniteLength_quotient_span_singleton B (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  have hlenR : IsFiniteLength R (B ⧸ J) := by
    rw [← Module.length_ne_top_iff, IsLocalRing.length_restrictScalars R B (B ⧸ J)]
    exact WithTop.mul_ne_top (Module.length_ne_top_iff.mpr hlen) Module.length_ne_top
  have : IsNoetherian R (B ⧸ J) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hlenR).1
  have hle : J.restrictScalars R ≤ N := by
    intro b hb
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp (show b ∈ J from hb)
    obtain ⟨r, hr⟩ := hcond v
    refine ⟨y * r, I.mul_mem_right _ hy, ?_⟩
    change algebraMap R B (y * r) = algebraMap R B (y * d) * v
    rw [map_mul, hr, map_mul, mul_assoc]
  apply Submodule.fg_of_fg_map_injective f hf
  let q := J.mkQ.restrictScalars R
  apply Submodule.fg_of_fg_map_of_fg_inf_ker q
  · exact IsNoetherian.noetherian _
  · change (N ⊓ q.ker).FG
    rw [show q.ker = J.restrictScalars R by ext; simp [q], inf_eq_right.mpr hle]
    exact (IsNoetherian.noetherian J).restrictScalars

end DartLean.T101553

namespace DartLean

open IsLocalRing

/-- A complete local N-2 domain of dimension at most one is Noetherian. -/
theorem T101553.isNoetherianRing {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [Ring.DimensionLEOne R] (hJ : P138.IsJapanese R) :
    IsNoetherianRing R := by
  let K := FractionRing R
  let B := ↥(integralClosure R K)
  have hN := IsN2.of_isJapanese hJ
  let : Module.Finite R B := hN.finite_integralClosure K
  have hf : Function.Injective (algebraMap R B) := FaithfulSMul.algebraMap_injective _ _
  let : HenselianLocalRing R := inferInstance
  let : IsLocalRing B := HenselianUC.isLocalRing_of_finite_of_henselianLocalRing R B
  have hcomap : (maximalIdeal B).comap (algebraMap R B) = maximalIdeal R :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap R B) (fun x => Algebra.IsIntegral.isIntegral x) _)
  let : IsLocalHom (algebraMap R B) := ((local_hom_tfae _).out 5 1).mp hcomap
  obtain ⟨d, hd, hc⟩ := T101553.exists_conductor (R := R) (K := K) (B := B) Subtype.val_injective
  let : IsAdicComplete (maximalIdeal B) B := T101553.isAdicComplete_of_conductor hf hd hc
  let : Ring.DimensionLEOne B := T101553.dimensionLEOne_of_conductor hf hd hc
  let : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension K
  let : IsNoetherianRing B := T101553.isNoetherianRing_normal
    ((P139.isJapanese_iff B).mpr ((isN2_iff_isJapanese B).mp (hN.of_moduleFinite (R := B))))
  exact T101553.isNoetherianRing_of_finite_normalization (B := B) hf hd hc

/-- The version of T_101553 with a dimension inequality. -/
theorem T_101553_le_one {R : Type u} [Ring R]
    (h : P_143 R ∧ P_138 R ∧ ringClassicalKrullDim R ≤ 1) : P_64.left R := by
  obtain ⟨hcomplete, ⟨hcomm, hdom, hJ⟩, hdim⟩ := h
  let : CommRing R := IsMulCommutative.instCommRing
  let : IsDomain R := hdom
  obtain ⟨hloc, hcomp⟩ := hcomplete.2
  let : IsLocalRing R := hloc
  let : IsAdicComplete (maximalIdeal R) R := hcomp
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by
    rw [← ringClassicalKrullDim_eq_ringKrullDim]
    exact_mod_cast hdim)
  let : Ring.DimensionLEOne R := dimensionLEOne_of_krullDimLE_one R
  exact T101553.isNoetherianRing hJ

/-- The dimension-one form of T_101553. -/
@[dart_ring_theorem]
theorem T_101553 {R : Type u} [Ring R]
    (h : P_143 R ∧ P_138 R ∧ ringClassicalKrullDim R = 1) : P_64.left R :=
  T_101553_le_one ⟨h.1, h.2.1, h.2.2.le⟩

end DartLean
