module

public import DartLean.Slop.Valuation.RankOneComplete
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Topology

@[expose] public section

/-!
# The `ϖ`-adic completion of an archimedean valuation ring

Let `O` be a valuation ring and `ϖ ∈ 𝔪_O` nonzero such that `O` is *archimedean for `ϖ`*: every
nonzero `r` divides a power of every nonunit (`ArchData`; for `O = V(x)` with `dim V ≤ 1` this is
the rank-one condition).  The `ϖ`-adic completion `Ô = AdicCompletion (ϖ) O` is then:

* `ArchData.exists_eq_mul_unit` — every nonzero element is (the image of) an element of `O` times
  a unit (Newton/Hensel-free: approximate to precision `ϖⁿ⁺¹` and use `1 + ϖÔ ⊆ Ô×`);
* a domain (`ArchData.isDomain`) and a valuation ring (`ArchData.valuationRing`) of Krull
  dimension `≤ 1` (`ArchData.krullDimLE`), with `O → Ô` injective.

With `N = Frac Ô` and `compSubring ϖ ⊆ N` the corresponding valuation subring we get
`ArchData.isRankOneComplete`, and for any fraction field `F` of `O` mapping compatibly to `N`:
`ArchData.algebraMap_mem_iff` (`Ô ∩ F = O`), `ArchData.dense` (`F` is dense in `N`) and
`ArchData.exists_eq_div_mul_unit` (every nonzero element of `N` is `a/b · unit` with `a, b ∈ O`).
This is the cheapest construction of the completion `F̂`: no topology, no
`Valued`.
-/

universe u

namespace DartLean

open IsLocalRing

variable {O : Type u} [CommRing O] [IsDomain O] [ValuationRing O]

/-- `O` is archimedean for the nonzero nonunit `ϖ`. -/
structure ArchData (ϖ : O) : Prop where
  ne_zero : ϖ ≠ 0
  mem : ϖ ∈ maximalIdeal O
  arch : ∀ z r : O, z ∈ maximalIdeal O → r ≠ 0 → ∃ k : ℕ, r ∣ z ^ k

/-- The `ϖ`-adic completion of `O`. -/
abbrev AdicCompl (ϖ : O) : Type u := AdicCompletion (Ideal.span {ϖ}) O

namespace ArchData

variable {ϖ : O} (D : ArchData ϖ)

local notation "ι₀" => algebraMap O (AdicCompl ϖ)

include D

theorem isHausdorff : IsHausdorff (Ideal.span {ϖ}) O := by
  refine ⟨fun x hx => ?_⟩
  by_contra hx0
  obtain ⟨k, hk⟩ := D.arch ϖ x D.mem hx0
  have h1 := (smodEq_span_pow_iff ϖ x 0 (k + 1)).1 (hx (k + 1))
  rw [sub_zero] at h1
  obtain ⟨c, hc⟩ := h1.trans hk
  have h2 : ϖ * c = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero k D.ne_zero)
    linear_combination hc.symm
  exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 D.mem)) (IsUnit.of_mul_eq_one _ h2)

theorem algebraMap_injective : Function.Injective ι₀ := by
  have := D.isHausdorff
  intro a b h
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply] at h
  simpa using AdicCompletion.of_injective _ _ h

omit [IsDomain O] [ValuationRing O] D in
/-- Approximation to precision `ϖⁿ`. -/
theorem approx (a : AdicCompl ϖ) (n : ℕ) :
    ∃ a₀ : O, ∃ b : AdicCompl ϖ, a = ι₀ a₀ + ι₀ (ϖ ^ n) * b := by
  obtain ⟨a₀, ha₀⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span {ϖ}) O n a)
  have hker : a - AdicCompletion.of _ O a₀ ∈
      (Ideal.span {ϖ} ^ n • ⊤ : Submodule O (AdicCompl ϖ)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton ϖ), LinearMap.mem_ker, map_sub,
      AdicCompletion.eval_of, Submodule.mkQ_apply, ← ha₀, sub_self]
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hker
  obtain ⟨b, -, hb⟩ := hker
  refine ⟨a₀, b, ?_⟩
  rw [Algebra.smul_def] at hb
  rw [hb, AdicCompletion.algebraMap_apply]
  simp

omit [IsDomain O] [ValuationRing O] D in
theorem isAdicComplete : IsAdicComplete (Ideal.span {ι₀ ϖ}) (AdicCompl ϖ) := by
  have := AdicCompletion.isAdicComplete_self (Ideal.span {ϖ}) (Submodule.fg_span_singleton ϖ)
  rwa [Ideal.map_span, Set.image_singleton] at this

omit [IsDomain O] [ValuationRing O] D in
theorem isUnit_one_add (b : AdicCompl ϖ) : IsUnit (1 + ι₀ ϖ * b) := by
  have := (ArchData.isAdicComplete (ϖ := ϖ))
  have h := IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self (ι₀ ϖ))
  rw [add_comm]
  exact Ring.mem_jacobson_iff.1 h b

theorem nontrivial : Nontrivial (AdicCompl ϖ) := D.algebraMap_injective.nontrivial

omit [IsDomain O] [ValuationRing O] D in
theorem eq_zero_of_dvd (a : AdicCompl ϖ) (h : ∀ n, ι₀ ϖ ^ n ∣ a) : a = 0 := by
  have := (ArchData.isAdicComplete (ϖ := ϖ))
  exact IsHausdorff.haus this.toIsHausdorff a fun n =>
    (smodEq_span_pow_iff _ a 0 n).2 (by simpa using h n)

theorem not_isUnit : ¬ IsUnit (ι₀ ϖ) := by
  intro hu
  have := D.nontrivial
  exact one_ne_zero (ArchData.eq_zero_of_dvd (1 : AdicCompl ϖ) fun n => (hu.pow n).dvd)

omit D in
/-- Every nonzero element of the completion is an element of `O` times a unit. -/
theorem exists_eq_mul_unit (a : AdicCompl ϖ) (ha : a ≠ 0) :
    ∃ a₀ : O, a₀ ≠ 0 ∧ ∃ u : AdicCompl ϖ, IsUnit u ∧ a = ι₀ a₀ * u := by
  have : ∃ n, ¬ ι₀ ϖ ^ n ∣ a := by
    by_contra h
    exact ha (ArchData.eq_zero_of_dvd a fun n => not_not.1 fun h' => h ⟨n, h'⟩)
  obtain ⟨n, hn⟩ := this
  obtain ⟨a₀, b, hab⟩ := ArchData.approx a (n + 1)
  have hnd : ¬ ϖ ^ n ∣ a₀ := by
    rintro ⟨c, hc⟩
    apply hn
    rw [hab, hc]
    exact ⟨ι₀ c + ι₀ ϖ * b, by simp only [map_mul, map_pow]; ring⟩
  obtain ⟨m, hm⟩ : a₀ ∣ ϖ ^ n := (ValuationRing.dvd_total a₀ (ϖ ^ n)).resolve_right hnd
  refine ⟨a₀, fun h0 => hnd (h0 ▸ dvd_zero _), 1 + ι₀ ϖ * (ι₀ m * b),
    ArchData.isUnit_one_add _, ?_⟩
  rw [hab, pow_succ, map_mul, hm, map_mul]
  ring

theorem isDomain : IsDomain (AdicCompl ϖ) := by
  have := D.nontrivial
  have : NoZeroDivisors (AdicCompl ϖ) := ⟨fun {a b} hab => by
    rcases eq_or_ne a 0 with h | ha
    · exact Or.inl h
    rcases eq_or_ne b 0 with h | hb
    · exact Or.inr h
    exfalso
    obtain ⟨a₀, ha₀, u, hu, rfl⟩ := ArchData.exists_eq_mul_unit a ha
    obtain ⟨b₀, hb₀, v, hv, rfl⟩ := ArchData.exists_eq_mul_unit b hb
    have h1 : ι₀ (a₀ * b₀) * (u * v) = 0 := by rw [map_mul]; linear_combination hab
    have h2 : ι₀ (a₀ * b₀) = 0 := (hu.mul hv).mul_left_eq_zero.1 h1
    exact mul_ne_zero ha₀ hb₀ (D.algebraMap_injective (by rw [h2, map_zero]))⟩
  exact NoZeroDivisors.to_isDomain _

theorem valuationRing : @ValuationRing (AdicCompl ϖ) _ D.isDomain := by
  let _ := D.isDomain
  refine { cond' := fun a b => ?_ }
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, Or.inr (by simp)⟩
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨0, Or.inl (by simp)⟩
  obtain ⟨a₀, -, u, hu, rfl⟩ := ArchData.exists_eq_mul_unit a ha
  obtain ⟨b₀, -, v, hv, rfl⟩ := ArchData.exists_eq_mul_unit b hb
  have hu' := hu.mul_val_inv
  have hv' := hv.mul_val_inv
  rcases ValuationRing.dvd_total a₀ b₀ with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨↑hu.unit⁻¹ * ι₀ m * v, Or.inl ?_⟩
    rw [hm, map_mul]
    linear_combination (ι₀ a₀ * ι₀ m * v) * hu'
  · refine ⟨↑hv.unit⁻¹ * ι₀ m * u, Or.inr ?_⟩
    rw [hm, map_mul]
    linear_combination (ι₀ b₀ * ι₀ m * u) * hv'

theorem arch_compl (z r : AdicCompl ϖ) (hz : ¬ IsUnit z) (hr : r ≠ 0) : ∃ k, r ∣ z ^ k := by
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨1, by simp⟩
  obtain ⟨z₀, -, u, hu, rfl⟩ := ArchData.exists_eq_mul_unit z hz0
  obtain ⟨r₀, hr₀, v, hv, rfl⟩ := ArchData.exists_eq_mul_unit r hr
  have hz₀ : z₀ ∈ maximalIdeal O := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro h
    exact hz ((h.map ι₀).mul hu)
  obtain ⟨k, c, hc⟩ := D.arch z₀ r₀ hz₀ hr₀
  have hv' := hv.mul_val_inv
  refine ⟨k, ↑hv.unit⁻¹ * ι₀ c * u ^ k, ?_⟩
  rw [mul_pow, ← map_pow, hc, map_mul]
  linear_combination (-(ι₀ r₀ * ι₀ c * u ^ k)) * hv'

theorem krullDimLE : Ring.KrullDimLE 1 (AdicCompl ϖ) := by
  let _ := D.isDomain
  let _ := D.valuationRing
  refine Ring.KrullDimLE.mk₁ fun P hP => ?_
  by_cases h : P = ⊥
  · left
    rw [IsDomain.minimalPrimes_eq_singleton_bot, h]
    rfl
  · right
    obtain ⟨r, hrP, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have hle : maximalIdeal (AdicCompl ϖ) ≤ P := fun z hz => by
      obtain ⟨k, c, hc⟩ := D.arch_compl z r (mem_nonunits_iff.1 ((mem_maximalIdeal z).1 hz)) hr0
      exact hP.mem_of_pow_mem k (hc ▸ P.mul_mem_right c hrP)
    rw [le_antisymm (le_maximalIdeal hP.ne_top) hle]
    exact maximalIdeal.isMaximal _

omit D

section Field

variable (ϖ) [IsDomain (AdicCompl ϖ)] [ValuationRing (AdicCompl ϖ)]

local notation "φ" => algebraMap (AdicCompl ϖ) (FractionRing (AdicCompl ϖ))

/-- The valuation subring `Ô ⊆ Frac Ô`. -/
noncomputable def compSubring : ValuationSubring (FractionRing (AdicCompl ϖ)) :=
  (ValuationRing.valuation (AdicCompl ϖ) (FractionRing (AdicCompl ϖ))).valuationSubring

variable {ϖ}

omit [IsDomain O] [ValuationRing O] in
theorem mem_compSubring {x : FractionRing (AdicCompl ϖ)} :
    x ∈ compSubring ϖ ↔ ∃ a : AdicCompl ϖ, φ a = x := by
  rw [← ValuationRing.mem_integer_iff]
  rfl

omit [IsDomain O] [ValuationRing O] in
theorem algebraMap_mem_compSubring (a : AdicCompl ϖ) : φ a ∈ compSubring ϖ :=
  mem_compSubring.2 ⟨a, rfl⟩

variable (ϖ) in
/-- `Ô ≅ compSubring ϖ`. -/
noncomputable def compEquiv : AdicCompl ϖ ≃+* compSubring ϖ :=
  RingEquiv.ofBijective ((algebraMap _ _).codRestrict (compSubring ϖ) algebraMap_mem_compSubring)
    ⟨fun a b h => IsFractionRing.injective (AdicCompl ϖ) (FractionRing (AdicCompl ϖ))
      (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
        obtain ⟨a, rfl⟩ := mem_compSubring.1 hx
        exact ⟨a, rfl⟩⟩

omit [IsDomain O] [ValuationRing O] in
theorem compEquiv_apply (a : AdicCompl ϖ) : (compEquiv ϖ a : FractionRing (AdicCompl ϖ)) = φ a :=
  rfl

include D

omit [IsDomain (AdicCompl ϖ)] [ValuationRing (AdicCompl ϖ)] in
theorem algebraMap_ne_zero : φ (ι₀ ϖ) ≠ 0 := by
  rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _), map_eq_zero_iff _ D.algebraMap_injective]
  exact D.ne_zero

theorem inv_notMem : (φ (ι₀ ϖ))⁻¹ ∉ compSubring ϖ := by
  intro h
  obtain ⟨c, hc⟩ := mem_compSubring.1 h
  apply D.not_isUnit
  refine IsUnit.of_mul_eq_one c (IsFractionRing.injective (AdicCompl ϖ) (FractionRing (AdicCompl ϖ)) ?_)
  rw [map_mul, hc, map_one, mul_inv_cancel₀ D.algebraMap_ne_zero]

/-- **ii.** The completion is a complete rank-one valuation subring. -/
theorem isRankOneComplete : IsRankOneComplete (compSubring ϖ) := by
  refine ⟨?_, compEquiv ϖ (ι₀ ϖ), ?_, ?_, ?_⟩
  · have := D.krullDimLE
    exact ⟨(le_of_eq (ringKrullDim_eq_of_ringEquiv (compEquiv ϖ)).symm).trans this.krullDim_le⟩
  · intro h
    exact D.algebraMap_ne_zero (by rw [← compEquiv_apply, h]; rfl)
  · rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact D.not_isUnit (by simpa using hu.map (compEquiv ϖ).symm)
  · have h := (IsAdicComplete.congr_ringEquiv (Ideal.span {ι₀ ϖ}) (compEquiv ϖ)).2 (ArchData.isAdicComplete (ϖ := ϖ))
    rwa [Ideal.map_span, Set.image_singleton] at h

variable {F : Type u} [Field F] [Algebra O F] [IsFractionRing O F]
  [Algebra F (FractionRing (AdicCompl ϖ))]

/-- **`Ô ∩ F = O`.** -/
theorem algebraMap_mem_iff
    (hι : ∀ a : O, algebraMap F (FractionRing (AdicCompl ϖ)) (algebraMap O F a) = φ (ι₀ a))
    (f : F) : algebraMap F _ f ∈ compSubring ϖ ↔ ∃ a : O, algebraMap O F a = f := by
  constructor
  · intro hf
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) f
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbF : algebraMap O F b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).2 hb0
    rcases ValuationRing.dvd_total b a with ⟨c, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨c, by rw [map_mul, mul_div_cancel_left₀ _ hbF]⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · exact ⟨0, by simp⟩
    have haF : algebraMap O F a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).2 ha0
    have hm0 : m ≠ 0 := by rintro rfl; exact hb0 (by simp)
    have hmF : algebraMap O F m ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).2 hm0
    have hfe : algebraMap O F a / algebraMap O F (a * m) = (algebraMap O F m)⁻¹ := by
      rw [map_mul]; field_simp
    by_cases hmu : IsUnit m
    · exact ⟨↑hmu.unit⁻¹, by
        rw [hfe]
        exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, hmu.val_inv_mul, map_one])⟩
    exfalso
    rw [hfe, map_inv₀, hι] at hf
    obtain ⟨c, hc⟩ := mem_compSubring.1 hf
    have hmφ : φ (ι₀ m) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _),
        map_eq_zero_iff _ D.algebraMap_injective]
      exact hm0
    have hu : IsUnit (ι₀ m) := IsUnit.of_mul_eq_one c
      (IsFractionRing.injective (AdicCompl ϖ) (FractionRing (AdicCompl ϖ))
        (by rw [map_mul, hc, map_one, mul_inv_cancel₀ hmφ]))
    obtain ⟨k, hk⟩ := D.arch m ϖ ((mem_maximalIdeal m).2 hmu) D.ne_zero
    exact D.not_isUnit (isUnit_of_dvd_unit (map_dvd ι₀ hk) (hu.pow k))
  · rintro ⟨a, rfl⟩
    rw [hι]
    exact algebraMap_mem_compSubring _

omit [IsFractionRing O F] in
/-- **Density of `F` in `N = Frac Ô`.** -/
theorem dense
    (hι : ∀ a : O, algebraMap F (FractionRing (AdicCompl ϖ)) (algebraMap O F a) = φ (ι₀ a))
    (z ε : FractionRing (AdicCompl ϖ)) (hε : ε ≠ 0) :
    ∃ f : F, (z - algebraMap F _ f) / ε ∈ compSubring ϖ := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := AdicCompl ϖ) z
  obtain ⟨e₁, e₂, he₂, rfl⟩ := IsFractionRing.div_surjective (A := AdicCompl ϖ) ε
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have he₂0 : e₂ ≠ 0 := nonZeroDivisors.ne_zero he₂
  have he₁0 : e₁ ≠ 0 := by rintro rfl; exact hε (by simp)
  obtain ⟨b₀, hb₀, u, hu, rfl⟩ := ArchData.exists_eq_mul_unit b hb0
  obtain ⟨e₀, he₀, u₁, hu₁, rfl⟩ := ArchData.exists_eq_mul_unit e₁ he₁0
  obtain ⟨k, t, ht⟩ := D.arch ϖ (b₀ * e₀) D.mem (mul_ne_zero hb₀ he₀)
  obtain ⟨c₀, y, hy⟩ := ArchData.approx (ϖ := ϖ) (a * ↑hu.unit⁻¹) k
  have hinj := IsFractionRing.injective (AdicCompl ϖ) (FractionRing (AdicCompl ϖ))
  have hne : ∀ x : O, x ≠ 0 → φ (ι₀ x) ≠ 0 := fun x hx => by
    rw [ne_eq, map_eq_zero_iff _ hinj, map_eq_zero_iff _ D.algebraMap_injective]; exact hx
  have hune : ∀ w : AdicCompl ϖ, IsUnit w → φ w ≠ 0 := fun w hw => (hw.map φ).ne_zero
  have ha : a = (ι₀ c₀ + ι₀ b₀ * ι₀ e₀ * ι₀ t * y) * u := by
    have h1 : a = a * ↑hu.unit⁻¹ * u := by
      rw [mul_assoc, hu.val_inv_mul, mul_one]
    rw [h1, hy, ht, map_mul, map_mul]
  have hinv : φ ↑hu₁.unit⁻¹ = (φ u₁)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, hu₁.val_inv_mul, map_one])
  refine ⟨algebraMap O F c₀ / algebraMap O F b₀, mem_compSubring.2 ⟨y * ι₀ t * e₂ * ↑hu₁.unit⁻¹, ?_⟩⟩
  rw [map_div₀, hι, hι, ha]
  simp only [map_mul, map_add, hinv]
  have := hne b₀ hb₀
  have := hne e₀ he₀
  have := hune u hu
  have := hune u₁ hu₁
  have : φ e₂ ≠ 0 := by rw [ne_eq, map_eq_zero_iff _ hinj]; exact he₂0
  field_simp
  ring

omit [ValuationRing (AdicCompl ϖ)] in
/-- Every nonzero element of `N = Frac Ô` is `a/b` times a unit of `Ô`, with `a, b ∈ O`. -/
theorem exists_eq_div_mul_unit (z : FractionRing (AdicCompl ϖ)) (hz : z ≠ 0) :
    ∃ a b : O, a ≠ 0 ∧ b ≠ 0 ∧ ∃ u : AdicCompl ϖ, IsUnit u ∧ z = φ (ι₀ a) / φ (ι₀ b) * φ u := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := AdicCompl ϖ) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; exact hz (by simp)
  obtain ⟨a₀, ha₀, u, hu, rfl⟩ := ArchData.exists_eq_mul_unit a ha0
  obtain ⟨b₀, hb₀, v, hv, rfl⟩ := ArchData.exists_eq_mul_unit b hb0
  have hinj := IsFractionRing.injective (AdicCompl ϖ) (FractionRing (AdicCompl ϖ))
  have hinv : φ ↑hv.unit⁻¹ = (φ v)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, hv.val_inv_mul, map_one])
  refine ⟨a₀, b₀, ha₀, hb₀, u * ↑hv.unit⁻¹, hu.mul (Units.isUnit _), ?_⟩
  simp only [map_mul, hinv]
  have : φ (ι₀ b₀) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ hinj, map_eq_zero_iff _ D.algebraMap_injective]; exact hb₀
  have : φ v ≠ 0 := (hv.map φ).ne_zero
  field_simp

end Field

end ArchData

end DartLean
