module

public import DartLean.Slop.RingProperties.P_139.Meta
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Finiteness.Quotient

@[expose] public section

/-! # A universally Japanese ring whose power series ring is not universally Japanese

Let `K = AlgebraicClosure 𝔽₂` and let `R ⊆ ∏_ℕ K` be the ring of sequences that are eventually
constant with tail value in `𝔽₂`, i.e. `R = 𝔽₂·1 ⊕ K^(ℕ)`.

* `R` is von Neumann regular, so the image of `R` in any finite-type domain `R`-algebra `A` is a
  field `F`; `A` is finite type over `F` and hence Japanese (`P_139_of_field`).  So `P_139 R`
  (`R_100252.P_139_R`).
* In `R⟦X⟧` put `ξ = Σⱼ eⱼ Xʲ` (`eⱼ` the `j`-th unit vector) and `θξ = Σⱼ θ eⱼ Xʲ` for `θ : K`.
  Let `μ : R⟦X⟧ → 𝔽₂` be the tail value of the constant coefficient.  A prime `P` disjoint from
  `{s ξᵏ | μ s ≠ 0}` gives a domain `E = R⟦X⟧ ⧸ P` with a residue field `≅ 𝔽₂` (via `μ`), while
  `θ ↦ [θξ]/[ξ]` embeds the infinite field `K` into the integral closure `E'` of `E`.  If `E'`
  were a finite `E`-module, a maximal ideal of `E'` over `ker μ` would have a finite residue field
  containing `K`.  So `E` is not N-1, and `R⟦X⟧` is not universally Japanese
  (`R_100252.not_P_139_powerSeries`).
-/

namespace DartLean

namespace R_100252

open Filter PowerSeries

/-- The algebraically closed (hence infinite) field `K = 𝔽₂‾`. -/
abbrev K : Type := AlgebraicClosure (ZMod 2)

/-- Sequences in `K` that are eventually constant with tail value in `𝔽₂`. -/
def tailSubring : Subring (ℕ → K) where
  carrier := {a | ∃ c : ZMod 2, ∀ᶠ n in atTop, a n = algebraMap (ZMod 2) K c}
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, (hc.and hd).mono fun n h => by simp [h.1, h.2]⟩
  one_mem' := ⟨1, Eventually.of_forall fun n => by simp⟩
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, (hc.and hd).mono fun n h => by simp [h.1, h.2]⟩
  zero_mem' := ⟨0, Eventually.of_forall fun n => by simp⟩
  neg_mem' := by
    rintro a ⟨c, hc⟩
    exact ⟨-c, hc.mono fun n h => by rw [Pi.neg_apply, h, map_neg]⟩

/-- The ring `R = 𝔽₂·1 ⊕ K^(ℕ)`. -/
abbrev R : Type := tailSubring

theorem tail_unique {a : ℕ → K} {c d : ZMod 2}
    (hc : ∀ᶠ n in atTop, a n = algebraMap (ZMod 2) K c)
    (hd : ∀ᶠ n in atTop, a n = algebraMap (ZMod 2) K d) : c = d := by
  obtain ⟨n, hn⟩ := (hc.and hd).exists
  exact (algebraMap (ZMod 2) K).injective (hn.1.symm.trans hn.2)

/-- The tail value of an element of `R`. -/
noncomputable def tailVal (a : R) : ZMod 2 := a.property.choose

theorem tailVal_spec (a : R) :
    ∀ᶠ n in atTop, (a : ℕ → K) n = algebraMap (ZMod 2) K (tailVal a) :=
  a.property.choose_spec

/-- The tail value as a ring hom `R →+* 𝔽₂`. -/
noncomputable def τ : R →+* ZMod 2 where
  toFun := tailVal
  map_one' := tail_unique (tailVal_spec 1) (Eventually.of_forall fun n => by simp)
  map_mul' a b := tail_unique (tailVal_spec (a * b))
    (((tailVal_spec a).and (tailVal_spec b)).mono fun n h => by simp [h.1, h.2])
  map_zero' := tail_unique (tailVal_spec 0) (Eventually.of_forall fun n => by simp)
  map_add' a b := tail_unique (tailVal_spec (a + b))
    (((tailVal_spec a).and (tailVal_spec b)).mono fun n h => by simp [h.1, h.2])

theorem τ_spec (a : R) : ∀ᶠ n in atTop, (a : ℕ → K) n = algebraMap (ZMod 2) K (τ a) :=
  tailVal_spec a

/-- `R` is von Neumann regular. -/
theorem exists_mul_mul_eq (a : R) : ∃ b : R, a * a * b = a := by
  obtain ⟨c, hc⟩ := a.property
  refine ⟨⟨fun n => ((a : ℕ → K) n)⁻¹, c⁻¹, hc.mono fun n h => by simp [h]⟩, ?_⟩
  ext n
  change (a : ℕ → K) n * (a : ℕ → K) n * ((a : ℕ → K) n)⁻¹ = (a : ℕ → K) n
  by_cases h : (a : ℕ → K) n = 0
  · simp [h]
  · field_simp

/-- **`R` is universally Japanese.** -/
theorem P_139_R : P_139.left R := by
  refine ⟨inferInstance, ?_⟩
  intro A _ _ hft hdom
  set I := RingHom.ker (algebraMap R A)
  have hfield : IsField (R ⧸ I) := by
    refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, ?_⟩
    · have : (1 : R) ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; exact h.symm
      exact one_ne_zero ((RingHom.mem_ker.mp this).symm.trans (map_one _)).symm
    · intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, hb⟩ := exists_mul_mul_eq a
      have ha : algebraMap R A a ≠ 0 := fun h =>
        hx (Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr h))
      refine ⟨Ideal.Quotient.mk I b, ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
      have h1 : algebraMap R A a * (algebraMap R A a * algebraMap R A b - 1) = 0 := by
        have := congrArg (algebraMap R A) hb
        simp only [map_mul] at this
        linear_combination this
      have h2 := (mul_eq_zero.mp h1).resolve_left ha
      rw [RingHom.mem_ker, map_sub, map_mul, map_one, sub_eq_zero.mp h2, sub_self]
  have hmax : I.IsMaximal := Ideal.Quotient.maximal_of_isField _ hfield
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  let _ : Algebra (R ⧸ I) A := (RingHom.kerLift (algebraMap R A)).toAlgebra
  have : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hftF : Algebra.FiniteType (R ⧸ I) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ I) A
  obtain ⟨_, h⟩ := P_139_of_field (R ⧸ I)
  exact h A hftF hdom

/-- **An N-1 domain has no infinite field integral over it with finite residue field below.**
If `A` is a domain with a maximal ideal `p` of finite residue field and `ι : K →+* Frac A` maps
an infinite field `K` into the integral closure `A'` of `A`, then `A'` is not a finite `A`-module:
otherwise a maximal ideal `Q` of `A'` over `p` has `A' ⧸ Q` finite over `A ⧸ p`, hence finite,
while `K ↪ A' ⧸ Q`. -/
theorem not_finite_integralClosure_of_ringHom {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Infinite F] (p : Ideal A) [p.IsMaximal] [Finite (A ⧸ p)] (ι : F →+* FractionRing A)
    (hι : ∀ θ, IsIntegral A (ι θ)) : ¬ Module.Finite A (integralClosure A (FractionRing A)) := by
  intro hfin
  have : FaithfulSMul A (integralClosure A (FractionRing A)) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro x y h
    exact IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val h)
  obtain ⟨Q, hQ, hlies⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := integralClosure A (FractionRing A)) p
  have : Finite (integralClosure A (FractionRing A) ⧸ Q) := Module.finite_of_finite (A ⧸ p)
  let j : F →+* integralClosure A (FractionRing A) :=
    ι.codRestrict (integralClosure A (FractionRing A)).toSubring hι
  have hinj : Function.Injective ((Ideal.Quotient.mk Q).comp j) := RingHom.injective _
  have := Finite.of_injective _ hinj
  exact not_finite F

/-! ### The power series ring `R⟦X⟧` -/

/-- Evaluation at the `n`-th coordinate, coefficientwise: `R⟦X⟧ →+* K⟦X⟧`. -/
noncomputable def ev (n : ℕ) : R⟦X⟧ →+* K⟦X⟧ :=
  PowerSeries.map ((Pi.evalRingHom (fun _ : ℕ => K) n).comp tailSubring.subtype)

theorem coeff_ev (n k : ℕ) (f : R⟦X⟧) :
    coeff k (ev n f) = ((coeff k f : R) : ℕ → K) n := by
  simp [ev, coeff_map]

/-- The evaluations are jointly injective. -/
theorem ext_ev {f g : R⟦X⟧} (h : ∀ n, ev n f = ev n g) : f = g := by
  ext k n
  have := congrArg (coeff k) (h n)
  rwa [coeff_ev, coeff_ev] at this

theorem single_mem (j : ℕ) (θ : K) : (Pi.single j θ : ℕ → K) ∈ tailSubring :=
  ⟨0, eventually_gt_atTop j |>.mono fun n hn => by simp [hn.ne']⟩

/-- `θξ = Σⱼ θ eⱼ Xʲ`. -/
noncomputable def xiθ (θ : K) : R⟦X⟧ := PowerSeries.mk fun j => ⟨Pi.single j θ, single_mem j θ⟩

/-- `ξ = Σⱼ eⱼ Xʲ`. -/
noncomputable abbrev xi : R⟦X⟧ := xiθ 1

theorem ev_xiθ (n : ℕ) (θ : K) : ev n (xiθ θ) = C θ * X ^ n := by
  ext k
  rw [coeff_ev, coeff_C_mul_X_pow, xiθ, coeff_mk]
  by_cases h : k = n
  · subst h; simp
  · simp [h, Ne.symm h]

theorem xiθ_mul (θ θ' : K) : xiθ θ * xiθ θ' = xiθ (θ * θ') * xi := by
  refine ext_ev fun n => ?_
  simp only [map_mul, ev_xiθ, map_one]
  ring

theorem xiθ_add (θ θ' : K) : xiθ (θ + θ') = xiθ θ + xiθ θ' := by
  refine ext_ev fun n => ?_
  simp only [map_add, ev_xiθ]
  ring

theorem xiθ_zero : xiθ 0 = 0 := by
  refine ext_ev fun n => ?_
  simp [ev_xiθ]

/-- `μ = τ ∘ constantCoeff : R⟦X⟧ →+* 𝔽₂`. -/
noncomputable def μ : R⟦X⟧ →+* ZMod 2 := τ.comp constantCoeff

instance : (RingHom.ker μ).IsPrime := RingHom.ker_isPrime μ

/-- The multiplicative set `{s ξᵏ | μ s ≠ 0}`. -/
noncomputable def M : Submonoid R⟦X⟧ := (RingHom.ker μ).primeCompl ⊔ Submonoid.powers xi

theorem zero_notMem_M : (0 : R⟦X⟧) ∉ M := by
  intro h
  obtain ⟨s, hs, y, ⟨k, rfl⟩, hsy⟩ := Submonoid.mem_sup.mp h
  have hs' : μ s ≠ 0 := hs
  obtain ⟨n, hn⟩ := (τ_spec (constantCoeff s)).exists
  have h1 := congrArg (ev n) hsy
  rw [map_mul, map_pow, ev_xiθ, map_one, one_mul, map_zero] at h1
  have h2 : ev n s = 0 := (mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))
  have h3 := congrArg (coeff 0) h2
  rw [coeff_ev, map_zero, coeff_zero_eq_constantCoeff_apply, hn] at h3
  exact hs' ((algebraMap (ZMod 2) K).injective (h3.trans (map_zero _).symm))

theorem exists_prime :
    ∃ P : Ideal R⟦X⟧, P.IsPrime ∧ ⊥ ≤ P ∧ Disjoint (P : Set R⟦X⟧) M :=
  Ideal.exists_le_prime_disjoint ⊥ M (by
    rw [Set.disjoint_left]
    intro x hx
    rw [SetLike.mem_coe, Ideal.mem_bot] at hx
    rw [hx]
    exact zero_notMem_M)

/-- A prime of `R⟦X⟧` disjoint from `M`. -/
noncomputable def P : Ideal R⟦X⟧ := exists_prime.choose

instance P_isPrime : P.IsPrime := exists_prime.choose_spec.1

theorem disjoint_P : Disjoint (P : Set R⟦X⟧) M := exists_prime.choose_spec.2.2

theorem P_le_ker : P ≤ RingHom.ker μ := by
  intro x hx
  by_contra h
  exact Set.disjoint_left.mp disjoint_P hx (Submonoid.mem_sup_left (show x ∈ (RingHom.ker μ).primeCompl from h))

theorem xi_notMem_P : xi ∉ P := fun hx =>
  Set.disjoint_left.mp disjoint_P hx (Submonoid.mem_sup_right (Submonoid.mem_powers xi))

/-- The domain `E = R⟦X⟧ ⧸ P`. -/
abbrev E : Type := R⟦X⟧ ⧸ P

/-- `μ` descended to `E`. -/
noncomputable def μbar : E →+* ZMod 2 := Ideal.Quotient.lift P μ fun _ hx => P_le_ker hx

/-- The maximal ideal `ker μ̄` of `E`, with residue field `𝔽₂`. -/
noncomputable abbrev m : Ideal E := RingHom.ker μbar

instance m_isMaximal : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (ZMod.ringHom_surjective _)

instance finite_quot_m : Finite (E ⧸ m) :=
  Finite.of_injective _ (RingHom.kerLift_injective μbar)

/-- The fraction field of `E`. -/
abbrev L : Type := FractionRing E

/- `Nontrivial E` (needed for the field structure on `L`) is otherwise searched for through
local-ring and characteristic-zero instances first, which fail slowly. -/
attribute [-instance] IsLocalRing.toNontrivial instNontrivialOfCharZero

theorem xi_ne_zero : algebraMap E L (Ideal.Quotient.mk P xi) ≠ 0 := by
  rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective E L), Ideal.Quotient.eq_zero_iff_mem]
  exact xi_notMem_P

/-- `ι θ = [θξ]/[ξ]`. -/
noncomputable def ι : K →+* L where
  toFun θ := algebraMap E L (Ideal.Quotient.mk P (xiθ θ)) / algebraMap E L (Ideal.Quotient.mk P xi)
  map_one' := div_self xi_ne_zero
  map_zero' := by
    rw [xiθ_zero, RingHom.map_zero, RingHom.map_zero, zero_div]
  map_add' θ θ' := by
    rw [xiθ_add, RingHom.map_add, RingHom.map_add, add_div]
  map_mul' θ θ' := by
    have key : algebraMap E L (Ideal.Quotient.mk P (xiθ θ)) *
        algebraMap E L (Ideal.Quotient.mk P (xiθ θ')) =
        algebraMap E L (Ideal.Quotient.mk P (xiθ (θ * θ'))) *
        algebraMap E L (Ideal.Quotient.mk P xi) := by
      rw [← RingHom.map_mul, ← RingHom.map_mul, xiθ_mul, RingHom.map_mul, RingHom.map_mul]
    rw [div_mul_div_comm, key, mul_div_mul_right _ _ xi_ne_zero]

theorem isIntegral_ι (θ : K) : IsIntegral E (ι θ) := by
  have h1 : IsIntegral (ZMod 2) θ := Algebra.IsIntegral.isIntegral θ
  obtain ⟨p, hp, hpθ⟩ : IsIntegral ℤ θ := isIntegral_trans θ h1
  refine ⟨p.map (Int.castRingHom E), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, show (algebraMap E L).comp (Int.castRingHom E) =
    ι.comp (algebraMap ℤ K) from RingHom.ext_int _ _, ← Polynomial.hom_eval₂, hpθ, map_zero]

/-- **`E` is not N-1.** -/
theorem not_finite_integralClosure : ¬ Module.Finite E (integralClosure E L) :=
  not_finite_integralClosure_of_ringHom m ι isIntegral_ι

/-- **`R⟦X⟧` is not universally Japanese.** -/
theorem not_P_139_powerSeries : ¬ P_139.left R⟦X⟧ := by
  rintro ⟨_, h⟩
  exact not_finite_integralClosure (h E inferInstance inferInstance L inferInstance)

end R_100252

end DartLean
