module

public import DartLean.Slop.Dimension.ArtinianLocalGlobalDim
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Infinite weak global dimension of domains from a "colon loop"

`GlobalDimNonReduced.weakGlobalDim_eq_top_of_retract` needs `R ⧸ I` to be a retract of its own
syzygy `I`, which forces zero divisors.  Over a domain the natural loop is one step longer: for
an ideal `K` and a flat submodule `L ⊆ K` (e.g. `L = a R ≅ R`), if `R ⧸ K` is a retract of
`K ⧸ L` and `K` is not flat, then `R ⧸ K` has infinite flat dimension.  The model case is the cusp
`k[t², t³]` with `K = (t², t³)`, `L = t² R`: `(t²) : t³ = K`, so `K ⧸ L ≅ R ⧸ K`.

Dualizing (`M ↦ M⁺`, `RightDual`): `0 → (R⧸K)⁺ → R⁺ → K⁺ → 0` with `R⁺` injective gives
`id (R⧸K)⁺ < n + 2 ⟹ id K⁺ < n + 1`; `0 → (K⧸L)⁺ → K⁺ → L⁺ → 0` with `L⁺` injective gives
`id K⁺ < n + 2 ⟹ id (K⧸L)⁺ < n + 2`, and the retract gives `id (R⧸K)⁺ < n + 2`.  So the
injective dimension of `(R⧸K)⁺` descends to `< 2`, i.e. `K⁺` injective, i.e. `K` flat
(Lambek's converse, `flat_of_injective_rightDual`), a contradiction.

* `flat_of_injective_rightDual`: over a commutative ring, `M⁺` injective ⟹ `M` flat.
* `weakGlobalDim_eq_top_of_colon_retract`: the general loop.
* `weakGlobalDim_eq_top_of_colon_pair`: `K = (a, b)` with `a` regular and `(a) : b = (a, b)`.
* `dvd_or_dvd_or_mem_of_flat_ideal`: in a local ring, a flat ideal `K` with `a, b ∈ K` has
  `a ∣ b`, `b ∣ a`, or `a ∈ 𝔪 K` (one-relation equational criterion);
  `not_flat_span_pair_of_not_dvd` is the f.g. consequence via Nakayama.
-/

universe u

open CategoryTheory

namespace DartLean

namespace ColonLoop

variable {R : Type u} [CommRing R]

/-- **Lambek's converse**: over a commutative ring, if the character module `M⁺` is injective
(as a right module) then `M` is flat.  Transported to Mathlib's
`Module.Flat.iff_characterModule_baer` (`CharacterModule M` and `RightDual R M` are both
`M →+ ℚ/ℤ` with the same action, read through `R ≅ Rᵐᵒᵖ`). -/
theorem flat_of_injective_rightDual {M : Type u} [AddCommGroup M] [Module R M]
    (h : Module.Injective Rᵐᵒᵖ (RightDual R M)) : Module.Flat R M := by
  rw [Module.Flat.iff_characterModule_baer]
  have hB : Module.Baer Rᵐᵒᵖ (RightDual R M) := Module.Baer.of_injective h
  intro I g
  let I' : Ideal Rᵐᵒᵖ :=
    { carrier := {z | z.unop ∈ I}
      add_mem' := fun {x y} hx hy => I.add_mem hx hy
      zero_mem' := I.zero_mem
      smul_mem' := fun c z hz => by
        change (c * z).unop ∈ I
        rw [MulOpposite.unop_mul]
        exact I.mul_mem_right _ hz }
  let g' : I' →ₗ[Rᵐᵒᵖ] RightDual R M :=
    { toFun := fun z => RightDual.ofHom (g ⟨z.val.unop, z.property⟩ : M →+ AddCircle (1 : ℚ))
      map_add' := fun x y => by
        refine RightDual.ext fun m => ?_
        have : (⟨(x + y).val.unop, (x + y).property⟩ : I) = ⟨x.val.unop, x.property⟩ + ⟨y.val.unop, y.property⟩ := rfl
        simp only [RightDual.add_apply, this, map_add]
        rfl
      map_smul' := fun c z => by
        refine RightDual.ext fun m => ?_
        have : (⟨(c • z).val.unop, (c • z).property⟩ : I) = c.unop • ⟨z.val.unop, z.property⟩ := by
          ext
          change (c * z.val).unop = c.unop * z.val.unop
          rw [MulOpposite.unop_mul, mul_comm]
        simp only [RingHom.id_apply, RightDual.smul_apply, this, map_smul]
        rfl }
  obtain ⟨G, hG⟩ := hB I' g'
  refine ⟨{ toFun := fun r => (G (MulOpposite.op r) : M →+ AddCircle (1 : ℚ))
            map_add' := fun x y => by rw [MulOpposite.op_add, map_add]; rfl
            map_smul' := fun c r => by
              ext m
              have h1 : MulOpposite.op (c • r) = MulOpposite.op c • MulOpposite.op r := by
                rw [smul_eq_mul, MulOpposite.op_mul, mul_comm]; rfl
              change (G (MulOpposite.op (c • r))) m = (G (MulOpposite.op r)) (c • m)
              rw [h1, map_smul, RightDual.smul_apply, MulOpposite.unop_op] }, ?_⟩
  intro x hx
  have := hG (MulOpposite.op x) hx
  change (G (MulOpposite.op x) : M →+ AddCircle (1 : ℚ)) = g ⟨x, hx⟩
  rw [this]
  rfl

/-- `R⁺` (or the dual of any flat module) has injective dimension `< n + 1`. -/
theorem hasInjectiveDimensionLT_rightDual_of_flat {F : Type u} [AddCommGroup F] [Module R F]
    (hF : Module.Flat R F) (n : ℕ) :
    HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R F)) (n + 1) := by
  have : Module.Injective Rᵐᵒᵖ (RightDual R F) :=
    (baer_rightDual_of_isFlat ((isFlat_iff_flat F).mpr hF)).injective
  have := Module.injective_object_of_injective_module Rᵐᵒᵖ (RightDual R F)
  have := injective_iff_hasInjectiveDimensionLT_one.mp this
  exact hasInjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)

/-- **The colon loop.**  `K` an ideal that is not flat, `L ⊆ K` a flat submodule, and `R ⧸ K`
a retract of `K ⧸ L`: then `R ⧸ K` has infinite flat dimension, so `weakGlobalDim R = ⊤`. -/
theorem weakGlobalDim_eq_top_of_colon_retract (K : Ideal R) (hK : ¬ Module.Flat R K)
    (L : Submodule R K) (hL : Module.Flat R L) (ι : (R ⧸ K) →ₗ[R] (K ⧸ L))
    (φ : (K ⧸ L) →ₗ[R] (R ⧸ K)) (hφι : ∀ x, φ (ι x) = x) :
    weakGlobalDim R = ⊤ := by
  -- `0 → K → R → R ⧸ K → 0`, dualized.
  have hex1 : Function.Exact K.subtype K.mkQ := by
    intro x; simp [Ideal.Quotient.eq_zero_iff_mem]
  have hS1 := dualShortComplex_shortExact K.subtype K.mkQ
    (fun k ↦ hex1.apply_apply_eq_zero k) Subtype.val_injective hex1 K.mkQ_surjective
  -- `0 → L → K → K ⧸ L → 0`, dualized.
  have hex2 : Function.Exact L.subtype L.mkQ := by intro x; simp
  have hS2 := dualShortComplex_shortExact L.subtype L.mkQ
    (fun k ↦ hex2.apply_apply_eq_zero k) Subtype.val_injective hex2 L.mkQ_surjective
  let r : Retract (ModuleCat.of Rᵐᵒᵖ (RightDual R (R ⧸ K)))
      (ModuleCat.of Rᵐᵒᵖ (RightDual R (K ⧸ L))) :=
    ⟨ModuleCat.ofHom (RightDual.dualMap φ), ModuleCat.ofHom (RightDual.dualMap ι),
      ModuleCat.hom_ext (LinearMap.ext fun χ ↦ RightDual.ext fun x ↦ by
        change χ (φ (ι x)) = χ x
        rw [hφι])⟩
  have key : ∀ n : ℕ, ¬ HasInjectiveDimensionLT
      (ModuleCat.of Rᵐᵒᵖ (RightDual R (R ⧸ K))) (n + 2) := by
    intro n
    induction n with
    | zero =>
      intro h
      have hK1 : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R K)) 1 :=
        hS1.hasInjectiveDimensionLT_X₃ 1
          (hasInjectiveDimensionLT_rightDual_of_flat (Module.Flat.self) 0) h
      have : Injective (ModuleCat.of Rᵐᵒᵖ (RightDual R K)) :=
        injective_iff_hasInjectiveDimensionLT_one.mpr hK1
      exact hK (flat_of_injective_rightDual (Module.injective_module_of_injective_object _ _))
    | succ n ih =>
      intro h
      have hK1 : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R K)) (n + 2) :=
        hS1.hasInjectiveDimensionLT_X₃ (n + 2)
          (hasInjectiveDimensionLT_rightDual_of_flat (Module.Flat.self) (n + 1)) h
      have hQ : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R (K ⧸ L))) (n + 2) :=
        hS2.hasInjectiveDimensionLT_X₁ (n + 1) (hasInjectiveDimensionLT_rightDual_of_flat hL n)
          hK1
      exact ih (@Retract.hasInjectiveDimensionLT _ _ _ _ _ r (n + 2) hQ)
  by_contra hne
  obtain ⟨n, hn⟩ := exists_natCast_ge_of_ne_top hne
  have hfd := (weakGlobalDim_le_natCast_iff R n).mp hn (ModuleCat.of R (R ⧸ K))
  have := hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT (n + 1) _ hfd
  exact key n (hasInjectiveDimensionLT_of_ge _ (n + 1) (n + 2) (by omega))

/-- **The colon loop for a pair.**  `a` a non-zero-divisor, `(a) : b = (a, b)`, and `(a, b)` not
flat: then `R ⧸ (a, b) ≅ (a, b) ⧸ (a)` (`[r] ↦ [r b]`), so `weakGlobalDim R = ⊤`. -/
theorem weakGlobalDim_eq_top_of_colon_pair {a b : R} (ha : a ∈ nonZeroDivisors R)
    (hcol : ∀ r : R, r * b ∈ Ideal.span {a} ↔ r ∈ Ideal.span {a, b})
    (hK : ¬ Module.Flat R (Ideal.span {a, b})) : weakGlobalDim R = ⊤ := by
  set K : Ideal R := Ideal.span {a, b}
  have haK : a ∈ K := Ideal.subset_span (Set.mem_insert a {b})
  have hbK : b ∈ K := Ideal.subset_span (Set.mem_insert_of_mem a rfl)
  set L : Submodule R K := R ∙ (⟨a, haK⟩ : K)
  -- `L ≅ R` since `a` is regular.
  have hinj : Function.Injective (LinearMap.toSpanSingleton R K ⟨a, haK⟩) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    have : r * a = 0 := by
      have := congrArg Subtype.val hr
      simpa using this
    exact (mem_nonZeroDivisors_iff.mp ha).2 r this
  have hL : Module.Flat R L := by
    have e := LinearEquiv.ofInjective _ hinj
    rw [← LinearMap.span_singleton_eq_range] at e
    exact Module.Flat.of_linearEquiv e.symm
  have hmemL : ∀ k : K, k ∈ L ↔ (k : R) ∈ Ideal.span {a} := by
    intro k
    rw [Submodule.mem_span_singleton, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨r, hr⟩; exact ⟨r, by rw [← hr]; rfl⟩
    · rintro ⟨r, hr⟩; exact ⟨r, Subtype.ext (by rw [← hr]; rfl)⟩
  let g : R →ₗ[R] K ⧸ L := L.mkQ ∘ₗ LinearMap.toSpanSingleton R K ⟨b, hbK⟩
  have hg : K ≤ LinearMap.ker g := by
    intro r hr
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, hmemL]
    simpa using (hcol r).mpr hr
  let ι : (R ⧸ K) →ₗ[R] (K ⧸ L) := K.liftQ g hg
  have hbij : Function.Bijective ι := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective K x
      have : g r = 0 := hx
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hmemL] at this
      rw [Submodule.Quotient.mk_eq_zero]
      exact (hcol r).mp (by simpa using this)
    · intro y
      obtain ⟨⟨k, hk⟩, rfl⟩ := Submodule.Quotient.mk_surjective L y
      obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.mp hk
      refine ⟨Submodule.Quotient.mk t, ?_⟩
      change g t = _
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hmemL]
      simp only [LinearMap.toSpanSingleton_apply, Submodule.coe_sub, SetLike.mk_smul_mk,
        smul_eq_mul]
      rw [show t * b - (s * a + t * b) = (-s) * a by ring]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)
  let e := LinearEquiv.ofBijective ι hbij
  exact weakGlobalDim_eq_top_of_colon_retract K hK L hL ι e.symm.toLinearMap
    (fun x => e.symm_apply_apply x)

/-! ### Non-flat ideals of local rings -/

/-- **A flat ideal of a local ring is "almost a chain".**  If `K` is flat and `a, b ∈ K`, then
`a ∣ b`, `b ∣ a`, or `a ∈ 𝔪 K`.  Apply the equational criterion to `b · a - a · b = 0`: it gives
`a = Σ a₀ⱼ yⱼ`, `b a₀ⱼ = a a₁ⱼ`; a unit `a₀ⱼ` gives `a ∣ b`, a unit `a₁ⱼ` gives `b ∣ a`, and
otherwise every `a₀ⱼ ∈ 𝔪`. -/
theorem dvd_or_dvd_or_mem_of_flat_ideal [IsLocalRing R] (K : Ideal R) (hK : Module.Flat R K)
    {a b : R} (ha : a ∈ K) (hb : b ∈ K) :
    a ∣ b ∨ b ∣ a ∨ a ∈ IsLocalRing.maximalIdeal R * K := by
  classical
  have hrel : ∑ i : Fin 2, (![b, -a] i) • (![(⟨a, ha⟩ : K), ⟨b, hb⟩] i) = 0 := by
    ext
    simp [Fin.sum_univ_two, mul_comm]
  obtain ⟨κ, A, y, hx, hf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  have hcol : ∀ j, b * A 0 j = a * A 1 j := by
    intro j
    have := hf j
    simp [Fin.sum_univ_two] at this
    linear_combination this
  by_cases h0 : ∃ j, IsUnit (A 0 j)
  · obtain ⟨j, hj⟩ := h0
    left
    refine ⟨A 1 j * ↑hj.unit⁻¹, ?_⟩
    calc b = b * A 0 j * ↑hj.unit⁻¹ := by rw [mul_assoc, hj.mul_val_inv, mul_one]
      _ = a * (A 1 j * ↑hj.unit⁻¹) := by rw [hcol j, mul_assoc]
  by_cases h1 : ∃ j, IsUnit (A 1 j)
  · obtain ⟨j, hj⟩ := h1
    right; left
    refine ⟨A 0 j * ↑hj.unit⁻¹, ?_⟩
    calc a = a * A 1 j * ↑hj.unit⁻¹ := by rw [mul_assoc, hj.mul_val_inv, mul_one]
      _ = b * (A 0 j * ↑hj.unit⁻¹) := by rw [← hcol j, mul_assoc]
  right; right
  push Not at h0
  have hx0 := congrArg Subtype.val (hx 0)
  simp only [Matrix.cons_val_zero, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] at hx0
  rw [hx0]
  exact Ideal.sum_mem _ fun j _ =>
    Ideal.mul_mem_mul ((IsLocalRing.mem_maximalIdeal _).mpr (h0 j)) (y j).property

/-- **In a local ring, `(a, b)` with neither dividing the other is not flat** (Nakayama on the
two cases `a, b ∈ 𝔪 (a, b)` of `dvd_or_dvd_or_mem_of_flat_ideal`). -/
theorem not_flat_span_pair_of_not_dvd [IsLocalRing R] {a b : R} (hab : ¬ a ∣ b)
    (hba : ¬ b ∣ a) : ¬ Module.Flat R (Ideal.span {a, b}) := by
  classical
  intro hK
  set K : Ideal R := Ideal.span {a, b}
  have haK : a ∈ K := Ideal.subset_span (Set.mem_insert a {b})
  have hbK : b ∈ K := Ideal.subset_span (Set.mem_insert_of_mem a rfl)
  have h1 := dvd_or_dvd_or_mem_of_flat_ideal K hK haK hbK
  have h2 := dvd_or_dvd_or_mem_of_flat_ideal K hK hbK haK
  simp only [hab, hba, false_or] at h1 h2
  have hle : K ≤ IsLocalRing.maximalIdeal R • K := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact h1
    · exact h2
  have hK0 : K = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson _ K
    ⟨{a, b}, by simp [K]⟩ hle (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
  have ha0 : a = 0 := by
    have : a ∈ (⊥ : Ideal R) := hK0 ▸ haK
    simpa using this
  have hb0 : b = 0 := by
    have : b ∈ (⊥ : Ideal R) := hK0 ▸ hbK
    simpa using this
  exact hab ⟨0, by rw [ha0, hb0, mul_zero]⟩

end ColonLoop

end DartLean
