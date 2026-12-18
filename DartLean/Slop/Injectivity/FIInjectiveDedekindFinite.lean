module

public import DartLean.Slop.Injectivity.FIInjective
public import DartLean.Slop.FPF.FPFRegularSelfInjective

@[expose] public section

universe u

namespace DartLean

/-! # Dedekind finiteness by annihilator separation

The shift argument adapts Utumi's proof of Goodearl, *Von Neumann Regular Rings* (1979),
Theorem 9.29. Left FI-injectivity supplies a cyclic-image extension along the shift
idempotents. Dedekind finiteness follows when annihilators of a right ideal separate
generators of principal right ideals disjoint from it.
-/

namespace FIInjDedekindFinite

variable {R : Type u} [Ring R] {a b : R}

theorem e_mul_pow (hab : a * b = 1) (n : ℕ) : DartLean.FPFRegular.shiftIdem a b n * b ^ n = b ^ n * (1 - b * a) := by
  simp only [DartLean.FPFRegular.shiftIdem]
  rw [mul_assoc, pow_mul_pow_eq_one _ hab, mul_one]

/-- The left ideal `T = {t | t eₘ = 0 for all large m}`. -/
def T (a b : R) : Ideal R where
  carrier := {t | ∃ N : ℕ, ∀ m, N ≤ m → t * DartLean.FPFRegular.shiftIdem a b m = 0}
  zero_mem' := ⟨0, fun _ _ => zero_mul _⟩
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun m hm => by
      rw [add_mul, hN m (le_of_max_le_left hm), hM m (le_of_max_le_right hm), add_zero]⟩
  smul_mem' := by
    rintro r x ⟨N, hN⟩
    exact ⟨N, fun m hm => by rw [smul_eq_mul, mul_assoc, hN m hm, mul_zero]⟩

theorem e_mem_T (hab : a * b = 1) (n : ℕ) : DartLean.FPFRegular.shiftIdem a b n ∈ T a b :=
  ⟨n + 1, fun m hm => DartLean.FPFRegular.shiftIdem_mul_shiftIdem hab (by omega)⟩

theorem support_finite {t : R} (ht : t ∈ T a b) :
    (Function.support fun n => t * (DartLean.FPFRegular.shiftIdem a b n * b ^ n)).Finite := by
  obtain ⟨N, hN⟩ := ht
  refine (Set.finite_Iio N).subset fun n hn => ?_
  by_contra h
  rw [Function.mem_support] at hn
  exact hn (by rw [← mul_assoc, hN n (not_lt.mp h), zero_mul])

/-- `f t = ∑ₙ t eₙ bⁿ`, a finite sum on `T`. -/
noncomputable def f (a b : R) : T a b →ₗ[R] R where
  toFun t := ∑ᶠ n, (t : R) * (DartLean.FPFRegular.shiftIdem a b n * b ^ n)
  map_add' x y := by
    simp only [Submodule.coe_add, add_mul]
    exact finsum_add_distrib (support_finite x.property) (support_finite y.property)
  map_smul' r x := by
    simp only [Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact (mul_finsum' _ r (support_finite x.property)).symm

theorem f_apply (t : T a b) : f a b t = ∑ᶠ n, (t : R) * (DartLean.FPFRegular.shiftIdem a b n * b ^ n) := rfl

theorem f_e (hab : a * b = 1) (m : ℕ) :
    f a b ⟨DartLean.FPFRegular.shiftIdem a b m, e_mem_T hab m⟩ = b ^ m * (1 - b * a) := by
  rw [f_apply, finsum_eq_single _ m (fun n hn => by rw [← mul_assoc, DartLean.FPFRegular.shiftIdem_mul_shiftIdem hab hn.symm,
    zero_mul]), ← mul_assoc, (DartLean.FPFRegular.shiftIdem_idem hab m).eq, e_mul_pow hab]

theorem f_mul_p (hab : a * b = 1) (t : T a b) : f a b t * (1 - b * a) = f a b t := by
  rw [f_apply, finsum_mul' _ _ (support_finite t.property)]
  congr 1
  funext n
  rw [mul_assoc, e_mul_pow hab, mul_assoc, (DartLean.FPFRegular.one_sub_mul_idem hab).eq]

theorem range_f (hab : a * b = 1) : LinearMap.range (f a b) = Ideal.span {1 - b * a} := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    exact Ideal.mem_span_singleton'.mpr ⟨f a b t, f_mul_p hab t⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨⟨DartLean.FPFRegular.shiftIdem a b 0, e_mem_T hab 0⟩, by rw [f_e hab, pow_zero, one_mul]⟩

/-- The right ideal `K = {s | eₘ s = 0 for all large m}`, as a left ideal of `Rᵐᵒᵖ`. -/
def K (a b : R) : Ideal Rᵐᵒᵖ where
  carrier := {s | ∃ N : ℕ, ∀ m, N ≤ m → DartLean.FPFRegular.shiftIdem a b m * s.unop = 0}
  zero_mem' := ⟨0, fun _ _ => by simp⟩
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun m hm => by
      rw [MulOpposite.unop_add, mul_add, hN m (le_of_max_le_left hm),
        hM m (le_of_max_le_right hm), add_zero]⟩
  smul_mem' := by
    rintro r x ⟨N, hN⟩
    exact ⟨N, fun m hm => by
      rw [smul_eq_mul, MulOpposite.unop_mul, ← mul_assoc, hN m hm, zero_mul]⟩

/-- The shift argument only needs the left annihilator of a right ideal to
separate the generator of a disjoint principal right ideal from zero. -/
theorem isDedekindFiniteMonoid_of_separation (hL : P_108.left R)
    (hsep : ∀ (I : Ideal Rᵐᵒᵖ) (x : Rᵐᵒᵖ), Disjoint I (Ideal.span {x}) →
      (∀ c : Rᵐᵒᵖ, (∀ z ∈ I, z * c = 0) → x * c = 0) → x = 0) :
    IsDedekindFiniteMonoid R := by
  refine ⟨fun {a b} hab => ?_⟩
  set p := 1 - b * a
  -- Step 1: extend `f` (left FI-injectivity).
  have hfg : (LinearMap.range (f a b)).FG := by
    rw [range_f hab]
    exact Submodule.fg_span_singleton _
  obtain ⟨c, hc⟩ := (FIInjective.extends_iff_exists_mul (f a b)).mp (hL (T a b) (f a b) hfg)
  set p' := c * p with hp'
  have ht : ∀ (t : R) (ht : t ∈ T a b), t * p' = f a b ⟨t, ht⟩ := by
    intro t ht
    rw [hp', ← mul_assoc, ← hc t ht, f_mul_p hab]
  have hp'p : p' * p = p' := by rw [hp', mul_assoc, (DartLean.FPFRegular.one_sub_mul_idem hab).eq]
  have hep' : ∀ m, DartLean.FPFRegular.shiftIdem a b m * p' = b ^ m * p := fun m => by
    rw [ht _ (e_mem_T hab m), f_e hab]
  -- Step 2: `K` and `p'R` are disjoint.
  have hdisj : Disjoint (K a b) (Ideal.span {MulOpposite.op p'}) := by
    rw [Submodule.disjoint_def]
    intro z hzK hzL
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hzL
    obtain ⟨N, hN⟩ := hzK
    have h1 := hN (N + 1) (Nat.le_succ N)
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, ← mul_assoc, hep', mul_assoc] at h1
    have h2 : p * r.unop = 0 := by
      have := congrArg (a ^ (N + 1) * ·) h1
      simp only [mul_zero] at this
      rwa [← mul_assoc, pow_mul_pow_eq_one _ hab, one_mul] at this
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero, ← hp'p, mul_assoc, h2,
      mul_zero]
  -- Step 3: every left annihilator of `K` lies in `T` and also kills `p'`.
  have hp'0 : p' = 0 := by
    change (MulOpposite.op p').unop = (0 : Rᵐᵒᵖ).unop
    apply congrArg MulOpposite.unop
    refine hsep (K a b) _ hdisj fun d hd => ?_
    let q := d.unop
    have hq : ∀ n, q * DartLean.FPFRegular.shiftIdem a b n = 0 := by
      intro n
      have hK : MulOpposite.op (DartLean.FPFRegular.shiftIdem a b n) ∈ K a b :=
        ⟨n + 1, fun m hm => by
          rw [MulOpposite.unop_op]
          exact DartLean.FPFRegular.shiftIdem_mul_shiftIdem hab (by omega)⟩
      exact congrArg MulOpposite.unop (hd _ hK)
    have hqT : q ∈ T a b := ⟨0, fun m _ => hq m⟩
    apply MulOpposite.unop_injective
    change q * p' = 0
    rw [ht q hqT, f_apply]
    simp only [← mul_assoc, hq, zero_mul, finsum_zero]
  have hp0 : p = 0 := by simpa [hp'0] using (hep' 0).symm
  exact (sub_eq_zero.mp hp0).symm

end FIInjDedekindFinite

end DartLean
