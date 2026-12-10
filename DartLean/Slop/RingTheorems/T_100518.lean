module

public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.FPF.FPFRegularSelfInjective

@[expose] public section

universe u

namespace DartLean

/-! # `T_100518` — a ring that is FI-injective on both sides is Dedekind finite

**Citation.** None for this exact statement.  The argument adapts Utumi's
proof of K. R. Goodearl, *Von Neumann Regular Rings* (Pitman 1979), Theorem 9.29 (a regular, right
self-injective, left `ℵ₀`-injective ring is directly finite), which cannot be cited for this row
because it assumes regularity and full self-injectivity on one side.  Here only extensions of maps
with *cyclic* image are used, and no regularity.

**Proof** (left-handed, as `P_108` is stated).  Suppose `a b = 1` but `b a ≠ 1`.  Put
`p = 1 - b a` and `eₙ = bⁿ p aⁿ`, nonzero pairwise-orthogonal idempotents with `eₙ bⁿ = bⁿ p`.

1. `T = {t | t eₘ = 0 for all large m}` is a left ideal containing every `eₙ`, and
   `f t = ∑ₙ t eₙ bⁿ` (a finite sum on `T`) is left-linear with image `R p` (cyclic).  Left
   FI-injectivity makes `f` right multiplication by some `c`; put `p' = c p`, so `t p' = f t`
   on `T`, `eₙ p' = bⁿ p`, and `p' = p' p`.
2. `K = {s | eₘ s = 0 for all large m}` is a right ideal containing every `eₙ`, and
   `K ∩ p' R = 0`: if `eₘ p' r = bᵐ p r = 0` then `p r = 0`, so `p' r = p' p r = 0`.  Right
   FI-injectivity, applied to the projection `K ⊕ p' R → p' R` (`exists_mul_of_disjoint` on
   `Rᵐᵒᵖ`), gives `q` with `q p' = p'` and `q K = 0`.
3. Then `q eₙ = 0` for every `n`, so `q ∈ T` and `f q = 0`; hence `p' = q p' = f q = 0`,
   contradicting `e₁ p' = b p ≠ 0` (as `a b p = p ≠ 0`).

**One side does not suffice.**  `RING_000015` (`End(V_ℚ)`, `V` of countable dimension) is right
self-injective, hence right FI-injective (`LOG_000091`), and is not Dedekind finite. -/

namespace FIInjDedekindFinite

variable {R : Type u} [Ring R] {a b : R}

theorem a_mul_p (hab : a * b = 1) : a * (1 - b * a) = 0 := by
  rw [mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]

theorem p_mul_b (hab : a * b = 1) : (1 - b * a) * b = 0 := by
  rw [sub_mul, one_mul, mul_assoc, hab, mul_one, sub_self]

theorem p_mul_p (hab : a * b = 1) : (1 - b * a) * (1 - b * a) = 1 - b * a := by
  have hbaba : b * a * (b * a) = b * a := by
    rw [mul_assoc b a (b * a), ← mul_assoc a b a, hab, one_mul]
  rw [sub_mul, one_mul, mul_sub, mul_one, hbaba, sub_self, sub_zero]

theorem e_zero : DartLean.FPFRegular.shiftIdem a b 0 = 1 - b * a := by simp [DartLean.FPFRegular.shiftIdem]

theorem e_mul_self (hab : a * b = 1) (n : ℕ) : DartLean.FPFRegular.shiftIdem a b n * DartLean.FPFRegular.shiftIdem a b n = DartLean.FPFRegular.shiftIdem a b n := by
  simp only [DartLean.FPFRegular.shiftIdem]
  calc b ^ n * (1 - b * a) * a ^ n * (b ^ n * (1 - b * a) * a ^ n)
      = b ^ n * (1 - b * a) * (a ^ n * b ^ n) * (1 - b * a) * a ^ n := by simp only [mul_assoc]
    _ = b ^ n * (1 - b * a) * a ^ n := by
      rw [pow_mul_pow_eq_one _ hab, mul_one, mul_assoc (b ^ n) (1 - b * a) (1 - b * a), p_mul_p hab]

theorem e_mul_pow (hab : a * b = 1) (n : ℕ) : DartLean.FPFRegular.shiftIdem a b n * b ^ n = b ^ n * (1 - b * a) := by
  simp only [DartLean.FPFRegular.shiftIdem]
  rw [mul_assoc, pow_mul_pow_eq_one _ hab, mul_one]

theorem pow_mul_e_mul_pow (hab : a * b = 1) (n : ℕ) (x : R) :
    a ^ n * (b ^ n * (1 - b * a) * x) = (1 - b * a) * x := by
  rw [← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ hab, one_mul]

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
    zero_mul]), ← mul_assoc, e_mul_self hab, e_mul_pow hab]

theorem f_mul_p (hab : a * b = 1) (t : T a b) : f a b t * (1 - b * a) = f a b t := by
  rw [f_apply, finsum_mul' _ _ (support_finite t.property)]
  congr 1
  funext n
  rw [mul_assoc, e_mul_pow hab, mul_assoc, p_mul_p hab]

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
  have hp'p : p' * p = p' := by rw [hp', mul_assoc, p_mul_p hab]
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

theorem isDedekindFiniteMonoid (hL : P_108.left R) (hR : P_108.right R) :
    IsDedekindFiniteMonoid R := by
  refine isDedekindFiniteMonoid_of_separation hL fun I x hdisj hzero => ?_
  obtain ⟨c, hcI, hcx⟩ := FIInjective.exists_mul_of_disjoint hR hdisj
    (Submodule.fg_span_singleton _)
  exact (hcx x (Ideal.mem_span_singleton_self x)).symm.trans (hzero c hcI)

end FIInjDedekindFinite

variable {R : Type u} [Ring R]

/-- **T_100518** (DaRT side codes `1 ⟹ 0`): a ring that is FI-injective on the left and on the right
is Dedekind finite. -/
@[dart_ring_theorem]
theorem T_100518 : P_108.left R ∧ P_108.right R → P_41 R := fun ⟨hL, hR⟩ =>
  FIInjDedekindFinite.isDedekindFiniteMonoid hL hR

end DartLean
