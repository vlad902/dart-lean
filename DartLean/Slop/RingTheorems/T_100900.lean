module

public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_108.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100900` — countable ∧ FI-injective ⟹ Dedekind finite

**Proof** (stated here for left FI-injectivity, which is this repo's `P_108.left`).  A search of
DaRT's publications found no source (the closest, J. Lawrence, *A countable self-injective ring
is quasi-Frobenius*, Proc. AMS 65 (1977), assumes full self-injectivity), so this is the
project's own Lawrence-style counting argument.  Suppose
`R` is left FI-injective and `a b = 1 ≠ b a`.  Put `e = 1 - b a` (a nonzero idempotent with
`a e = 0 = e b`) and `Eₙ = bⁿ e aⁿ`.
1. Since `aⁿ bᵐ` is `bᵐ⁻ⁿ` or `aⁿ⁻ᵐ`, the `Eₙ` are orthogonal idempotents.  Let
   `T = Σ R Eₙ`; each `t ∈ T` has `t Eₙ = 0` for all but finitely many `n`.
2. For `S ⊆ ℕ` let `f_S : T → R`, `t ↦ Σ_{n ∈ S} t Eₙ bⁿ` (a finite sum by 1).  Each term is
   `t bⁿ e ∈ R e`, and `f_S(aᵐ Eₘ) = e` for `m ∈ S`, so the image is `R e` (or `0` for `S = ∅`),
   which is finitely generated.
3. FI-injectivity extends `f_S` to right multiplication by some `c_S`, and
   `Eₘ c_S = f_S(Eₘ)` is `Eₘ bᵐ` (nonzero, since `aᵐ Eₘ bᵐ = e`) for `m ∈ S` and `0` otherwise.
   So `S ↦ c_S` is injective `Set ℕ → R`, impossible for countable `R` (Cantor).

The argument only uses `|R| < 2^ℵ₀`; countability is the DaRT-expressible case.  The stronger
conclusion "stably finite" is `T_101344`. -/

variable {R : Type u} [Ring R]

open IdealHomExtension

/-- **Countable ∧ left FI-injective ⟹ Dedekind finite.** -/
theorem isDedekindFiniteMonoid_of_countable_of_P_108 [Countable R] (hFI : P_108.left R) :
    IsDedekindFiniteMonoid R := by
  classical
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hba
  set e : R := 1 - b * a with he
  have hpow : ∀ n : ℕ, a ^ n * b ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc a, hab, one_mul, ih]
  have hae : a * e = 0 := by simp [e, mul_sub, ← mul_assoc, hab]
  have heb : e * b = 0 := by simp [e, sub_mul, mul_assoc, hab]
  have hee : e * e = e := by
    simp only [e, sub_mul, mul_sub, one_mul, mul_one]
    rw [show b * a * (b * a) = b * (a * b) * a by simp [mul_assoc], hab, mul_one]; abel
  have he0 : e ≠ 0 := fun h => hba (sub_eq_zero.mp h).symm
  set E : ℕ → R := fun n => b ^ n * e * a ^ n with hE
  have hmid : ∀ n m, E n * E m = b ^ n * (e * (a ^ n * b ^ m) * e) * a ^ m := by
    intro n m; simp only [E, mul_assoc]
  have horth : ∀ n m, n ≠ m → E n * E m = 0 := by
    intro n m hnm
    rw [hmid]
    rcases lt_or_gt_of_ne hnm with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show a ^ n * b ^ (n + k + 1) = b * b ^ k by
        rw [add_assoc, pow_add, ← mul_assoc, hpow, one_mul, add_comm, pow_add, pow_one]]
      simp [← mul_assoc, heb]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show a ^ (m + k + 1) * b ^ m = a ^ k * a by
        rw [add_assoc, add_comm, pow_add, mul_assoc, hpow, mul_one, pow_succ]]
      simp [mul_assoc, hae]
  have hidem : ∀ n, E n * E n = E n := by
    intro n; rw [hmid, hpow, mul_one, hee]
  have hEb : ∀ m, a ^ m * (E m * b ^ m) = e := by
    intro m; simp only [E, mul_assoc]; rw [← mul_assoc (a ^ m), hpow, one_mul, mul_one]
  have hEb0 : ∀ m, E m * b ^ m ≠ 0 := fun m h => he0 (by rw [← hEb m, h, mul_zero])
  let T : Ideal R := Ideal.span (Set.range E)
  have hET : ∀ m, E m ∈ T := fun m => Ideal.subset_span ⟨m, rfl⟩
  have hfin : ∀ t ∈ T, {n | t * E n ≠ 0}.Finite := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      refine (Set.finite_singleton m).subset fun n hn => ?_
      by_contra h
      exact hn (horth m n (Ne.symm h))
    | zero => simp
    | add x y _ _ hx hy =>
      refine (hx.union hy).subset fun n hn => ?_
      by_contra h
      have h1 : x * E n = 0 := by by_contra h1; exact h (Or.inl h1)
      have h2 : y * E n = 0 := by by_contra h2; exact h (Or.inr h2)
      exact hn (by rw [add_mul, h1, h2, add_zero])
    | smul r x _ hx =>
      refine hx.subset fun n hn => ?_
      by_contra h
      have h : x * E n = 0 := by by_contra h1; exact h h1
      apply hn
      rw [smul_eq_mul, mul_assoc, h, mul_zero]
  -- the maps `f_S`
  let g : Set ℕ → R → ℕ → R := fun S t n => if n ∈ S then t * E n * b ^ n else 0
  have hgfin : ∀ S, ∀ t ∈ T, Function.HasFiniteSupport (g S t) := by
    intro S t ht
    refine (hfin t ht).subset fun n hn => ?_
    simp only [Function.mem_support, g] at hn
    split_ifs at hn with h
    · intro h0
      apply hn
      rw [h0, zero_mul]
    · exact absurd rfl hn
  let f : Set ℕ → T →ₗ[R] R := fun S =>
    { toFun := fun t => ∑ᶠ n, g S t n
      map_add' := fun x y => by
        rw [← finsum_add_distrib (hgfin S x x.property) (hgfin S y y.property)]
        congr 1; ext n; simp only [g, Submodule.coe_add]; split_ifs <;> simp [add_mul]
      map_smul' := fun r x => by
        rw [RingHom.id_apply, smul_eq_mul, mul_finsum' _ _ (hgfin S x x.property)]
        congr 1; ext n; simp only [g, SetLike.val_smul, smul_eq_mul]; split_ifs <;> simp [mul_assoc] }
  have hfE : ∀ S m, f S ⟨E m, hET m⟩ = if m ∈ S then E m * b ^ m else 0 := by
    intro S m
    change ∑ᶠ n, g S (E m) n = _
    rw [finsum_eq_single _ m fun n hn => by simp [g, horth m n (Ne.symm hn)]]
    simp only [g, hidem]
  have hrange : ∀ S, (LinearMap.range (f S)).FG := by
    intro S
    by_cases hS : S.Nonempty
    · obtain ⟨m, hm⟩ := hS
      suffices LinearMap.range (f S) = Ideal.span {e} by rw [this]; exact Submodule.fg_span_singleton e
      apply le_antisymm
      · rintro _ ⟨t, rfl⟩
        change ∑ᶠ n, g S t n ∈ _
        refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) fun n => ?_
        simp only [g]
        split_ifs
        · refine Ideal.mem_span_singleton'.mpr ⟨t * b ^ n, ?_⟩
          simp only [E, mul_assoc]; rw [hpow, mul_one]
        · exact Submodule.zero_mem _
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        refine ⟨a ^ m • ⟨E m, hET m⟩, ?_⟩
        rw [map_smul, hfE]
        simp only [hm, ↓reduceIte, smul_eq_mul, hEb]
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      suffices LinearMap.range (f S) = ⊥ by rw [this]; exact Submodule.fg_bot
      rw [eq_bot_iff]
      rintro _ ⟨t, rfl⟩
      change ∑ᶠ n, g S t n ∈ _
      simp [g, hS]
  choose G hG using fun S => hFI T (f S) (hrange S)
  have hc : ∀ S m, E m * G S 1 = if m ∈ S then E m * b ^ m else 0 := by
    intro S m
    rw [← hfE, ← hG S _ (hET m), ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  obtain ⟨φ, hφ⟩ := Countable.exists_injective_nat R
  refine Function.cantor_injective (fun S => φ (G S 1)) fun S S' h => ?_
  have h' : G S 1 = G S' 1 := hφ h
  ext m
  have := hc S m
  rw [h', hc S' m] at this
  by_cases h1 : m ∈ S <;> by_cases h2 : m ∈ S'
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte] at this; exact absurd this.symm (hEb0 m)
  · simp only [h1, h2, ↓reduceIte] at this; exact absurd this (hEb0 m)
  · simp [h1, h2]

/-- **T_100900**, left form: *countable ∧ left FI-injective ⟹ Dedekind finite*. -/
theorem T_100900_left : P_149 R ∧ P_108.left R → P_41 R := fun ⟨h149, h108⟩ =>
  haveI : Countable R := h149
  isDedekindFiniteMonoid_of_countable_of_P_108 h108

/-- **T_100900** (DaRT side codes `0:149 ∧ 3:108 ⟹ 0:41`): *countable ∧ right FI-injective ⟹
Dedekind finite*. -/
@[dart_ring_theorem]
theorem T_100900 : P_149 R ∧ P_108.right R → P_41 R := fun ⟨h149, h108⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_41).mpr
    (T_100900_left (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_149).mp h149, h108⟩)

end DartLean
