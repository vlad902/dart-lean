module

public import DartLean.Slop.Modules.ChaseProductNotFree
public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.RingTheorems.T_139
public import DartLean.Slop.RingTheorems.T_142
public import DartLean.Slop.RingTheorems.T_520
public import DartLean.Slop.RingTheorems.T_273
public import DartLean.Slop.RingTheorems.T_186
public import DartLean.Slop.RingTheorems.T_521
public import DartLean.Slop.RingTheorems.T_102
public import DartLean.Slop.RingTheorems.T_131
public import DartLean.Slop.RingTheorems.T_380
public import DartLean.Slop.RingTheorems.T_414
public import DartLean.Slop.RingTheorems.T_100026
public import DartLean.Slop.RingTheorems.T_100813
public import DartLean.Slop.Divisibility.BeauregardPRI
public import DartLean.Slop.Divisibility.LeftOrePrincipalRight

@[expose] public section

universe u

namespace DartLean

/-! # `T_101000` — left fir ∧ right linearly compact ⟹ left principal ideal domain

**Proof.**  No published source is known for the rule; the argument generalizes Cohn's
(*Free Ideal Rings and Localization in General Rings* (2006)) proof of Thm 3.3.14 (`K⟦x; α⟧` with `α` not onto is not a left fir)
and uses his Lemma 3.3.13 (Chase's lemma, `DartLean.ChaseProduct.not_free_pi`).

0. *Structure from existing rules.*  A left fir is a semifir (`T_139`), hence a domain (`T_142`)
   with left ACCP (`T_100026`).  Right LC gives finite right uniform dimension (`T_520`), so `R` is
   a right Ore domain (`T_273`), hence right Bezout (`T_186`); right LC gives semiperfect
   (`T_521`), and a semiperfect domain is local (`T_102`, `T_131`, `T_380`); local right Bezout is
   right uniserial (`T_414`).  Right uniserial with left ACCP (`T_100813`'s engine
   `ChainACCP.exists_forall_eq_unit_mul_pow` on `Rᵐᵒᵖ`) gives `x` with every `a ≠ 0` equal to
   `xᵏ u`, `u` a unit.  If `x` is a unit (or `0`), `R` is a division ring.
1. *Elementary consequences.*  The exponent `k` is unique, `⋂ xᴺR = 0`, `Rx ⊆ xR`
   (`r x` is a non-unit), and `u x = x u'` with `u'` a unit for every unit `u`.
2. *Completeness.*  Right linear compactness applied to the right ideals `xᴺR` makes every
   sequence `s` with `s (N+1) - s N ∈ xᴺR` converge, uniquely by `⋂ xᴺR = 0`.
3. *`xR ⊆ Rx`.*  Otherwise pick a unit `c` with `x c ∉ Rx` and let
   `φ f = Σₙ fₙ x c xⁿ` (a limit, step 2).  `φ` is left `R`-linear and
   `φ f = f₀ (x c) + φ (tail f) x`.  If `φ f = 0` and `f₀ ≠ 0` then `f₀ (x c) ∈ Rx`; writing
   `f₀ = xᵉw` and comparing exponents forces `x c ∈ Rx`.  So `φ` is injective and the left ideal
   `φ(R^ℕ) ≅ R^ℕ` is free (left fir), contradicting Chase's lemma (UGN holds since `Rᵐᵒᵖ` is a
   principal ideal ring).
4. *Conclusion.*  `xR = Rx`, so every `a ≠ 0` is `w xᵏ` with `w` a unit, and every left ideal is
   `R xᵏ` (`ChainACCP.isPrincipalIdealRing_of_forall_eq_unit_mul_pow`).
-/

namespace FirLinearCompact

open MulOpposite ChaseProduct

variable {R : Type u} [Ring R] [IsDomain R]

section Core

variable {x : R} (hx0 : x ≠ 0) (hxu : ¬IsUnit x)
  (hx : ∀ a : R, a ≠ 0 → ∃ k : ℕ, ∃ u : R, IsUnit u ∧ a = x ^ k * u)
include hx0 hxu hx

omit hxu hx in
theorem pow_cancel {n : ℕ} {a b : R} (h : x ^ n * a = x ^ n * b) : a = b :=
  mul_left_cancel₀ (pow_ne_zero n hx0) h

omit hx0 hx in
theorem not_eq_x_mul_of_isUnit {u y : R} (hu : IsUnit u) (h : u = x * y) : False := by
  obtain ⟨u, rfl⟩ := hu
  exact hxu (DartLean.LeftOrePRI.isUnit_of_mul_eq_one' (b := y * ↑u⁻¹) (by rw [← mul_assoc, ← h, Units.mul_inv]))

omit hx in
theorem exp_unique {k m : ℕ} {u v : R} (hu : IsUnit u) (hv : IsUnit v)
    (h : x ^ k * u = x ^ m * v) : k = m := by
  rcases lt_trichotomy k m with hkm | hkm | hkm
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkm
    rw [show k + d + 1 = k + (d + 1) from by omega, pow_add, mul_assoc, pow_succ', mul_assoc] at h
    exact not_eq_x_mul_of_isUnit hxu hu (pow_cancel hx0 h)
  · exact hkm
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkm
    rw [show m + d + 1 = m + (d + 1) from by omega, pow_add, mul_assoc, pow_succ', mul_assoc] at h
    exact not_eq_x_mul_of_isUnit hxu hv (pow_cancel hx0 h).symm

omit [IsDomain R] hx0 hxu in
theorem mem_x_of_not_isUnit {a : R} (ha : ¬IsUnit a) : ∃ y, a = x * y := by
  by_cases h0 : a = 0
  · exact ⟨0, by rw [h0, mul_zero]⟩
  obtain ⟨k, u, hu, rfl⟩ := hx a h0
  rcases k with _ | k
  · exact absurd (by simpa using hu) ha
  · exact ⟨x ^ k * u, by rw [pow_succ', mul_assoc]⟩

omit hx0 in
theorem mul_x_mem (r : R) : ∃ s, r * x = x * s := by
  refine mem_x_of_not_isUnit hx fun h => hxu ?_
  obtain ⟨w, hw⟩ := h.exists_left_inv
  exact DartLean.LeftOrePRI.isUnit_of_mul_eq_one' (b := w * r) (DartLean.BeauregardPRI.mul_eq_one_comm' (by rw [mul_assoc]; exact hw))

omit hx0 in
theorem mul_pow_mem (n : ℕ) (r : R) : ∃ s, r * x ^ n = x ^ n * s := by
  induction n generalizing r with
  | zero => exact ⟨r, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih r
    obtain ⟨t, ht⟩ := mul_x_mem hxu hx s
    exact ⟨t, by rw [pow_succ, ← mul_assoc, hs, mul_assoc, ht, ← mul_assoc]⟩

theorem unit_mul_x {u : R} (hu : IsUnit u) : ∃ u', IsUnit u' ∧ u * x = x * u' := by
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨u', hu'⟩ := mul_x_mem hxu hx (u : R)
  obtain ⟨u'', hu''⟩ := mul_x_mem hxu hx (↑u⁻¹ : R)
  refine ⟨u', DartLean.LeftOrePRI.isUnit_of_mul_eq_one' (b := u'') ?_, hu'⟩
  have : x * 1 = x * (u' * u'') := by
    calc x * 1 = (u : R) * (↑u⁻¹ * x) := by rw [← mul_assoc, Units.mul_inv, one_mul, mul_one]
      _ = x * (u' * u'') := by rw [hu'', ← mul_assoc, hu', mul_assoc]
  exact (mul_left_cancel₀ hx0 this).symm

theorem unit_mul_pow {u : R} (hu : IsUnit u) (n : ℕ) : ∃ u', IsUnit u' ∧ u * x ^ n = x ^ n * u' := by
  induction n with
  | zero => exact ⟨u, hu, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, hv'⟩ := ih
    obtain ⟨w, hw, hw'⟩ := unit_mul_x hx0 hxu hx hv
    exact ⟨w, hw, by rw [pow_succ, ← mul_assoc, hv', mul_assoc, hw', ← mul_assoc]⟩

omit hx0 in
theorem mul_mem_powMul {N : ℕ} (r : R) {a : R} (ha : a ∈ powMul x N) : r * a ∈ powMul x N := by
  obtain ⟨y, rfl⟩ := ha
  obtain ⟨s, hs⟩ := mul_pow_mem hxu hx N r
  exact ⟨s * y, by rw [← mul_assoc, hs, mul_assoc]⟩

omit hx0 in
theorem mul_x_mem_powMul {N : ℕ} {a : R} (ha : a ∈ powMul x N) : a * x ∈ powMul x (N + 1) := by
  obtain ⟨y, rfl⟩ := ha
  obtain ⟨s, hs⟩ := mul_x_mem hxu hx y
  exact ⟨s, by rw [mul_assoc, hs, ← mul_assoc, pow_succ]⟩

theorem not_mem_powMul (z : R) (hz : z ≠ 0) : ∃ m, z ∉ powMul x m := by
  obtain ⟨k, u, hu, rfl⟩ := hx z hz
  refine ⟨k + 1, fun ⟨y, hy⟩ => ?_⟩
  rw [pow_succ, mul_assoc] at hy
  exact not_eq_x_mul_of_isUnit hxu hu (pow_cancel hx0 hy)

theorem eq_zero_of_forall_mem {z : R} (h : ∀ N, z ∈ powMul x N) : z = 0 := by
  by_contra hz
  obtain ⟨m, hm⟩ := not_mem_powMul hx0 hxu hx z hz
  exact hm (h m)

theorem lim_unique {s : ℕ → R} {L L' : R} (hL : ∀ N, L - s N ∈ powMul x N)
    (hL' : ∀ N, L' - s N ∈ powMul x N) : L = L' := by
  refine sub_eq_zero.mp (eq_zero_of_forall_mem hx0 hxu hx fun N => ?_)
  have : L - L' = (L - s N) - (L' - s N) := by abel
  rw [this]
  exact sub_mem (hL N) (hL' N)

omit [IsDomain R] hx0 hxu hx in
/-- **Completeness** from right linear compactness. -/
theorem exists_lim (hlc : P_170.right R) (s : ℕ → R) (hs : ∀ N, s (N + 1) - s N ∈ powMul x N) :
    ∃ L, ∀ N, L - s N ∈ powMul x N := by
  have tele : ∀ N M, N ≤ M → s M - s N ∈ powMul x N := by
    intro N M hNM
    induction M, hNM using Nat.le_induction with
    | base => rw [sub_self]; exact zero_mem _
    | succ M hNM ih =>
      have : s (M + 1) - s N = (s (M + 1) - s M) + (s M - s N) := by abel
      rw [this]
      exact add_mem (powMul_antitone x hNM (hs M)) ih
  have key : ∀ N (a : R), a ∈ powMul x N ↔ op a ∈ Ideal.span {op (x ^ N)} := by
    intro N a
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨op y, by rw [op_mul]⟩
    · rintro ⟨y, hy⟩; exact ⟨unop y, by rw [← unop_op a, ← hy, unop_mul, unop_op]⟩
  obtain ⟨X, hX⟩ := hlc (ULift.{u} ℕ) (fun i => Ideal.span {op (x ^ i.down)})
    (fun i => op (s i.down)) (by
      intro t
      refine ⟨op (s (t.sup fun i => i.down)), fun i hi => ?_⟩
      rw [← op_sub, ← key]
      exact tele _ _ (Finset.le_sup (f := fun i : ULift.{u} ℕ => i.down) hi))
  refine ⟨unop X, fun N => ?_⟩
  rw [key, op_sub, op_unop]
  exact hX ⟨N⟩

/-- The key step: if `x c ∉ R x` for a unit `c`, and all left ideals are free, contradiction. -/
theorem false_of_not_mem [RankCondition R] (hlc : P_170.right R)
    (hfree : ∀ I : Ideal R, Module.Free R I) {c : R} (hc : IsUnit c)
    (hbad : ∀ t : R, x * c ≠ t * x) : False := by
  classical
  let term : (ℕ → R) → ℕ → R := fun f n => f n * (x * c * x ^ n)
  let psum : (ℕ → R) → ℕ → R := fun f N => ∑ n ∈ Finset.range N, term f n
  have hterm : ∀ f n, term f n ∈ powMul x n := by
    intro f n
    refine mul_mem_powMul hxu hx _ ?_
    rw [mul_assoc]
    refine mul_mem_powMul hxu hx _ ?_
    obtain ⟨s, hs⟩ := mul_pow_mem hxu hx n c
    exact ⟨s, hs⟩
  have hps : ∀ f N, psum f (N + 1) - psum f N ∈ powMul x N := by
    intro f N
    simp only [psum, Finset.sum_range_succ, add_sub_cancel_left]
    exact hterm f N
  choose L hL using fun f => exists_lim hlc (psum f) (hps f)
  have uniq := fun {s : ℕ → R} {a b : R} => @lim_unique R _ _ x hx0 hxu hx s a b
  let φ : (ℕ → R) →ₗ[R] R :=
    { toFun := L
      map_add' := by
        intro f g
        refine uniq (hL (f + g)) fun N => ?_
        have e : psum (f + g) N = psum f N + psum g N := by
          simp only [psum, term, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        have : L f + L g - psum (f + g) N = (L f - psum f N) + (L g - psum g N) := by
          rw [e]; abel
        rw [this]
        exact add_mem (hL f N) (hL g N)
      map_smul' := by
        intro r f
        refine uniq (hL (r • f)) fun N => ?_
        have e : psum (r • f) N = r * psum f N := by
          simp only [psum, term, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
        rw [RingHom.id_apply, smul_eq_mul, e, ← mul_sub]
        exact mul_mem_powMul hxu hx r (hL f N) }
  have hφ : ∀ f, φ f = L f := fun f => rfl
  -- recursion `φ f = f₀ (x c) + φ (tail f) x`
  have hrec : ∀ f : ℕ → R, L f = f 0 * (x * c) + L (fun n => f (n + 1)) * x := by
    intro f
    refine uniq (hL f) fun N => ?_
    rcases N with _ | N
    · exact mem_powMul_zero x _
    · have e : psum f (N + 1) = f 0 * (x * c) + psum (fun n => f (n + 1)) N * x := by
        simp only [psum, term]
        rw [Finset.sum_range_succ', Finset.sum_mul, pow_zero, mul_one, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [pow_succ]; simp only [mul_assoc]
      rw [e, add_sub_add_left_eq_sub, ← sub_mul]
      exact mul_x_mem_powMul hxu hx (hL _ N)
  -- the exponent comparison
  have hA : ∀ a s : R, a ≠ 0 → a * (x * c) = s * x → False := by
    intro a s ha h
    obtain ⟨e, w, hw, rfl⟩ := hx a ha
    obtain ⟨w₁, hw₁, hww₁⟩ := unit_mul_x hx0 hxu hx hw
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h
      rcases mul_eq_zero.mp h with h | h
      · exact ha h
      · rcases mul_eq_zero.mp h with h | h
        · exact hx0 h
        · exact hc.ne_zero h
    obtain ⟨k, v, hv, rfl⟩ := hx s hs0
    obtain ⟨v₁, hv₁, hvv₁⟩ := unit_mul_x hx0 hxu hx hv
    have h1 : x ^ (e + 1) * (w₁ * c) = x ^ (k + 1) * v₁ := by
      calc x ^ (e + 1) * (w₁ * c) = x ^ e * (x * w₁) * c := by
            rw [pow_succ]; simp only [mul_assoc]
        _ = x ^ e * w * (x * c) := by rw [← hww₁]; simp only [mul_assoc]
        _ = x ^ k * v * x := h
        _ = x ^ (k + 1) * v₁ := by rw [mul_assoc, hvv₁, ← mul_assoc, ← pow_succ]
    have hek := exp_unique hx0 hxu (hw₁.mul hc) hv₁ h1
    rw [hek] at h1
    have h2 : w₁ * c = v₁ := pow_cancel hx0 h1
    obtain ⟨w, rfl⟩ := hw
    apply hbad (↑w⁻¹ * v)
    calc x * c = ↑w⁻¹ * (↑w * x * c) := by rw [mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑w⁻¹ * (x * v₁) := by rw [hww₁, mul_assoc, h2]
      _ = ↑w⁻¹ * v * x := by rw [← hvv₁, mul_assoc]
  have hstep : ∀ f, L f = 0 → f 0 = 0 ∧ L (fun n => f (n + 1)) = 0 := by
    intro f hf
    rw [hrec f] at hf
    have h0 : f 0 = 0 := by
      by_contra h0
      exact hA (f 0) (-L (fun n => f (n + 1))) h0 (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hf)
    refine ⟨h0, ?_⟩
    rw [h0, zero_mul, zero_add] at hf
    exact (mul_eq_zero.mp hf).resolve_right hx0
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun f hf => funext fun n => ?_
    induction n generalizing f with
    | zero => exact (hstep f hf).1
    | succ n ih => exact ih (fun n => f (n + 1)) (hstep f hf).2
  have := hfree (LinearMap.range φ)
  exact not_free_pi x (fun a b h => mul_left_cancel₀ hx0 h) (not_mem_powMul hx0 hxu hx)
    (Module.Free.of_equiv (LinearEquiv.ofInjective φ hinj).symm)

/-- `xR ⊆ Rx`. -/
theorem x_mul_mem [RankCondition R] (hlc : P_170.right R)
    (hfree : ∀ I : Ideal R, Module.Free R I) (c : R) : ∃ t, x * c = t * x := by
  by_cases hc0 : c = 0
  · exact ⟨0, by rw [hc0, mul_zero, zero_mul]⟩
  obtain ⟨j, u, hu, rfl⟩ := hx c hc0
  obtain ⟨t, ht⟩ : ∃ t, x * u = t * x := by
    by_contra h
    push Not at h
    exact false_of_not_mem hx0 hxu hx hlc hfree hu h
  exact ⟨x ^ j * t, by rw [← mul_assoc, ← pow_succ', pow_succ, mul_assoc, ht, mul_assoc]⟩

/-- Every nonzero element is a unit times a power of `x`. -/
theorem eq_unit_mul_pow [RankCondition R] (hlc : P_170.right R)
    (hfree : ∀ I : Ideal R, Module.Free R I) (a : R) (ha : a ≠ 0) :
    ∃ k : ℕ, ∃ w : R, IsUnit w ∧ a = w * x ^ k := by
  have hcomm : ∀ (k : ℕ) (u : R), ∃ w, x ^ k * u = w * x ^ k := by
    intro k
    induction k with
    | zero => intro u; exact ⟨u, by simp⟩
    | succ k ih =>
      intro u
      obtain ⟨t, ht⟩ := x_mul_mem hx0 hxu hx hlc hfree u
      obtain ⟨w, hw⟩ := ih t
      refine ⟨w, ?_⟩
      calc x ^ (k + 1) * u = x ^ k * (x * u) := by rw [pow_succ, mul_assoc]
        _ = x ^ k * t * x := by rw [ht, mul_assoc]
        _ = w * x ^ k * x := by rw [hw]
        _ = w * x ^ (k + 1) := by rw [mul_assoc, ← pow_succ]
  obtain ⟨k, u, hu, rfl⟩ := hx a ha
  obtain ⟨w, hw⟩ := hcomm k u
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hw
    exact ha hw
  obtain ⟨j, v, hv, rfl⟩ := hx w hw0
  obtain ⟨v', hv', hvv'⟩ := unit_mul_pow hx0 hxu hx hv k
  have h1 : x ^ k * u = x ^ (j + k) * v' := by rw [hw, mul_assoc, hvv', ← mul_assoc, ← pow_add]
  have hj : j = 0 := by have := exp_unique hx0 hxu hu hv' h1; omega
  subst hj
  exact ⟨k, v, by simpa using hv, by rw [hw, pow_zero, one_mul]⟩

end Core

end FirLinearCompact

variable {R : Type u} [Ring R]

open MulOpposite in
/-- **T_101000** (DaRT side codes `2:93 ∧ 3:170 ⟹ 2:65`): *a left fir that is right linearly compact
is a left principal ideal domain.* -/
@[dart_ring_theorem]
theorem T_101000 : P_93.left R ∧ P_170.right R → P_65.left R := by
  rintro ⟨h93, h170⟩
  have h15 : P_15 R := T_139 (Or.inl h93)
  have h8 : P_8 R := T_142 h15
  have : IsDomain R := h8
  have h85 : P_85.right R := T_520 (R := Rᵐᵒᵖ) h170
  have h69 : P_69.right R := (T_273 (R := R)).mpr ⟨h8, h85⟩
  have h15op : P_15 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_15).mp h15
  have h68 : P_68.right R := (T_186 (R := Rᵐᵒᵖ)).mpr ⟨h69, h15op⟩
  have h67 : P_67.right R := h68.2
  have h47 : P_47 R := T_131 (T_102 (T_521 h170))
  have h37 : P_37 R := by
    intro e he
    have : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have h23 : P_23 R := (T_380 (R := R)).mp ⟨h47, h37⟩
  have h23op : P_23 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_23).mp h23
  have h76 : P_76.right R := (T_414 (R := Rᵐᵒᵖ)).mp ⟨h67, h23op⟩
  have h88 : P_88.left R := T_100026 h93
  have : IsLocalRing Rᵐᵒᵖ := h23op
  obtain ⟨p, hp⟩ := ChainACCP.exists_forall_eq_unit_mul_pow (R := Rᵐᵒᵖ)
    (UniserialNoeth.lc_of_P76 h76) (RingProperty.right_op_of_left R h88)
  have : IsPrincipalIdealRing Rᵐᵒᵖ := ChainACCP.isPrincipalIdealRing_of_forall_eq_unit_mul_pow hp
  have : RankCondition R := MulOpposite.rankCondition_iff.mp inferInstance
  have hx : ∀ a : R, a ≠ 0 → ∃ k : ℕ, ∃ u : R, IsUnit u ∧ a = p.unop ^ k * u := by
    intro a ha
    obtain ⟨k, w, hw, hkw⟩ := hp (op a) (op_ne_zero_iff a |>.mpr ha)
    exact ⟨k, w.unop, hw.unop, by rw [← unop_op a, hkw, unop_mul, unop_pow]⟩
  refine ⟨h8, ?_⟩
  by_cases hdiv : ∀ a : R, a ≠ 0 → IsUnit a
  · exact ChainACCP.isPrincipalIdealRing_of_forall_eq_unit_mul_pow (p := (1 : R))
      fun a ha => ⟨0, a, hdiv a ha, by simp⟩
  push Not at hdiv
  obtain ⟨a, ha0, hau⟩ := hdiv
  obtain ⟨k, u, hu, rfl⟩ := hx a ha0
  have hk : k ≠ 0 := by rintro rfl; exact hau (by simpa using hu)
  have hx0 : p.unop ≠ 0 := by
    rintro h
    rw [h, zero_pow hk, zero_mul] at ha0
    exact ha0 rfl
  have hxu : ¬IsUnit p.unop := fun h => hau ((h.pow k).mul hu)
  exact ChainACCP.isPrincipalIdealRing_of_forall_eq_unit_mul_pow
    (FirLinearCompact.eq_unit_mul_pow hx0 hxu hx h170 h93.1)

/-- The mirror of **T_101000**: *a right fir that is left linearly compact is a right principal
ideal domain.* -/
theorem T_101000_right : P_93.right R ∧ P_170.left R → P_65.right R := fun ⟨h93, h170⟩ =>
  T_101000 (R := Rᵐᵒᵖ) ⟨h93, RingProperty.right_op_of_left R h170⟩

end DartLean
