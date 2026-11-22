module

public import DartLean.Slop.Idealization.TrivialExtensionOverInt
public import DartLean.Slop.Rings.R_97.Def
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

namespace DartLean

/-! # The module theory of `ℤ(2^∞) = ℚ_[2] ⧸ ℤ_[2]`

`DartLean/Slop/Modules/PruferPadic.lean` builds `Zpinf = ℚ_[2] ⧸ ℤ_[2]` and identifies it with the
`ℚ ⧸ ℤ_(2)` model.  This file supplies everything the two DART rings built on it —
`RING_000097 = [[ℤ_(2), ℤ_{2^∞}], [0, ℤ₂]]` and `RING_000122 = T(ℤ₂, ℚ₂/ℤ₂)` — need about it as a
*module*:

* **`exists_smul_eq_of_norm_le`** — the single computation behind everything: `mk s` lies in
  `ℤ_[2] ∙ mk q` as soon as `‖s‖ ≤ ‖q‖`, with the explicit scalar `s/q`.
* **divisibility** (`exists_smul_eq`, `exists_r69_smul_eq`): multiplication by a nonzero scalar is
  onto — `ℚ_[2]` is a field, so this is free.
* **uniseriality**: the cyclic submodules are comparable (`cyclic_comparable`), hence the whole
  submodule lattice is a chain, over `ℤ_[2]` (`submodule_padic_le_total`), over `ℤ_[2]ᵐᵒᵖ` and —
  the only nontrivial one — over `ℤ_(2)` (`submodule_r69_le_total`), where the point is that a
  `ℤ`-submodule is automatically `ℤ_[2]`-stable because `ℤ` is dense in `ℤ_[2]`
  (`exists_intCast_smul_eq`, by `PadicInt.appr`).
* **`end_eq_smul`** — *every* `ℤ_[2]`-endomorphism of `ℤ(2^∞)` is multiplication by a `2`-adic
  integer, i.e. `End(ℤ(2^∞)) = ℤ_2`.  This is the one place where completeness of `ℤ_[2]` is
  used (`IsPrecomplete`, via the `IsAdicComplete (maximalIdeal ℤ_[2]) ℤ_[2]` instance), and it is
  what makes `RING_000122` self-injective.
-/

namespace Zpinf

open PadicInt

/-! ### Scalar multiplication in the quotient -/

theorem smul_mk (c : ℤ_[2]) (q : ℚ_[2]) : c • mk q = mk ((c : ℚ_[2]) * q) := by
  rw [← Submodule.Quotient.mk_smul, Algebra.smul_def]
  norm_num

/-- A `2`-adic *number* of norm `≤ 1`, packaged as a `2`-adic integer. -/
def ofNormLe (x : ℚ_[2]) (h : ‖x‖ ≤ 1) : ℤ_[2] := ⟨x, h⟩

@[simp] theorem coe_ofNormLe (x : ℚ_[2]) (h : ‖x‖ ≤ 1) : ((ofNormLe x h : ℤ_[2]) : ℚ_[2]) = x := rfl

theorem coe_ne_zero {c : ℤ_[2]} (hc : c ≠ 0) : (c : ℚ_[2]) ≠ 0 := by
  intro h
  refine hc ?_
  have : ‖c‖ = 0 := by rw [show ‖c‖ = ‖(c : ℚ_[2])‖ from rfl, h, norm_zero]
  exact norm_eq_zero.mp this

/-- **The key computation**: `mk s ∈ ℤ_[2] ∙ mk q` whenever `‖s‖ ≤ ‖q‖`, with the scalar `s/q`. -/
theorem exists_smul_eq_of_norm_le {q s : ℚ_[2]} (h : ‖s‖ ≤ ‖q‖) :
    ∃ c : ℤ_[2], c • mk q = mk s := by
  rcases eq_or_ne q 0 with rfl | hq
  · refine ⟨0, ?_⟩
    have hs : s = 0 := by
      rw [← norm_eq_zero]
      have h0 := norm_nonneg s
      simp only [norm_zero] at h
      linarith
    rw [hs, zero_smul]
    exact (Submodule.Quotient.mk_zero _).symm
  · have hqn : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq
    have hnorm : ‖s * q⁻¹‖ ≤ 1 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv]
      exact (div_le_one hqn).mpr h
    refine ⟨ofNormLe (s * q⁻¹) hnorm, ?_⟩
    rw [smul_mk, coe_ofNormLe]
    congr 1
    field_simp

/-- Multiplication by a nonzero `2`-adic integer is **onto** `ℤ(2^∞)`: it is divisible. -/
theorem exists_smul_eq {c : ℤ_[2]} (hc : c ≠ 0) (x : Zpinf) : ∃ y : Zpinf, c • y = x := by
  induction x using Submodule.Quotient.induction_on with
  | H s =>
    refine ⟨mk ((c : ℚ_[2])⁻¹ * s), ?_⟩
    rw [smul_mk]
    congr 1
    field_simp [coe_ne_zero hc]

/-! ### Comparability of cyclic submodules -/

theorem cyclic_comparable (x y : Zpinf) :
    (∃ c : ℤ_[2], c • x = y) ∨ (∃ c : ℤ_[2], c • y = x) := by
  induction x using Submodule.Quotient.induction_on with
  | H q =>
    induction y using Submodule.Quotient.induction_on with
    | H s =>
      rcases le_total ‖s‖ ‖q‖ with h | h
      · exact Or.inl (exists_smul_eq_of_norm_le h)
      · exact Or.inr (exists_smul_eq_of_norm_le h)

theorem submodule_padic_le_total (X Y : Submodule ℤ_[2] Zpinf) : X ≤ Y ∨ Y ≤ X :=
  submodule_le_total_of_cyclic_comparable cyclic_comparable X Y

theorem cyclic_comparable_op (x y : Zpinf) :
    (∃ c : ℤ_[2]ᵐᵒᵖ, c • x = y) ∨ (∃ c : ℤ_[2]ᵐᵒᵖ, c • y = x) := by
  rcases cyclic_comparable x y with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨MulOpposite.op c, by rw [op_smul_eq]; exact hc⟩
  · exact Or.inr ⟨MulOpposite.op c, by rw [op_smul_eq]; exact hc⟩

theorem submodule_padicOp_le_total (X Y : Submodule ℤ_[2]ᵐᵒᵖ Zpinf) : X ≤ Y ∨ Y ≤ X :=
  submodule_le_total_of_cyclic_comparable cyclic_comparable_op X Y

/-! ### `ℤ` is dense in `ℤ_[2]`, so a `ℤ`-submodule is a `ℤ_[2]`-submodule -/

/-- Every `2`-adic scalar acts on a *given* element of `ℤ(2^∞)` the way some **integer** does:
`x` is killed by `2^n` for some `n`, and `ℤ` is `2`-adically dense. -/
theorem exists_intCast_smul_eq (c : ℤ_[2]) (x : Zpinf) :
    ∃ m : ℤ, ((m : ℤ_[2])) • x = c • x := by
  induction x using Submodule.Quotient.induction_on with
  | H q =>
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖q‖ ≤ 2 ^ n := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖q‖ (by norm_num : (1 : ℝ) < 2)
      exact ⟨n, hn.le⟩
    refine ⟨(PadicInt.appr c n : ℤ), ?_⟩
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n c)
    have hcm : c - ((PadicInt.appr c n : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ n * e := by
      push_cast
      exact he
    have hnorm : ‖(c : ℚ_[2]) - (((PadicInt.appr c n : ℤ) : ℤ_[2]) : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ n := by
      have h1 : ‖c - ((PadicInt.appr c n : ℤ) : ℤ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ n := by
        rw [hcm, norm_mul, norm_pow]
        calc ‖(2 : ℤ_[2])‖ ^ n * ‖e‖ ≤ ‖(2 : ℤ_[2])‖ ^ n * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one e) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ n := by
              rw [mul_one]
              congr 1
              simpa using PadicInt.norm_p (p := 2)
      simpa [PadicInt.norm_def] using h1
    rw [smul_mk, smul_mk, eq_comm, Submodule.Quotient.eq, mem_zpSub_iff]
    have : (c : ℚ_[2]) * q - (((PadicInt.appr c n : ℤ) : ℤ_[2]) : ℚ_[2]) * q
        = ((c : ℚ_[2]) - (((PadicInt.appr c n : ℤ) : ℤ_[2]) : ℚ_[2])) * q := by ring
    rw [this, norm_mul]
    calc ‖(c : ℚ_[2]) - (((PadicInt.appr c n : ℤ) : ℤ_[2]) : ℚ_[2])‖ * ‖q‖
        ≤ (2 : ℝ)⁻¹ ^ n * 2 ^ n :=
          mul_le_mul hnorm hn (norm_nonneg q) (by positivity)
      _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (by positivity)]

theorem r69ToPadic_intCast (m : ℤ) : R_69ToPadic (m : R_69) = (m : ℤ_[2]) := map_intCast _ m

theorem cyclic_comparable_r69 (x y : Zpinf) :
    (∃ a : R_69, a • x = y) ∨ (∃ a : R_69, a • y = x) := by
  have key : ∀ (c : ℤ_[2]) (z : Zpinf), ∃ a : R_69, a • z = c • z := by
    intro c z
    obtain ⟨m, hm⟩ := exists_intCast_smul_eq c z
    exact ⟨(m : R_69), by rw [r69_smul_def, r69ToPadic_intCast]; exact hm⟩
  rcases cyclic_comparable x y with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨a, ha⟩ := key c x
    exact Or.inl ⟨a, by rw [ha]; exact hc⟩
  · obtain ⟨a, ha⟩ := key c y
    exact Or.inr ⟨a, by rw [ha]; exact hc⟩

theorem submodule_r69_le_total (X Y : Submodule R_69 Zpinf) : X ≤ Y ∨ Y ≤ X :=
  submodule_le_total_of_cyclic_comparable cyclic_comparable_r69 X Y

/-! ### `ℤ_(2) → ℤ_[2]` is injective, so `ℤ(2^∞)` is `ℤ_(2)`-divisible too -/

theorem R_69ToPadic_injective : Function.Injective R_69ToPadic := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨⟨z, u⟩, hzu⟩ := IsLocalization.surj (M := m_69.primeCompl) (S := R_69) a
  have h1 : R_69ToPadic (algebraMap ℤ R_69 z) = 0 := by
    rw [← hzu, map_mul, ha, zero_mul]
  have h2 : ((z : ℤ) : ℤ_[2]) = 0 := by
    rw [← h1, R_69ToPadic, IsLocalization.lift_eq]
    rfl
  have hz : z = 0 := by exact_mod_cast h2
  have h3 : a * algebraMap ℤ R_69 (u : ℤ) = 0 := by rw [hzu, hz, map_zero]
  exact (IsLocalization.map_units R_69 u).mul_left_eq_zero.mp h3

theorem exists_r69_smul_eq {a : R_69} (ha : a ≠ 0) (x : Zpinf) : ∃ y : Zpinf, a • y = x := by
  have hne : R_69ToPadic a ≠ 0 := fun h => ha (R_69ToPadic_injective (by rw [h, map_zero]))
  obtain ⟨y, hy⟩ := exists_smul_eq hne x
  exact ⟨y, by rw [r69_smul_def]; exact hy⟩

/-! ### Faithfulness -/

theorem exists_smul_ne_zero {c : ℤ_[2]} (hc : c ≠ 0) : ∃ x : Zpinf, c • x ≠ 0 := by
  refine ⟨mk ((c : ℚ_[2])⁻¹ * (2 : ℚ_[2])⁻¹), ?_⟩
  rw [smul_mk]
  have hval : (c : ℚ_[2]) * ((c : ℚ_[2])⁻¹ * (2 : ℚ_[2])⁻¹) = (2 : ℚ_[2])⁻¹ := by
    field_simp [coe_ne_zero hc]
  rw [hval, Ne, mk_eq_zero_iff, not_le]
  have h := norm_inv_two_pow 1
  rw [pow_one, pow_one] at h
  rw [h]
  norm_num

theorem eq_zero_of_forall_smul_eq_zero {c : ℤ_[2]} (h : ∀ x : Zpinf, c • x = 0) : c = 0 := by
  by_contra hc
  obtain ⟨x, hx⟩ := exists_smul_ne_zero hc
  exact hx (h x)

/-! ### The generators `gen k = 1/2^k` and the annihilator calculus -/

theorem norm_two_padicInt : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using PadicInt.norm_p (p := 2)

theorem norm_two_pow_padicInt (k : ℕ) : ‖((2 : ℤ_[2]) ^ k)‖ = ((2 : ℝ) ^ k)⁻¹ := by
  rw [norm_pow, norm_two_padicInt, inv_pow]

/-- `d ∈ (2^k)` read as a norm inequality — the one place the `ℕ`-cast form of `p` is unfolded. -/
theorem mem_span_two_pow_iff (d : ℤ_[2]) (k : ℕ) :
    d ∈ (Ideal.span {(2 : ℤ_[2]) ^ k} : Ideal ℤ_[2]) ↔ ‖d‖ * (2 : ℝ) ^ k ≤ 1 := by
  have h := PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) d k
  rw [show ((2 : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) by norm_cast, zpow_neg, zpow_natCast,
    show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_cast] at h
  rw [← h, inv_eq_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]

/-- The element `1/2^k` of `ℤ(2^∞)`; it has order exactly `2^k`. -/
noncomputable def gen (k : ℕ) : Zpinf := mk (((2 : ℚ_[2]) ^ k)⁻¹)

theorem gen_def (k : ℕ) : gen k = mk (((2 : ℚ_[2]) ^ k)⁻¹) := rfl

theorem coe_two : ((2 : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) := by norm_cast

theorem two_smul_gen_succ (k : ℕ) : (2 : ℤ_[2]) • gen (k + 1) = gen k := by
  rw [gen_def, gen_def, smul_mk, coe_two]
  congr 1
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  rw [pow_succ]
  field_simp

theorem smul_gen_eq_zero_iff (d : ℤ_[2]) (k : ℕ) :
    d • gen k = 0 ↔ d ∈ (Ideal.span {(2 : ℤ_[2]) ^ k} : Ideal ℤ_[2]) := by
  rw [gen_def, smul_mk, mk_eq_zero_iff, norm_mul, DartLean.Zpinf.norm_inv_two_pow, mem_span_two_pow_iff]
  rfl

theorem two_pow_smul_gen (k : ℕ) : ((2 : ℤ_[2]) ^ k) • gen k = 0 :=
  (smul_gen_eq_zero_iff _ k).mpr (Ideal.mem_span_singleton_self _)

/-- The `2^k`-torsion of `ℤ(2^∞)` is exactly the cyclic submodule generated by `gen k`. -/
theorem exists_smul_gen_eq_of_two_pow_smul_eq_zero {x : Zpinf} {k : ℕ}
    (h : ((2 : ℤ_[2]) ^ k) • x = 0) : ∃ d : ℤ_[2], d • gen k = x := by
  induction x using Submodule.Quotient.induction_on with
  | H r =>
    rw [smul_mk, mk_eq_zero_iff, norm_mul,
      show ‖(((2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2])‖ = ((2 : ℝ) ^ k)⁻¹ from norm_two_pow_padicInt k] at h
    have hr : ‖r‖ ≤ (2 : ℝ) ^ k := by
      rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k), mul_one] at h
      exact h
    exact exists_smul_eq_of_norm_le (q := ((2 : ℚ_[2]) ^ k)⁻¹) (s := r) (by rw [DartLean.Zpinf.norm_inv_two_pow]; exact hr)

/-- Every element of `ℤ(2^∞)` is a multiple of one of the `gen k`. -/
theorem exists_eq_smul_gen (x : Zpinf) : ∃ (k : ℕ) (d : ℤ_[2]), x = d • gen k := by
  induction x using Submodule.Quotient.induction_on with
  | H q =>
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖q‖ ≤ 2 ^ k := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖q‖ (by norm_num : (1 : ℝ) < 2)
      exact ⟨k, hk.le⟩
    obtain ⟨d, hd⟩ := exists_smul_eq_of_norm_le (q := ((2 : ℚ_[2]) ^ k)⁻¹) (s := q)
      (by rw [DartLean.Zpinf.norm_inv_two_pow]; exact hk)
    exact ⟨k, d, hd.symm⟩

/-! ### Torsion order and the socle generator `gen 1` -/

theorem exists_two_pow_smul_eq_zero (x : Zpinf) : ∃ k : ℕ, ((2 : ℤ_[2]) ^ k) • x = 0 := by
  obtain ⟨k, d, rfl⟩ := exists_eq_smul_gen x
  exact ⟨k, by rw [smul_comm, two_pow_smul_gen, smul_zero]⟩

theorem two_pow_smul_eq_zero_of_le {x : Zpinf} {k l : ℕ} (h : ((2 : ℤ_[2]) ^ k) • x = 0)
    (hkl : k ≤ l) : ((2 : ℤ_[2]) ^ l) • x = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [pow_add, mul_comm, mul_smul, h, smul_zero]

theorem gen_one_ne_zero : gen 1 ≠ 0 := by
  rw [gen_def, Ne, mk_eq_zero_iff, not_le, DartLean.Zpinf.norm_inv_two_pow]
  norm_num

theorem two_smul_gen_one : (2 : ℤ_[2]) • gen 1 = 0 := by
  have h := two_pow_smul_gen 1
  rwa [pow_one] at h

/-- `1 < ‖q‖` forces `2 ≤ ‖q‖`: the norm on `ℚ_[2]` takes only the values `2^n`. -/
theorem two_le_norm_of_one_lt {q : ℚ_[2]} (h : 1 < ‖q‖) : (2 : ℝ) ≤ ‖q‖ := by
  by_contra hcon
  push Not at hcon
  have hlt : ‖q‖ < ((2 : ℕ) : ℝ) ^ ((0 : ℤ) + 1) := by
    rw [zero_add, zpow_one]
    simpa using hcon
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (p := 2) q 0).mpr hlt
  rw [zpow_zero] at this
  linarith

/-- Every nonzero element of `ℤ(2^∞)` has the order-`2` element `gen 1` in its cyclic
submodule. -/
theorem exists_smul_eq_gen_one {x : Zpinf} (hx : x ≠ 0) : ∃ b : ℤ_[2], b • x = gen 1 := by
  induction x using Submodule.Quotient.induction_on with
  | H q =>
    have h1 : 1 < ‖q‖ := by
      by_contra hcon
      push Not at hcon
      exact hx (mk_eq_zero_iff.mpr hcon)
    exact exists_smul_eq_of_norm_le (q := q) (s := ((2 : ℚ_[2]) ^ 1)⁻¹)
      (by rw [DartLean.Zpinf.norm_inv_two_pow]; simpa using two_le_norm_of_one_lt h1)

/-! ### `End_{ℤ_[2]}(ℤ(2^∞)) = ℤ_[2]` -/

/-- **Every `ℤ_[2]`-endomorphism of `ℤ(2^∞)` is multiplication by a `2`-adic integer.**

`μ (gen k)` is killed by `2^k`, hence equals `c k • gen k`; the `c k` are `2`-adically coherent
(`c k ≡ c (k+1) mod 2^k`, read off from `2 • gen (k+1) = gen k`), so completeness of `ℤ_[2]`
produces a single `β` with `β ≡ c k mod 2^k` for every `k`.  Since every element of `ℤ(2^∞)` is a
multiple of some `gen k`, `μ = β • ·`. -/
theorem end_eq_smul (μ : Zpinf →ₗ[ℤ_[2]] Zpinf) : ∃ β : ℤ_[2], ∀ x : Zpinf, μ x = β • x := by
  have hc : ∀ k : ℕ, ∃ d : ℤ_[2], μ (gen k) = d • gen k := by
    intro k
    have h0 : ((2 : ℤ_[2]) ^ k) • μ (gen k) = 0 := by
      rw [← map_smul, two_pow_smul_gen, map_zero]
    obtain ⟨d, hd⟩ := exists_smul_gen_eq_of_two_pow_smul_eq_zero h0
    exact ⟨d, hd.symm⟩
  choose c hcgen using hc
  have hstep : ∀ k : ℕ, c k - c (k + 1) ∈ (Ideal.span {(2 : ℤ_[2]) ^ k} : Ideal ℤ_[2]) := by
    intro k
    rw [← smul_gen_eq_zero_iff, sub_smul, sub_eq_zero, ← hcgen k]
    calc μ (gen k) = μ ((2 : ℤ_[2]) • gen (k + 1)) := by rw [two_smul_gen_succ]
      _ = (2 : ℤ_[2]) • μ (gen (k + 1)) := by rw [map_smul]
      _ = (2 : ℤ_[2]) • (c (k + 1) • gen (k + 1)) := by rw [hcgen]
      _ = c (k + 1) • ((2 : ℤ_[2]) • gen (k + 1)) := by rw [smul_comm]
      _ = c (k + 1) • gen k := by rw [two_smul_gen_succ]
  have hcoh : ∀ {m n : ℕ}, m ≤ n → c m - c n ∈ (Ideal.span {(2 : ℤ_[2]) ^ m} : Ideal ℤ_[2]) := by
    intro m n hmn
    induction n with
    | zero =>
      have hm : m = 0 := Nat.le_zero.mp hmn
      subst hm
      simp
    | succ n ih =>
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
        have h1 := ih hmn'
        have h2 : c n - c (n + 1) ∈ (Ideal.span {(2 : ℤ_[2]) ^ m} : Ideal ℤ_[2]) :=
          Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hmn') (hstep n)
        have hsplit : c m - c (n + 1) = (c m - c n) + (c n - c (n + 1)) := by ring
        rw [hsplit]
        exact Ideal.add_mem _ h1 h2
      · have hm : m = n + 1 := le_antisymm hmn hge
        subst hm
        simp
  obtain ⟨β, hβ⟩ := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal ℤ_[2]) (M := ℤ_[2]) c (by
    intro m n hmn
    simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem,
      PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      show ((2 : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) by norm_cast]
    exact hcoh hmn)
  have hβgen : ∀ k : ℕ, μ (gen k) = β • gen k := by
    intro k
    have hmem : c k - β ∈ (Ideal.span {(2 : ℤ_[2]) ^ k} : Ideal ℤ_[2]) := by
      have hk := hβ k
      simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem,
        PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
        show ((2 : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) by norm_cast] at hk
      exact hk
    have hz : (c k - β) • gen k = 0 := (smul_gen_eq_zero_iff _ k).mpr hmem
    rw [sub_smul, sub_eq_zero] at hz
    rw [hcgen k, hz]
  refine ⟨β, fun x => ?_⟩
  obtain ⟨k, d, rfl⟩ := exists_eq_smul_gen x
  rw [map_smul, hβgen k, smul_comm]

end Zpinf

end DartLean
