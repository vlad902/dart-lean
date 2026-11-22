module

public import DartLean.Slop.Divisibility.ChainRingBezout
public import DartLean.Slop.Rings.R_220.ImageZ2
public import DartLean.Slop.Rings.R_220.Properties

@[expose] public section

namespace DartLean

namespace R_220

/-! # `R_220` is not coherent

Take `x = ∑_{k odd} (2 e_{2^k} − e_{2^{k+1}})`, the element supported on the powers of `2` with
coefficient `2` at odd exponents and `−1` at even exponents `≥ 2`. Its ghost coordinate at `n`
depends only on `v = v₂(n)`: it is `2^{v+1}` for `v` odd and `0` for `v` even.

* `yᵢ = 2 e_{4^i} − e_{2·4^i}` has ghost support `{n : v₂(n) = 2i}`, so `yᵢ x = 0`.
* If `s x = 0` then `ψ_{2^{2i+1}} s = 0`, so `2^{2i+1} ∣ ψ_{4^i} s` (`ψ_sub_ψ_dvd_pow`). The bits
  `Vᵢ(s) = ψ_{4^i}(s) / 2^{2i+1} mod 2` are additive on `ann(x)` and `R`-linear through
  `ψ₁ mod 2`, and `Vᵢ(yⱼ) = [i = j]`.

So `ann(x)` maps onto `𝔽₂^{r+1}` for every `r`, while `r` generators span at most an `r`-dimensional
image: `ann(x)` is not finitely generated, and `(x)` is not finitely presented. -/

/-- `ψ_n` of a `p`-power-supported element only sees `v_p(n)`. -/
theorem ψ_ppow_any {p : ℕ} (hp : p.Prime) (c : ℕ → ℤ) (n : ℕ+) :
    ψ n (ppow p c) = ∑ j ∈ Finset.range ((n : ℕ).factorization p + 1), (p : ℤ) ^ j * c j := by
  set v := (n : ℕ).factorization p
  have hsub : (p ^ v).divisors ⊆ (n : ℕ).divisors :=
    Nat.divisors_subset_of_dvd n.ne_zero (Nat.ordProj_dvd n p)
  rw [ψ_apply, ghost_apply, ← Finset.sum_subset hsub ?_]
  · rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Nat.cast_pow]
    rw [coeff_ppow hp.one_lt]
  · intro d hd hdv
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have : coeff (ppow p c) d = 0 := by
      simp only [coeff, hd0, ↓reduceDIte]
      change (if d = p ^ Nat.log p d then c (Nat.log p d) else 0) = 0
      rw [ite_eq_right]
      intro heq
      apply hdv
      have hle : Nat.log p d ≤ v :=
        (hp.pow_dvd_iff_le_factorization n.ne_zero).1 (heq ▸ Nat.dvd_of_mem_divisors hd)
      exact Nat.mem_divisors.2 ⟨heq ▸ pow_dvd_pow p hle, pow_ne_zero _ hp.ne_zero⟩
    rw [this, mul_zero]

/-- Coefficients of `x`: `0` at `2^0`, `2` at odd exponents, `−1` at even exponents `≥ 2`. -/
def cx (j : ℕ) : ℤ := if j = 0 then 0 else if j % 2 = 1 then 2 else -1

theorem sum_cx (v : ℕ) :
    ∑ j ∈ Finset.range (v + 1), (2 : ℤ) ^ j * cx j = if v % 2 = 1 then 2 ^ (v + 1) else 0 := by
  induction v with
  | zero => simp [cx]
  | succ v ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · have h' : (v + 1) % 2 = 1 := by omega
      simp [cx, h, h', pow_succ]
    · have h' : (v + 1) % 2 = 0 := by omega
      simp [cx, h, h', pow_succ]

/-- The element `x`. -/
def xc : R_220 := ppow 2 cx

theorem ψ_xc (n : ℕ+) :
    ψ n xc = if (n : ℕ).factorization 2 % 2 = 1 then 2 ^ ((n : ℕ).factorization 2 + 1) else 0 := by
  rw [xc, ψ_ppow_any Nat.prime_two]
  exact_mod_cast sum_cx _

/-- `yᵢ = 2 e_{2^{2i}} − e_{2^{2i+1}}`. -/
def yc (i : ℕ) : R_220 := 2 * e (2 ^ (2 * i)) - e (2 ^ (2 * i + 1))

theorem ψ_yc (i : ℕ) (n : ℕ+) :
    ψ n (yc i) = (if 2 ^ (2 * i) ∣ (n : ℕ) then 2 * 2 ^ (2 * i) else 0) -
      (if 2 ^ (2 * i + 1) ∣ (n : ℕ) then 2 ^ (2 * i + 1) else 0) := by
  rw [yc, map_sub, map_mul, map_ofNat, ψ_e n (by positivity), ψ_e n (by positivity)]
  push_cast
  split_ifs <;> ring

theorem yc_mul_xc (i : ℕ) : yc i * xc = 0 := eq_zero_of_ψ fun n ↦ by
  rw [map_mul, ψ_yc, ψ_xc]
  have hf := Nat.prime_two.pow_dvd_iff_le_factorization (k := 2 * i) n.ne_zero
  have hf' := Nat.prime_two.pow_dvd_iff_le_factorization (k := 2 * i + 1) n.ne_zero
  by_cases h1 : 2 ^ (2 * i) ∣ (n : ℕ) <;> by_cases h2 : 2 ^ (2 * i + 1) ∣ (n : ℕ)
  · simp only [h1, h2, ite_true]; ring
  · have : (n : ℕ).factorization 2 % 2 = 0 := by
      have := hf.1 h1; have := mt hf'.2 h2; omega
    simp [h1, h2, this]
  · exact absurd ((pow_dvd_pow 2 (Nat.le_succ _)).trans h2) h1
  · simp [h1, h2]

theorem factorization_two_pow (k : ℕ) : (((2 : ℕ+) ^ k : ℕ+) : ℕ).factorization 2 = k := by
  simp [PNat.pow_coe, Nat.prime_two.factorization_self]

/-- On `ann(x)`, `2^{2i+1} ∣ ψ_{4^i}`. -/
theorem dvd_of_mul_xc {s : R_220} (hs : s * xc = 0) (i : ℕ) :
    (2 : ℤ) ^ (2 * i + 1) ∣ ψ (2 ^ (2 * i)) s := by
  have h := congrArg (ψ (2 ^ (2 * i + 1))) hs
  rw [map_mul, ψ_xc, factorization_two_pow, map_zero] at h
  have hodd : (2 * i + 1) % 2 = 1 := by omega
  rw [ite_eq_left hodd] at h
  have h0 : ψ (2 ^ (2 * i + 1)) s = 0 :=
    (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ two_ne_zero)
  have hd := ψ_sub_ψ_dvd_pow s (k := 2 * i) Nat.prime_two (n := 2 ^ (2 * i + 1))
    (m := 2 ^ (2 * i)) (by rw [pow_succ, mul_comm, PNat.mul_coe]; rfl)
    (by rw [PNat.pow_coe]; rfl)
  rw [h0, zero_sub, dvd_neg] at hd
  exact_mod_cast hd

/-- `ψ_{2^l} ≡ ψ_1 (mod 2)`. -/
theorem two_dvd_ψ_two_pow_sub (a : R_220) (l : ℕ) : (2 : ℤ) ∣ ψ (2 ^ l) a - ψ 1 a := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · have h1 := ψ_prime_pow_congr a (q := 2) Nat.prime_two (j := 1) hl
    have h2 := ψ_sub_ψ_div_dvd a Nat.prime_two (n := 2) (m := 1) rfl
    simp only [pow_one, PNat.val_ofNat, Nat.cast_ofNat] at h1 h2
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this

/-- The bit vector `V s i = ψ_{4^i}(s) / 2^{2i+1} mod 2`. -/
noncomputable def V (r : ℕ) (s : R_220) : Fin (r + 1) → ZMod 2 :=
  fun i ↦ ((ψ (2 ^ (2 * (i : ℕ))) s / 2 ^ (2 * (i : ℕ) + 1) : ℤ) : ZMod 2)

theorem V_yc (r : ℕ) (j : Fin (r + 1)) : V r (yc j) = Pi.single j 1 := by
  funext i
  simp only [V, ψ_yc, PNat.pow_coe, PNat.val_ofNat]
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · have h1 : ¬ 2 ^ (2 * (j : ℕ)) ∣ 2 ^ (2 * (i : ℕ)) :=
      (Nat.pow_dvd_pow_iff_le_right (by norm_num)).not.mpr (by omega)
    have h2 : ¬ 2 ^ (2 * (j : ℕ) + 1) ∣ 2 ^ (2 * (i : ℕ)) :=
      (Nat.pow_dvd_pow_iff_le_right (by norm_num)).not.mpr (by omega)
    rw [Pi.single_eq_of_ne (Fin.ne_of_lt h)]
    simp [h1, h2]
  · have hij : i = j := Fin.ext h
    subst hij
    have h2 : ¬ 2 ^ (2 * (i : ℕ) + 1) ∣ 2 ^ (2 * (i : ℕ)) :=
      (Nat.pow_dvd_pow_iff_le_right (by norm_num)).not.mpr (by omega)
    rw [Pi.single_eq_same]
    simp only [dvd_refl, ite_true, h2, ite_false, sub_zero]
    rw [show (2 : ℤ) * 2 ^ (2 * (i : ℕ)) = 2 ^ (2 * (i : ℕ) + 1) by ring,
      Int.ediv_self (pow_ne_zero _ two_ne_zero)]
    simp
  · have h1 : 2 ^ (2 * (j : ℕ)) ∣ 2 ^ (2 * (i : ℕ)) := pow_dvd_pow 2 (by omega)
    have h2 : 2 ^ (2 * (j : ℕ) + 1) ∣ 2 ^ (2 * (i : ℕ)) := pow_dvd_pow 2 (by omega)
    rw [Pi.single_eq_of_ne (Fin.ne_of_gt h)]
    simp only [h1, h2, ite_true]
    rw [show (2 : ℤ) * 2 ^ (2 * (j : ℕ)) - 2 ^ (2 * (j : ℕ) + 1) = 0 by ring]
    simp

theorem V_add (r : ℕ) {s t : R_220} (hs : s * xc = 0) :
    V r (s + t) = V r s + V r t := by
  funext i
  simp only [V, Pi.add_apply, map_add]
  rw [Int.add_ediv_of_dvd_left (dvd_of_mul_xc hs i)]
  push_cast; rfl

theorem V_smul (r : ℕ) (a : R_220) {s : R_220} (hs : s * xc = 0) :
    V r (a * s) = ((ψ 1 a : ℤ) : ZMod 2) • V r s := by
  funext i
  simp only [V, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [Int.mul_ediv_assoc _ (dvd_of_mul_xc hs i), Int.cast_mul]
  congr 1
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mpr (by
    have := two_dvd_ψ_two_pow_sub a (2 * (i : ℕ))
    rw [← neg_sub]; exact_mod_cast this.neg_right)

theorem V_zero (r : ℕ) : V r 0 = 0 := by
  funext i; simp [V]

/-- **`ann(x)` is not finitely generated.** -/
theorem not_fg_ann : ¬ (leftAnnihilator ({xc} : Set R_220)).FG := by
  rintro ⟨G, hG0⟩
  classical
  have hG : Submodule.span R_220 (G : Set R_220) = leftAnnihilator {xc} := hG0
  set r := G.card
  set W := Submodule.span (ZMod 2) ((G.image (V r) : Finset _) : Set (Fin (r + 1) → ZMod 2))
  have hann : ∀ s, s ∈ Submodule.span R_220 (G : Set R_220) → s * xc = 0 := fun s hs ↦ by
    rw [hG] at hs; simpa using hs
  have hmem : ∀ s ∈ Submodule.span R_220 (G : Set R_220), V r s ∈ W := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs))
    | zero => rw [V_zero]; exact W.zero_mem
    | add s t hs ht ihs iht => rw [V_add r (hann s hs)]; exact W.add_mem ihs iht
    | smul a s hs ih => rw [smul_eq_mul, V_smul r a (hann s hs)]; exact W.smul_mem _ ih
  have htop : W = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← (Pi.basisFun (ZMod 2) (Fin (r + 1))).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [Pi.basisFun_apply, ← V_yc r j]
    refine hmem _ ?_
    rw [hG]
    exact (mem_leftAnnihilator_singleton).mpr (yc_mul_xc j)
  have h1 : Module.finrank (ZMod 2) W ≤ r :=
    (finrank_span_finset_le_card _).trans Finset.card_image_le
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at h1
  omega

end R_220

/-- **`RING_000220` is not coherent (left)**: the principal ideal `(x)` is not finitely
presented, since `ann(x)` is not finitely generated (`R_220.not_fg_ann`). -/
@[dart_ring_property]
theorem not_P_87_left_R_220 : ¬ P_87.left R_220 :=
  not_P_87_of_not_fg_leftAnnihilator R_220.not_fg_ann

/-- **`RING_000220` is not coherent (right)**, by commutativity. -/
@[dart_ring_property]
theorem not_P_87_right_R_220 : ¬ P_87.right R_220 := fun h ↦
  not_P_87_left_R_220 ((RingProperty.left_iff_right_of_isMulCommutative P_1_R_220).mpr h)

end DartLean
