module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.Slop.RingProperties.P_161.Def
public import DartLean.Slop.FPF.CommFPFQuotientInjective


@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # `T_100673` — complete local ∧ FPF ∧ ¬self-injective ⟹ complete DVR

**Proof.**  One route goes through Faith–Pillay, *Classification of Commutative FPF Rings*
(Notas de Matemática 4, Univ. Murcia 1990), Thm 3.9 (local FPF ⟹ the zero-divisors form a waist
`Z` with `R ⧸ Z` a valuation domain).  The formalization avoids Thm 3.9; the one FPF-theoretic input
is Faith–Pillay Thm 2.21 ((1) ⟹ (2)) in the classical case (a commutative FPF ring whose regular
elements are units is self-injective, `CommFPFQuotientInjective.injective_of_classical_of_P_79`).
Let `R` be commutative local, `𝔪`-adically separated (`⋂ 𝔪ⁿ = 0`; completeness is only carried to
the conclusion), FPF and not self-injective.
1. *Divisibility.*  If `(a, b)` is faithful, FPF gives `φ(a) + ψ(b) = 1` with `φ, ψ : (a, b) → R`;
   one of `φ(a)`, `ψ(b)` is a unit, and `b φ(a) = a φ(b)` (linearity), so `a ∣ b` or `b ∣ a`.
2. *A regular `t ∈ 𝔪`.*  Otherwise every regular element is a unit and Thm 2.21 makes `R`
   self-injective.  By 1 (`(x, t)` is faithful) every `x` has `x ∣ t` or `t ∣ x`.
3. *`R` is a domain.*  If `z w = 0`, `w ≠ 0`, then `z ∤ t` (else `t w = 0`), so `t ∣ z`, `z = t z'`
   with `z' w = 0`; iterating, `z ∈ ⋂ tⁿ R ⊆ ⋂ 𝔪ⁿ = 0`.
4. *`R` is a valuation domain* by 1, and `𝔪 ≠ 𝔪²` (else `t ∈ ⋂ 𝔪ⁿ`).  For `π ∈ 𝔪 ∖ 𝔪²`, `π` is
   irreducible, and every `x ≠ 0` is `πⁿ y` with `π ∤ y`, whence `y` is a unit (`y ∣ π` would make
   `π ∣ y`).  So `R` is a DVR, complete by hypothesis.

So only `⋂ 𝔪ⁿ = 0` is used, not completeness.
-/

namespace CompleteLocalFPF

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-- **Step 1.** In a commutative local FPF ring, if `(a, b)` is faithful then `a ∣ b` or `b ∣ a`. -/
theorem dvd_or_dvd (h79 : P_79.left A) {a b : A}
    (hf : ∀ r : A, r * a = 0 → r * b = 0 → r = 0) : a ∣ b ∨ b ∣ a := by
  obtain ⟨φ, ψ, h⟩ := CommFPFQuotientInjective.exists_pair_eq_one h79 a b
    (fun r ha hb => hf r (by simpa using ha) (by simpa using hb))
  have ha : a ∈ Submodule.span A {a, b} := Submodule.subset_span (by simp)
  have hb : b ∈ Submodule.span A {a, b} := Submodule.subset_span (by simp)
  have key : ∀ χ : Submodule.span A {a, b} →ₗ[A] A,
      b * χ ⟨a, ha⟩ = a * χ ⟨b, hb⟩ := by
    intro χ
    rw [← smul_eq_mul, ← χ.map_smul, ← smul_eq_mul a, ← χ.map_smul]
    congr 1
    ext
    simp [mul_comm]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h with hu | hu
  · obtain ⟨v, hv⟩ := hu.exists_left_inv
    exact Or.inl ⟨v * φ ⟨b, hb⟩, by linear_combination (-b) * hv + v * key φ⟩
  · obtain ⟨v, hv⟩ := hu.exists_left_inv
    exact Or.inr ⟨v * ψ ⟨a, ha⟩, by linear_combination (-a) * hv - v * key ψ⟩

/-- **T_100673, core.** A commutative local ring with `⋂ 𝔪ⁿ = 0` that is FPF but not self-injective is
a discrete valuation ring. -/
theorem isDomain_and_isDVR (h79 : P_79.left A) (hnsi : ¬ Module.Injective A A)
    (hH : ∀ x : A, (∀ n : ℕ, x ∈ maximalIdeal A ^ n) → x = 0) :
    ∃ _ : IsDomain A, IsDiscreteValuationRing A := by
  classical
  -- Step 2: a regular element of `𝔪`
  obtain ⟨t, htm, htreg⟩ : ∃ t ∈ maximalIdeal A, ∀ y : A, y * t = 0 → y = 0 := by
    by_contra hcon
    push Not at hcon
    refine hnsi (CommFPFQuotientInjective.injective_of_classical_of_P_79 (fun x hx => ?_) h79)
    by_contra hxu
    obtain ⟨y, hy, hy0⟩ := hcon x ((mem_maximalIdeal x).mpr hxu)
    exact hy0 (hx y hy)
  have ht0 : t ≠ 0 := fun h => one_ne_zero (htreg 1 (by rw [h, mul_zero]))
  have htdvd : ∀ x : A, x ∣ t ∨ t ∣ x := fun x =>
    dvd_or_dvd h79 fun r _ hr => htreg r hr
  have hpowmem : ∀ (x : A) (n : ℕ), x ∈ maximalIdeal A → x ^ n ∈ maximalIdeal A ^ n :=
    fun x n hx => Ideal.pow_mem_pow hx n
  -- Step 3: no zero divisors
  have hnzd : ∀ z w : A, z * w = 0 → w ≠ 0 → z = 0 := by
    intro z w hzw hw
    have hstep : ∀ n : ℕ, ∃ z' : A, z = t ^ n * z' ∧ z' * w = 0 := by
      intro n
      induction n with
      | zero => exact ⟨z, by simp, hzw⟩
      | succ n ih =>
        obtain ⟨z', hz', hz'w⟩ := ih
        rcases htdvd z' with ⟨c, hc⟩ | ⟨c, hc⟩
        · exfalso
          apply hw
          apply htreg
          rw [mul_comm, hc, mul_assoc, mul_comm c, ← mul_assoc, hz'w, zero_mul]
        · refine ⟨c, by rw [hz', hc, pow_succ, mul_assoc], ?_⟩
          apply htreg
          rw [mul_assoc, mul_comm w, ← mul_assoc, mul_comm c, ← hc, hz'w]
    apply hH
    intro n
    obtain ⟨z', hz', -⟩ := hstep n
    rw [hz']
    exact Ideal.mul_mem_right _ _ (hpowmem t n htm)
  have : NoZeroDivisors A := ⟨fun {z w} h => by
    by_cases hw : w = 0
    · exact Or.inr hw
    · exact Or.inl (hnzd z w h hw)⟩
  have hdom : IsDomain A := NoZeroDivisors.to_isDomain A
  -- valuation property
  have hval : ∀ a b : A, a ∣ b ∨ b ∣ a := by
    intro a b
    by_cases ha : a = 0
    · exact Or.inr (by rw [ha]; exact dvd_zero b)
    · exact dvd_or_dvd h79 fun r hr _ => (mul_eq_zero.mp hr).resolve_right ha
  -- Step 4: a uniformizer
  obtain ⟨π, hπm, hπ2⟩ : ∃ π ∈ maximalIdeal A, π ∉ maximalIdeal A ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hle : ∀ n : ℕ, maximalIdeal A ≤ maximalIdeal A ^ (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro x hx
        have h2 := hcon x hx
        rw [pow_two] at h2
        rw [pow_succ]
        exact Ideal.mul_mono_left ih h2
    refine ht0 (hH t fun n => ?_)
    rcases n with _ | n
    · simp
    · exact hle n htm
  have hπu : ¬ IsUnit π := (mem_maximalIdeal π).mp hπm
  have hirr : Irreducible π := by
    refine irreducible_iff.mpr ⟨hπu, fun a b hab => ?_⟩
    by_contra hcon
    push Not at hcon
    apply hπ2
    rw [hab, pow_two]
    exact Ideal.mul_mem_mul ((mem_maximalIdeal a).mpr hcon.1) ((mem_maximalIdeal b).mpr hcon.2)
  refine ⟨hdom, IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨π, hirr, fun {x} hx => ?_⟩⟩
  have hex : ∃ n : ℕ, ¬ π ^ (n + 1) ∣ x := by
    by_contra hcon
    push Not at hcon
    refine hx (hH x fun n => ?_)
    rcases n with _ | n
    · simp
    · obtain ⟨c, hc⟩ := hcon n
      rw [hc]
      exact Ideal.mul_mem_right _ _ (hpowmem π _ hπm)
  set n := Nat.find hex with hn
  have hndvd : ¬ π ^ (n + 1) ∣ x := Nat.find_spec hex
  have hdvd : π ^ n ∣ x := by
    rcases hnn : n with _ | m
    · simp
    · have hlt : m < Nat.find hex := by omega
      have := Nat.find_min hex hlt
      push Not at this
      exact this
  obtain ⟨y, hy⟩ := hdvd
  have hπy : ¬ π ∣ y := fun ⟨c, hc⟩ => hndvd ⟨c, by rw [hy, hc, pow_succ, mul_assoc]⟩
  have hyu : IsUnit y := by
    by_contra hyu
    rcases hval y π with ⟨c, hc⟩ | h
    · rcases hirr.isUnit_or_isUnit hc with h | h
      · exact hyu h
      · obtain ⟨v, hv⟩ := h.exists_left_inv
        exact hπy ⟨v, by linear_combination (-y) * hv - v * hc⟩
    · exact hπy h
  exact ⟨n, hyu.unit, hy.symm⟩

end CompleteLocalFPF

variable {R : Type u} [Ring R]

/-- **T_100673** (matching `T_100673/LOG.yaml`, side codes `0:143 ∧ 2:79 ∧ ¬2:80 ⟹ 0:161`):
*a complete local ring that is FPF but not self-injective is a complete discrete valuation ring.* -/
@[dart_ring_theorem]
theorem T_100673 : P_143 R ∧ P_79.left R ∧ ¬ P_80.left R → P_161 R := by
  rintro ⟨h143, h79, h80⟩
  obtain ⟨hc, h143⟩ := h143
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨hloc, hcomp⟩ := h143
  have hH : ∀ x : R, (∀ n : ℕ, x ∈ maximalIdeal R ^ n) → x = 0 := by
    intro x hx
    refine IsHausdorff.haus (IsAdicComplete.toIsHausdorff (I := maximalIdeal R)) x fun n => ?_
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    exact hx n
  obtain ⟨hdom, hdvr⟩ := CompleteLocalFPF.isDomain_and_isDVR h79 h80 hH
  exact ⟨hc, hdom, hdvr, hcomp⟩

/-- **T_100673, mirror** (`0:143 ∧ 3:79 ∧ ¬3:80 ⟹ 0:161`): the ring is commutative, so the sides
agree. -/
theorem T_100673_right : P_143 R ∧ P_79.right R ∧ ¬ P_80.right R → P_161 R := by
  rintro ⟨h143, h79, h80⟩
  have hc : IsMulCommutative R := h143.1
  exact T_100673 ⟨h143, (RingProperty.left_iff_right_of_isMulCommutative hc).mpr h79,
    fun h => h80 ((RingProperty.left_iff_right_of_isMulCommutative hc).mp h)⟩

end DartLean
