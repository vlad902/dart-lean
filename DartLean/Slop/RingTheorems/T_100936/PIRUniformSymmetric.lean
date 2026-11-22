module

public import DartLean.Slop.Divisibility.PIRUniformFactors
public import DartLean.RingProperties.P_36.Def
public import DartLean.Slop.RingProperties.P_105.Def

@[expose] public section

/-! # Right uniform left principal ideal rings are symmetric and left uniform (T_100936)

Engine of `T_100936`.  Let `R` be a left PIR whose right ideals pairwise meet (`RightUniform`).

* *The left zero-divisors form a completely prime nilpotent ideal.*  `Z = {c | ∃ b ≠ 0, c b = 0}`
  is a left ideal closed under right multiplication (both by right uniformity), so a two-sided
  ideal (`zd`, `zd_isTwoSided`).  It is completely prime: if `a b c = 0` with `c ≠ 0`, then
  either `b c = 0` or `a (b c) = 0` (`zd_prime`).  It is nilpotent (`zd_nilpotent`): write
  `Z = R z` and `z b = 0`, `b ≠ 0`.  Since `R z` is two-sided, `z^k R ⊆ R z^k`, so the right
  annihilators `r(z^k)` are left ideals; by left Noetherianity `r(z^k) = r(z^{2k})` for some
  `k ≥ 1`.  If `z^k ≠ 0`, right uniformity gives `z^k s = b t ≠ 0`; then `z^{2k} s = 0`, so
  `z^k s = 0`: contradiction.
* *`Z = 0`*: `R` is a left Noetherian domain, hence symmetric and (Goldie) left Ore, i.e. left
  uniform.
* *`Z ≠ 0`*: `PIRUniform.isUnit_of_notMem` makes every element outside `Z` a unit, so with
  `Z = R a₀`: every `x ≠ 0` is `u a₀^i` with `u` a unit, and `a₀ v = v' a₀` with `v' ∉ Z` for
  `v ∉ Z` (else `a₀ ∈ R a₀²`, forcing `a₀ = 0`).  Hence a product of `u a₀^i`, `v a₀^j`,
  `w a₀^l` in any order is a unit times `a₀^{i+j+l}`: `R` is symmetric.  Every nonzero left ideal
  contains `a₀^m ≠ 0` (`Z^{m+1} = 0 ≠ Z^m`): `R` is left uniform.

This replaces the structure theory of A. V. Jategaonkar, *Left Principal Ideal Rings*, Lecture
Notes in Math. 123, Springer (1970) (Thm 4.1, Thm 7.1, Prop. 7.4, Lemma 7.6).
-/

universe u

namespace DartLean.PIRUniformSymmetric

open _root_.Ideal PIRUniform

variable {R : Type u} [Ring R]

/-- `P_105.right` gives elementwise right uniformity. -/
theorem rightUniform_of_P_105_right (h : P_105.right R) : RightUniform R := by
  intro x y hx hy
  have hX : Ideal.span {MulOpposite.op x} ≠ (⊥ : Ideal Rᵐᵒᵖ) := by
    rwa [Ne, Ideal.span_singleton_eq_bot, MulOpposite.op_eq_zero_iff]
  have hY : Ideal.span {MulOpposite.op y} ≠ (⊥ : Ideal Rᵐᵒᵖ) := by
    rwa [Ne, Ideal.span_singleton_eq_bot, MulOpposite.op_eq_zero_iff]
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h.2 _ _ hX hY)
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hw).1
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hw).2
  refine ⟨α.unop, β.unop, ?_, ?_⟩
  · have := congrArg MulOpposite.unop (hα.trans hβ.symm)
    simpa using this
  · intro h0
    apply hw0
    rw [← hα]
    apply MulOpposite.unop_injective
    simpa using h0

section ZeroDivisors

variable [Nontrivial R] (huni : RightUniform R)

/-- The left zero-divisors `{c | ∃ b ≠ 0, c b = 0}` of a right uniform ring, as a left ideal. -/
def zd : Ideal R where
  carrier := {c | ∃ b, b ≠ 0 ∧ c * b = 0}
  zero_mem' := ⟨1, one_ne_zero, zero_mul 1⟩
  add_mem' := by
    rintro c d ⟨b, hb, hcb⟩ ⟨b', hb', hdb⟩
    obtain ⟨s, t, hst, hne⟩ := huni b b' hb hb'
    refine ⟨b * s, hne, ?_⟩
    have e1 : c * (b * s) = 0 := by rw [← mul_assoc, hcb, zero_mul]
    have e2 : d * (b * s) = 0 := by rw [hst, ← mul_assoc, hdb, zero_mul]
    rw [add_mul, e1, e2, add_zero]
  smul_mem' := by
    rintro r c ⟨b, hb, hcb⟩
    exact ⟨b, hb, by rw [smul_eq_mul, mul_assoc, hcb, mul_zero]⟩

theorem mem_zd {c : R} : c ∈ zd huni ↔ ∃ b, b ≠ 0 ∧ c * b = 0 := Iff.rfl

theorem zd_isTwoSided : (zd huni).IsTwoSided := by
  refine ⟨fun s hc => ?_⟩
  obtain ⟨b, hb, hcb⟩ := (mem_zd huni).mp hc
  by_cases hs : s = 0
  · rw [hs, mul_zero]; exact (zd huni).zero_mem
  obtain ⟨p, q, hpq, hne⟩ := huni s b hs hb
  refine (mem_zd huni).mpr ⟨p, fun hp => hne (by rw [hp, mul_zero]), ?_⟩
  rw [mul_assoc, hpq, ← mul_assoc, hcb, zero_mul]

/-- The left zero-divisors form a completely prime ideal. -/
theorem zd_prime (a b : R) (h : a * b ∈ zd huni) : a ∈ zd huni ∨ b ∈ zd huni := by
  obtain ⟨c, hc, habc⟩ := (mem_zd huni).mp h
  by_cases hbc : b * c = 0
  · exact Or.inr ⟨c, hc, hbc⟩
  · exact Or.inl ⟨b * c, hbc, by rw [← mul_assoc]; exact habc⟩

/-- In a right uniform left Noetherian ring with `Z = R z` principal, `Z` is nilpotent. -/
theorem zd_nilpotent [IsPrincipalIdealRing R] : ∃ t, zd huni ^ t = ⊥ := by
  have h2 := zd_isTwoSided huni
  obtain ⟨z, hz⟩ := (IsPrincipalIdealRing.principal (zd huni)).principal
  replace hz : zd huni = Ideal.span {z} := hz
  have hzZ : z ∈ zd huni := by rw [hz]; exact mem_span_singleton_self z
  obtain ⟨b, hb, hzb⟩ := (mem_zd huni).mp hzZ
  have hcomm : ∀ r, ∃ s, z * r = s * z := fun r => by
    have : z * r ∈ zd huni := h2.mul_mem_of_left r hzZ
    rw [hz] at this
    obtain ⟨s, hs⟩ := mem_span_singleton'.mp this
    exact ⟨s, hs.symm⟩
  have hcommk : ∀ k r, ∃ s, z ^ k * r = s * z ^ k := by
    intro k
    induction k with
    | zero => intro r; exact ⟨r, by simp⟩
    | succ k ih =>
      intro r
      obtain ⟨s, hs⟩ := hcomm r
      obtain ⟨s', hs'⟩ := ih s
      exact ⟨s', by rw [pow_succ, mul_assoc, hs, ← mul_assoc, hs', mul_assoc]⟩
  let A : ℕ →o Ideal R :=
    ⟨fun k =>
      { carrier := {y | z ^ k * y = 0}
        zero_mem' := mul_zero _
        add_mem' := fun {x y} hx hy => by
          change z ^ k * (x + y) = 0
          change z ^ k * x = 0 at hx
          change z ^ k * y = 0 at hy
          rw [mul_add, hx, hy, add_zero]
        smul_mem' := fun r y hy => by
          change z ^ k * y = 0 at hy
          change z ^ k * (r * y) = 0
          obtain ⟨s, hs⟩ := hcommk k r
          rw [← mul_assoc, hs, mul_assoc, hy, mul_zero] },
     fun k l hkl y hy => by
      change z ^ k * y = 0 at hy
      change z ^ l * y = 0
      rw [← pow_sub_mul_pow z hkl, mul_assoc, hy, mul_zero]⟩
  have hmem : ∀ k y, y ∈ A k ↔ z ^ k * y = 0 := fun _ _ => Iff.rfl
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) A
  have hk : A (n + 1) = A (2 * (n + 1)) := (hn (n + 1) (by omega)).symm.trans (hn _ (by omega))
  have hzk : z ^ (n + 1) = 0 := by
    by_contra hne
    obtain ⟨s, t, hst, hs0⟩ := huni (z ^ (n + 1)) b hne hb
    have hzb' : z ^ (n + 1) * b = 0 := by rw [pow_succ, mul_assoc, hzb, mul_zero]
    have : s ∈ A (2 * (n + 1)) := by
      rw [hmem, two_mul, pow_add, mul_assoc, hst, ← mul_assoc, hzb', zero_mul]
    rw [← hk, hmem] at this
    exact hs0 this
  have : (Ideal.span {z}).IsTwoSided := hz ▸ h2
  refine ⟨n + 1, ?_⟩
  rw [hz, span_singleton_pow, hzk, span_singleton_eq_bot.mpr rfl]

end ZeroDivisors

/-- **T_100936, engine.**  A right uniform left principal ideal ring is symmetric and left uniform. -/
theorem P_36_and_P_105_left [IsPrincipalIdealRing R] [Nontrivial R] (huni : RightUniform R) :
    P_36 R ∧ P_105.left R := by
  have hN2 := zd_isTwoSided huni
  obtain ⟨t, ht⟩ := zd_nilpotent huni
  set N := zd huni with hNdef
  have hdom : ∀ a b : R, a * b ∈ N → a ∈ N ∨ b ∈ N := zd_prime huni
  obtain ⟨m, htop, hne⟩ := PIRNIDecomposition.exists_top_pow ht
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- `N = 0`: a left Noetherian domain.
    rw [zero_add, Submodule.pow_one] at htop
    have hnzd : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0 := by
      intro a b hab
      by_cases hb : b = 0
      · exact Or.inr hb
      left
      have : a ∈ N := ⟨b, hb, hab⟩
      rw [htop] at this
      exact this
    have : NoZeroDivisors R := ⟨fun h => hnzd _ _ h⟩
    refine ⟨fun a b c h => ?_, inferInstance, fun I J hI hJ => ?_⟩
    · rcases hnzd _ _ h with h | h
      · rcases hnzd _ _ h with h | h <;> simp [h]
      · simp [h]
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
      have hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := fun a ha => by
        simpa using ha 1
      obtain ⟨u, v, huv⟩ := GoldieQuotient.exists_ore_of_isNoetherianRing hsemi x
        ⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩
      intro hbot
      have hmem : (u : R) * x ∈ I ⊓ J :=
        Submodule.mem_inf.mpr ⟨I.mul_mem_left _ hx, huv ▸ J.mul_mem_left _ hc⟩
      rw [hbot, Submodule.mem_bot] at hmem
      rcases hnzd _ _ hmem with h | h
      · exact nonZeroDivisors.coe_ne_zero u h
      · exact hx0 h
  · -- `N ≠ 0`: local, every element is a unit times a power of `a₀`.
    have hunit : ∀ {a : R}, a ∉ N → IsUnit a := fun ha =>
      isUnit_of_notMem N hdom hm htop hne huni ha
    have hnot : ∀ a b : R, a ∉ N → b ∉ N → a * b ∉ N := fun a b ha hb h =>
      (hdom _ _ h).elim ha hb
    have h1N : (1 : R) ∉ N := fun h => by
      obtain ⟨b, hb, h1b⟩ := (mem_zd huni).mp h
      exact hb (by simpa using h1b)
    obtain ⟨a₀, ha₀⟩ := (IsPrincipalIdealRing.principal N).principal
    replace ha₀ : N = Ideal.span {a₀} := ha₀
    have hN1 : N ^ 1 = Ideal.span {a₀} := by rw [Submodule.pow_one]; exact ha₀
    have hspan : ∀ k : ℕ, N ^ k = Ideal.span {a₀ ^ k} := by
      intro k
      induction k with
      | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, pow_zero, Ideal.span_singleton_one]
      | succ k ih => rw [PIRNilDomain.pow_add_eq_span N ih hN1, pow_succ]
    have ha₀N : a₀ ∈ N := by rw [ha₀]; exact mem_span_singleton_self a₀
    have ha₀0 : a₀ ≠ 0 := by
      rintro rfl
      apply hne
      rw [eq_bot_iff]
      refine (Ideal.pow_le_self (by omega)).trans ?_
      rw [ha₀, span_singleton_eq_bot.mpr rfl]
    -- `a₀ v = v' a₀` with `v' ∉ N`
    have hcomm : ∀ v : R, v ∉ N → ∃ v', v' ∉ N ∧ a₀ * v = v' * a₀ := by
      intro v hv
      have : a₀ * v ∈ N := hN2.mul_mem_of_left v ha₀N
      rw [ha₀] at this
      obtain ⟨v', hv'⟩ := mem_span_singleton'.mp this
      refine ⟨v', fun hv'N => ?_, hv'.symm⟩
      obtain ⟨V, rfl⟩ := hunit hv
      have hsq : a₀ ∈ N ^ 2 := by
        have h2 : a₀ * V * ↑V⁻¹ ∈ N ^ (1 + 1) := by
          rw [← hv']
          exact (N ^ (1 + 1)).mul_mem_right _
            (PIRNilDomain.mul_mem_pow N (i := 1) (j := 1) (by rwa [Submodule.pow_one])
              (by rwa [Submodule.pow_one]))
        rwa [mul_assoc, Units.mul_inv, mul_one] at h2
      rw [hspan 2] at hsq
      obtain ⟨r, hr⟩ := mem_span_singleton'.mp hsq
      have h0 : (1 - r * a₀) * a₀ = 0 := by
        rw [sub_mul, one_mul, mul_assoc, ← pow_two, hr, sub_self]
      have hmem : 1 - r * a₀ ∉ N := fun h =>
        h1N (by simpa using N.add_mem h (N.mul_mem_left r ha₀N))
      obtain ⟨W, hW⟩ := hunit hmem
      apply ha₀0
      rw [← hW] at h0
      exact (Units.isUnit W).mul_right_eq_zero.mp h0
    have hcommk : ∀ n : ℕ, ∀ v : R, v ∉ N → ∃ v', v' ∉ N ∧ a₀ ^ n * v = v' * a₀ ^ n := by
      intro n
      induction n with
      | zero => intro v hv; exact ⟨v, hv, by simp⟩
      | succ n ih =>
        intro v hv
        obtain ⟨v₁, hv₁, h₁⟩ := hcomm v hv
        obtain ⟨v₂, hv₂, h₂⟩ := ih v₁ hv₁
        exact ⟨v₂, hv₂, by rw [pow_succ, mul_assoc, h₁, ← mul_assoc, h₂, mul_assoc]⟩
    have hform : ∀ x : R, x ≠ 0 → ∃ u, u ∉ N ∧ ∃ i, x = u * a₀ ^ i := by
      intro x hx
      obtain ⟨k, hk, hk'⟩ := PIRNilDomain.exists_level N htop hx
      rw [hspan k] at hk
      obtain ⟨u, rfl⟩ := mem_span_singleton'.mp hk
      refine ⟨u, fun huN => hk' ?_, k, rfl⟩
      rw [add_comm]
      exact PIRNilDomain.mul_mem_pow N (i := 1) (by rwa [Submodule.pow_one])
        (by rw [hspan k]; exact mem_span_singleton_self _)
    have hprod : ∀ u : R, u ∉ N → ∀ i, ∀ v : R, v ∉ N → ∀ j,
        ∃ w, w ∉ N ∧ u * a₀ ^ i * (v * a₀ ^ j) = w * a₀ ^ (i + j) := by
      intro u hu i v hv j
      obtain ⟨v', hv', h⟩ := hcommk i v hv
      refine ⟨u * v', hnot _ _ hu hv', ?_⟩
      rw [pow_add]
      calc u * a₀ ^ i * (v * a₀ ^ j) = u * (a₀ ^ i * v) * a₀ ^ j := by simp only [mul_assoc]
        _ = u * v' * (a₀ ^ i * a₀ ^ j) := by rw [h]; simp only [mul_assoc]
    have hm0 : a₀ ^ m ≠ 0 := fun h => hne (by rw [hspan m, h, span_singleton_eq_bot.mpr rfl])
    have hm1 : a₀ ^ (m + 1) = 0 := by
      have : a₀ ^ (m + 1) ∈ N ^ (m + 1) := by rw [hspan]; exact mem_span_singleton_self _
      rwa [htop, Submodule.mem_bot] at this
    refine ⟨fun a b c h => ?_, inferInstance, fun I J hI hJ => ?_⟩
    · by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [hb]
      by_cases hc : c = 0
      · simp [hc]
      obtain ⟨u, hu, i, rfl⟩ := hform a ha
      obtain ⟨v, hv, j, rfl⟩ := hform b hb
      obtain ⟨w, hw, l, rfl⟩ := hform c hc
      obtain ⟨w₁, hw₁, e₁⟩ := hprod u hu i v hv j
      obtain ⟨w₂, hw₂, e₂⟩ := hprod w₁ hw₁ (i + j) w hw l
      obtain ⟨w₃, hw₃, e₃⟩ := hprod u hu i w hw l
      obtain ⟨w₄, hw₄, e₄⟩ := hprod w₃ hw₃ (i + l) v hv j
      rw [e₁, e₂] at h
      have hz : a₀ ^ (i + j + l) = 0 := (hunit hw₂).mul_right_eq_zero.mp h
      rw [e₃, e₄, show i + l + j = i + j + l by omega, hz, mul_zero]
    · have hgen : ∀ K : Ideal R, K ≠ ⊥ → a₀ ^ m ∈ K := by
        intro K hK
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
        obtain ⟨u, hu, i, rfl⟩ := hform x hx0
        obtain ⟨U, rfl⟩ := hunit hu
        have hi : a₀ ^ i ∈ K := by
          have := K.mul_mem_left (↑U⁻¹ : R) hx
          rwa [← mul_assoc, Units.inv_mul, one_mul] at this
        have him : i ≤ m := by
          by_contra hlt
          apply hx0
          rw [← pow_sub_mul_pow a₀ (show m + 1 ≤ i by omega), hm1, mul_zero, mul_zero]
        rw [← pow_sub_mul_pow a₀ him]
        exact K.mul_mem_left _ hi
      intro hbot
      have := Submodule.mem_inf.mpr ⟨hgen I hI, hgen J hJ⟩
      rw [hbot, Submodule.mem_bot] at this
      exact hm0 this

end DartLean.PIRUniformSymmetric
