module

public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingTheorems.T_224
public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Radicals.NITwoPrimal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100982` — distributive (R) ∧ ACC annihilator (R) ⟹ 2-primal

**Citation.**  A. A. Tuganbaev, *Semidistributive Modules and Rings*, Mathematics and Its
Applications 449, Kluwer 1998, Proposition 9.2(1): in a right distributive ring with ACC on right
annihilators the prime radical `N` is nilpotent, `N = Sing(A_A)`, and `N` is the set of nilpotent
elements.

**Proof** (left-handed, as formalized; the right-handed rule is the mirror via `Rᵐᵒᵖ`).
Let `R` be left distributive with ACC on left annihilators; `l(·)` is the left annihilator.
1. *Stephenson's criterion* (`T_224.stephenson`): for `x, y` there is `s` with `s x ∈ R y`,
   `(1 - s) y ∈ R x`.
2. *`l(aᵏ)` is essential in `l(aᵏ⁺¹)` for `k ≥ 1`* (`exists_mul_ne_zero_mul_pow_eq_zero`):
   let `x a^(k+1) = 0`, `x aᵏ ≠ 0`, and apply 1 to `x, x a`.  If `s x ≠ 0`, then
   `s x aᵏ ∈ R x a^(k+1) = 0`.  If `s x = 0`, then `x a = (1 - s) x a = d x ≠ 0` and
   `d x aᵏ = x a^(k+1) = 0`.
3. *Nilpotents are left singular*: chaining 2, every nonzero `x` (with `x aⁿ = 0`) has a left
   multiple `t x ≠ 0` with `t x a = 0`, so `l(a)` is essential (`isEssential_leftAnnihilator`).
4. *Mewborn–Winton* (Lam, *Lectures on Modules and Rings*, Prop. 7.15;
   `isNilpotent_of_wellFoundedGT_leftAnnihilator`): ACC on left annihilators makes the left
   singular ideal `Z` nilpotent.
5. So the nilpotent elements are exactly `Z`, a nilpotent two-sided ideal: `R` is NI, and the
   nilpotents lie in every prime, so `R` is 2-primal (`NITwoPrimal.P_34_of_isNilpotent_nilIdeal`).

The sides match Tuganbaev's (distributive and ACC on the same side).  The proof does not give the
mixed-side versions.
-/

namespace T_100982

variable {R : Type u} [Ring R]

/-- Step 2: in a left distributive ring, if `x a^(k+1) = 0 ≠ x aᵏ` (`k ≥ 1`) then some left
multiple `s x` is nonzero with `s x aᵏ = 0`. -/
theorem exists_mul_ne_zero_mul_pow_eq_zero (hd : P_104.left R) {a x : R} {k : ℕ}
    (hk : 1 ≤ k) (hx : x * a ^ (k + 1) = 0) (hxk : x * a ^ k ≠ 0) :
    ∃ s : R, s * x ≠ 0 ∧ s * x * a ^ k = 0 := by
  obtain ⟨s, h1, h2⟩ := T_224.stephenson hd x (x * a)
  obtain ⟨d, hd'⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h2
  by_cases hsx : s * x = 0
  · refine ⟨d, ?_, ?_⟩
    · have hxa : x * a = d * x := by
        rw [hd', sub_mul, one_mul, ← mul_assoc, hsx, zero_mul, sub_zero]
      rw [← hxa]
      intro h0
      apply hxk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add, pow_one, ← mul_assoc, h0, zero_mul]
    · have hxa : x * a = d * x := by
        rw [hd', sub_mul, one_mul, ← mul_assoc, hsx, zero_mul, sub_zero]
      rw [← hxa, mul_assoc, ← pow_succ', hx]
  · refine ⟨s, hsx, ?_⟩
    rw [← hc, mul_assoc, mul_assoc, ← pow_succ', hx, mul_zero]

/-- Step 3, chained: if `x ≠ 0` and `x aᵐ = 0`, some left multiple `t x` is nonzero with
`t x a = 0`. -/
theorem exists_mul_ne_zero_mul_eq_zero (hd : P_104.left R) (a : R) :
    ∀ m : ℕ, ∀ x : R, x ≠ 0 → x * a ^ m = 0 → ∃ t : R, t * x ≠ 0 ∧ t * x * a = 0 := by
  intro m
  induction m with
  | zero => intro x hx h; exact absurd (by simpa using h) hx
  | succ m ih =>
    intro x hx hxm
    by_cases hxm' : x * a ^ m = 0
    · exact ih x hx hxm'
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, by simpa using hx, by simpa using hxm⟩
    obtain ⟨s, hs0, hs⟩ := exists_mul_ne_zero_mul_pow_eq_zero hd hm hxm hxm'
    obtain ⟨t, ht0, ht⟩ := ih (s * x) hs0 hs
    exact ⟨t * s, by rwa [mul_assoc], by rwa [mul_assoc t s]⟩

/-- **In a left distributive ring every nilpotent element is left singular** (Tuganbaev 1998,
8.35(3),(4), mirrored): `l(a)` is an essential left ideal. -/
theorem isEssential_leftAnnihilator (hd : P_104.left R) {a : R} (ha : IsNilpotent a) :
    IsEssential (leftAnnihilator {a}) := by
  obtain ⟨n, hn⟩ := ha
  intro K hK
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK
  obtain ⟨t, ht0, ht⟩ := exists_mul_ne_zero_mul_eq_zero hd a n x hx0 (by rw [hn, mul_zero])
  exact (Submodule.ne_bot_iff _).mpr
    ⟨t * x, ⟨mem_leftAnnihilator_singleton.mpr ht, K.smul_mem t hxK⟩, ht0⟩

/-- **Tuganbaev 1998, Prop. 9.2(1)** (mirrored), core: in a left distributive ring with ACC on
left annihilators, the left singular ideal is nilpotent and consists exactly of the nilpotent
elements. -/
theorem isNilpotent_singular_and_mem_iff (hd : P_104.left R) (hacc : P_89.left R) :
    IsNilpotent (singularSubmodule R R) ∧
      ∀ x : R, x ∈ singularSubmodule R R ↔ IsNilpotent x := by
  have hnil : IsNilpotent (singularSubmodule R R) :=
    isNilpotent_of_wellFoundedGT_leftAnnihilator (wellFoundedGT_leftAnnihilatorPoset hacc)
      (fun z hz r => mem_singularSubmodule_self.mpr
        (isEssential_leftAnnihilator_mul_right (mem_singularSubmodule_self.mp hz) r))
      (fun z hz => mem_singularSubmodule_self.mp hz)
  refine ⟨hnil, fun x => ⟨fun hx => ?_, fun hx =>
    mem_singularSubmodule_self.mpr (isEssential_leftAnnihilator hd hx)⟩⟩
  obtain ⟨n, hn⟩ := hnil
  refine ⟨n, ?_⟩
  have := Ideal.pow_mem_pow hx n
  rw [hn] at this
  simpa using this

/-- Left distributive ∧ ACC on left annihilators ⟹ 2-primal. -/
theorem P_34_of_P_104_left_of_P_89_left (hd : P_104.left R) (hacc : P_89.left R) : P_34 R := by
  obtain ⟨hnil, hmem⟩ := isNilpotent_singular_and_mem_iff hd hacc
  have hNI : P_33 R := by
    refine ⟨fun a b ha hb => ?_, fun a r ha => ?_, fun a r ha => ?_⟩
    · exact (hmem _).mp (Submodule.add_mem _ ((hmem a).mpr ha) ((hmem b).mpr hb))
    · exact (hmem _).mp (Submodule.smul_mem _ r ((hmem a).mpr ha))
    · exact (hmem _).mp (mem_singularSubmodule_self.mpr
        (isEssential_leftAnnihilator_mul_right
          (mem_singularSubmodule_self.mp ((hmem a).mpr ha)) r))
  have heq : NITwoPrimal.nilIdeal hNI = singularSubmodule R R := by
    ext x; exact (hmem x).symm
  exact NITwoPrimal.P_34_of_isNilpotent_nilIdeal hNI (heq ▸ hnil)

end T_100982

variable {R : Type u} [Ring R]

/-- **T_100982, mirror** (side codes `2 ∧ 2 ⟹ 0`): *ACC on left annihilators ∧ left distributive ⟹
2-primal*. -/
theorem T_100982_left : P_89.left R ∧ P_104.left R → P_34 R :=
  fun ⟨h89, h104⟩ => T_100982.P_34_of_P_104_left_of_P_89_left h104 h89

/-- **T_100982** (matching `T_100982/LOG.yaml`, side codes `3 ∧ 3 ⟹ 0`). -/
@[dart_ring_theorem]
theorem T_100982 : P_89.right R ∧ P_104.right R → P_34 R :=
  fun ⟨h89, h104⟩ => (SymmetricRingProperty.symmetric_iff' R P_34).mpr
    (T_100982.P_34_of_P_104_left_of_P_89_left (R := Rᵐᵒᵖ) h104 h89)

end DartLean
