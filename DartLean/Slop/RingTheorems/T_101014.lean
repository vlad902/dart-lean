module

public import DartLean.Slop.QuasiFrobenius.ACCAnnKaschHelpers
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.CSContinuous.CSKaschSocle
public import DartLean.Slop.RingProperties.P_21.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101014` — semiperfect ∧ ACC on left annihilators ∧ right P-injective ∧ left CS ⟹ `J`
nilpotent

Stated exactly as the rule.  No published source is known; the proof combines standard results.
Write `l`, `r` for one-sided annihilators, `J = J(R)`, `Sl = soc(_R R)`, `Z = Z(_R R)`.

1. **`CSPInjNil.isNilpotent_of_mul_leftAnn`** (any ring): if `Iᴺ = 0` and `K · l(I) = 0`
   then `Kᴺ = 0` (induction: `Kᵐ Iᵖ = 0` for `m + p = N`).
2. `Z` is nilpotent (Mewborn–Winton, ACC on left annihilators).
3. Left Kasch (`ACCAnnKasch.P_81_left_of_P_25_of_P_95_right`), hence `Sl` essential in `_R R` (left
   CS ∧ left Kasch, Nicholson–Yousif Cor. 7.32, `CSKasch.p99_p101_left_of_cs_kasch`).
4. Write `1 = Σ eᵢ` with orthogonal local idempotents; each `R eᵢ` is uniform (left CS), and
   `Sl ∩ R eᵢ ∋ sᵢ ≠ 0` (step 3).  Uniformity gives `a eᵢ ∈ R sᵢ` for every `a ∈ Sl`, so every `y`
   with `sᵢ y = 0 ∀ i` kills `Sl` on the left, i.e. `l(y) ⊇ Sl` is essential and `y ∈ Z`.
5. If `x Z = 0` then `x eᵢ ∈ l r(sᵢ) = R sᵢ` (for `sᵢ t = 0`, `eᵢ t` is killed by every `sₖ`;
   then right P-injectivity), so `J x = Σ J x eᵢ ⊆ Σ J R sᵢ = 0`.  Thus `J · l(Z) = 0`, and
   `isNilpotent_of_mul_leftAnn` with `I = Z`, `K = J` gives `J` nilpotent.

(`Sl` itself need not be cyclic — `Sl = R s` fails for QF rings that are not Frobenius; step 5
only uses that each `Sl ∩ R eᵢ` is cyclic.) -/

namespace CSPInjNil

variable {R : Type u} [Ring R]

/-- If `I` is nilpotent and `K` kills `l(I)` on the left, then `K` is nilpotent. -/
theorem isNilpotent_of_mul_leftAnn {I K : Ideal R} [K.IsTwoSided] (hI : IsNilpotent I)
    (hK : ∀ k ∈ K, ∀ x : R, (∀ z ∈ I, x * z = 0) → k * x = 0) : IsNilpotent K := by
  obtain ⟨N, hN⟩ := hI
  have key : ∀ m p : ℕ, m + p = N → ∀ x ∈ K ^ m, ∀ z ∈ I ^ p, x * z = 0 := by
    intro m
    induction m with
    | zero =>
      intro p hp x _ z hz
      rw [zero_add] at hp
      subst hp
      rw [hN, Submodule.zero_eq_bot, Submodule.mem_bot] at hz
      rw [hz, mul_zero]
    | succ m ih =>
      intro p hp x hx z hz
      rw [Ideal.IsTwoSided.pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro k hk y hy
        rw [mul_assoc]
        refine hK k hk _ fun w hw => ?_
        rw [mul_assoc]
        exact ih (p + 1) (by omega) y hy _ (by rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hz hw)
      · intro a b ha hb
        rw [add_mul, ha, hb, add_zero]
  refine ⟨N, ?_⟩
  rw [Submodule.zero_eq_bot, eq_bot_iff]
  intro x hx
  have := key N 0 (add_zero N) x hx 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial)
  rw [mul_one] at this
  rw [this]
  exact zero_mem _

/-- **`J · l(Z) = 0`** under semiperfect ∧ ACC on left annihilators ∧ right P-injective ∧ left
CS. -/
theorem jacobson_mul_eq_zero (h25 : P_25 R) (h89 : P_89.left R) (h95 : P_95.right R)
    (h110 : P_110.left R) {j : R} (hj : j ∈ Ring.jacobson R) {x : R}
    (hx : ∀ z ∈ singularSubmodule R R, x * z = 0) : j * x = 0 := by
  have hcs : IsCSRing R := isCSRing_of_P_110 h110
  have hK : P_81.left R := ACCAnnKasch.P_81_left_of_P_25_of_P_95_right h25 h89 h95
  have h101 : IsEssential (Ring.socle R) := (CSKasch.p99_p101_left_of_cs_kasch h110 hK).2
  obtain ⟨n, e, hc, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  have hdecomp : ∀ y : R, y = ∑ i, y * e i := fun y => by
    rw [← Finset.mul_sum, hc.complete, mul_one]
  -- a nonzero socle element `sᵢ` in each `R eᵢ`
  have hex : ∀ i, ∃ s : R, s ≠ 0 ∧ s * e i = s ∧ s ∈ Ring.socle R := by
    intro i
    have hne : Ideal.span {e i} ≠ ⊥ := fun h0 =>
      (hloc i).ne_zero (Ideal.span_singleton_eq_bot.mp h0)
    obtain ⟨w, ⟨hws, hwe⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h101 _ hne)
    exact ⟨w, hw0, (TauCeti.mem_span_singleton_iff_mul_eq_self (hloc i).isIdempotentElem).mp hwe,
      hws⟩
  choose s hs0 hse hssoc using hex
  -- elements killed on the left by every `sᵢ` are singular
  have hsing : ∀ y : R, (∀ i, s i * y = 0) → y ∈ singularSubmodule R R := by
    intro y hy
    refine mem_singularSubmodule_self.2 (IsEssential.mono (fun a ha => ?_) h101)
    refine mem_leftAnnihilator_singleton.mpr ?_
    rw [hdecomp a, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨q, hq⟩ := NY422.exists_mul_eq_of_mem_socle hcs (hloc i) (hs0 i) (hse i) ha
    rw [hq, mul_assoc, hy i, mul_zero]
  -- `x eᵢ ∈ R sᵢ`
  have hxe : ∀ i, ∃ c : R, x * e i = c * s i := by
    intro i
    refine exists_eq_mul_of_rightAnn_le h95 fun t ht => ?_
    have hy : e i * t ∈ singularSubmodule R R := by
      refine hsing _ fun k => ?_
      by_cases hki : k = i
      · subst hki
        rw [← mul_assoc, hse, ht]
      · rw [← mul_assoc, ← hse k, mul_assoc (s k), hc.ortho hki, mul_zero, zero_mul]
    rw [mul_assoc]
    exact hx _ hy
  choose c hc' using hxe
  rw [hdecomp x, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hc' i, ← mul_assoc]
  exact jacobson_mul_socle_eq_zero (Ideal.mul_mem_right _ _ hj) (hssoc i)

/-- **T_101014**: semiperfect ∧ ACC on left annihilators ∧ right P-injective ∧ left CS ⟹ nilpotent
Jacobson radical. -/
theorem isNilpotent_jacobson (h25 : P_25 R) (h89 : P_89.left R) (h95 : P_95.right R)
    (h110 : P_110.left R) : IsNilpotent (Ring.jacobson R) := by
  have hZ : IsNilpotent (singularSubmodule R R : Ideal R) :=
    isNilpotent_of_wellFoundedGT_leftAnnihilator (wellFoundedGT_leftAnnihilatorPoset h89)
      (fun a ha r => mem_singularSubmodule_self.2
        (isEssential_leftAnnihilator_mul_right (mem_singularSubmodule_self.1 ha) r))
      (fun a ha => mem_singularSubmodule_self.1 ha)
  exact isNilpotent_of_mul_leftAnn hZ fun j hj x hx => jacobson_mul_eq_zero h25 h89 h95 h110 hj hx

end CSPInjNil

variable {R : Type u} [Ring R]

/-- **T_101014**: ACC on left annihilators ∧ right P-injective ∧ left CS ∧ semiperfect ⟹ nilpotent
radical. -/
@[dart_ring_theorem]
theorem T_101014 : P_89.left R ∧ P_95.right R ∧ P_110.left R ∧ P_25 R → P_21 R :=
  fun ⟨h89, h95, h110, h25⟩ => CSPInjNil.isNilpotent_jacobson h25 h89 h95 h110

/-- Mirror of `T_101014`: ACC on right annihilators ∧ left P-injective ∧ right CS ∧ semiperfect ⟹
nilpotent radical. -/
theorem T_101014_right : P_89.right R ∧ P_95.left R ∧ P_110.right R ∧ P_25 R → P_21 R :=
  fun ⟨h89, h95, h110, h25⟩ => (SymmetricRingProperty.symmetric_iff' R P_21).mpr
    (T_101014 (R := Rᵐᵒᵖ) ⟨h89, (RingProperty.left_iff_right_op R).mp h95, h110,
      P_25.symmetric h25⟩)

end DartLean
