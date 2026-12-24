module

public import DartLean.Slop.Divisibility.BezoutAnnihilatorSeparation
public import DartLean.Slop.Regular.StablyFiniteSingular
public import DartLean.Slop.RingTheorems.T_101112.BezoutNIStablyFinite
public import DartLean.Slop.RingTheorems.T_570

@[expose] public section

/-! # Left Bézout and left McCoy imply stable finiteness

No published source for this rule is known; the proof is this project's own. McCoy is used only
for products of two linear polynomials (`BezoutLeftMcCoy.exists_ann`).

Let `S` be the set of elements with zero left annihilator.

1. `S` is a left Ore set (`nonempty_oreSet`). The general Bézout argument reduces this to an
   essential `Rc` with `ℓ(c) = Re`, `e² = e`. If `e ≠ 0`, take `0 ≠ se = tc` in `Re ∩ Rc`; then
   `(-tc + t(1 - e)X)(c + eX) = 0`, while `c` and `e` have no common left annihilator.
2. Clearing (`exists_clear`): if `x ≠ 0` kills `g₀, g₁` on the left and `h ∈ g₀Q + g₁Q` in the
   fraction ring `Q = S⁻¹R`, then some nonzero multiple `rx` kills `h` in `R` itself, even when
   `x` lies in the kernel of `R → Q`.
3. `Q / J(Q)` is reduced (`mem_jacobson_of_sq_mem`). Let `p² ∈ J(Q)` and `d = 1 + pc`. Then
   `d - pdc` is a unit, so `p²d = ds₀ + pdt₀`. Clear denominators in `(1 - pX)(d + (pd - dt₀)X)`,
   whose coefficients lie in `dQ`. If `d` is not a unit, step 2 multiplies the first factor to
   make the product vanish in `R[X]`, and McCoy contradicts `dQ + (pd - dt₀)Q = Q`.
4. A reduced left Bézout ring is stably finite, and this lifts modulo `J(Q)`. The kernel of
   `R → Q` lies in the left singular ideal, whose matrices contain no nonzero idempotent, so
   stable finiteness descends to `R`.
-/

universe u

namespace DartLean

open OreLocalization BezoutAnnihilatorLocalization

namespace BezoutLeftMcCoy

variable {R : Type u} [Ring R]

open Polynomial in
/-- The left McCoy condition for the linear polynomials `f₀ + f₁X` and `g₀ + g₁X`. -/
theorem exists_ann (h : P_156.left R) {f₀ f₁ g₀ g₁ : R} (hf : f₀ ≠ 0) (h₀ : f₀ * g₀ = 0)
    (h₁ : f₀ * g₁ + f₁ * g₀ = 0) (h₂ : f₁ * g₁ = 0) :
    ∃ k : R, k ≠ 0 ∧ k * g₀ = 0 ∧ k * g₁ = 0 := by
  by_cases hg : (C g₀ + C g₁ * X : R[X]) = 0
  · have hg₀ : g₀ = 0 := by simpa using congrArg (fun q : R[X] => q.coeff 0) hg
    have hg₁ : g₁ = 0 := by simpa using congrArg (fun q : R[X] => q.coeff 1) hg
    exact ⟨f₀, hf, by rw [hg₀, mul_zero], by rw [hg₁, mul_zero]⟩
  have hF : (C f₀ + C f₁ * X : R[X]) ≠ 0 := fun h0 =>
    hf (by simpa using congrArg (fun q : R[X] => q.coeff 0) h0)
  have hmul : (C f₀ + C f₁ * X : R[X]) * (C g₀ + C g₁ * X) = 0 := by
    calc (C f₀ + C f₁ * X : R[X]) * (C g₀ + C g₁ * X)
        = C (f₀ * g₀) + C (f₀ * g₁ + f₁ * g₀) * X + C (f₁ * g₁) * X * X := by
          simp only [mul_add, add_mul, C_add, C_mul, mul_assoc, X_mul_C, add_assoc]
          simp only [← mul_assoc, X_mul_C]
          abel
      _ = 0 := by simp [h₀, h₁, h₂]
  obtain ⟨k, hk, hkg⟩ := h _ _ hF hg hmul
  refine ⟨k, hk, ?_, ?_⟩
  · simpa using congrArg (fun q : R[X] => q.coeff 0) hkg
  · simpa using congrArg (fun q : R[X] => q.coeff 1) hkg

/-- The elements with zero left annihilator form a left Ore set. -/
theorem nonempty_oreSet [IsBezout R] (h : P_156.left R) :
    Nonempty (OreSet (nonZeroDivisorsRight R)) := by
  let : IsDedekindFiniteMonoid R := T_570 h
  refine nonempty_oreSet_of_split fun c g hess hgc hker z hz => ?_
  by_contra hz0
  have hec : (1 - g) * c = 0 := by rw [sub_mul, one_mul, hgc, sub_self]
  have hge : g * (1 - g) = 0 := by
    have := hker _ hec
    rwa [sub_mul, one_mul, ← mul_one_sub] at this
  have he0 : 1 - g ≠ 0 := fun h0 => hz0 (by
    rw [← mul_one z, sub_eq_zero.mp h0, hker z hz])
  obtain ⟨y, ⟨hyc, hye⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp
    (hess (Ideal.span {1 - g}) (by simpa [Submodule.span_singleton_eq_bot] using he0))
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hyc
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hye
  have hee : (1 - g) * (1 - g) = 1 - g := by rw [sub_mul, hge, one_mul, sub_zero]
  obtain ⟨k, hk0, hkc, hke⟩ := exists_ann h (f₀ := -(t * c)) (f₁ := t * g) (g₀ := c)
    (g₁ := 1 - g) (neg_ne_zero.mpr hy0)
    (by rw [← hs, neg_mul, mul_assoc, hec, mul_zero, neg_zero])
    (by rw [mul_assoc t g c, hgc, ← hs, neg_mul, mul_assoc, hee, neg_add_cancel])
    (by rw [mul_assoc, hge, mul_zero])
  exact hk0 (by rwa [mul_sub, mul_one, hker k hkc, sub_zero] at hke)

section Fractions

variable [OreSet (nonZeroDivisorsRight R)]

/-- Two fractions have a common left denominator. -/
theorem exists_common_num (x y : Q R) : ∃ s ∈ nonZeroDivisorsRight R, ∃ a b : R,
    ι R s * x = ι R a ∧ ι R s * y = ι R b := by
  obtain ⟨s, a, ha⟩ := exists_mul_ι_eq x
  obtain ⟨t, b, hb⟩ := exists_mul_ι_eq y
  have hore := ore_eq (t : R) s
  refine ⟨oreDenom (t : R) s * t, mul_mem (oreDenom (t : R) s).property t.property,
    oreNum (t : R) s * a, oreDenom (t : R) s * b, ?_, ?_⟩
  · rw [hore, map_mul, mul_assoc, ha, map_mul]
  · rw [map_mul, mul_assoc, hb, map_mul]

variable [IsBezout R] [IsDedekindFiniteMonoid R]

omit [OreSet (nonZeroDivisorsRight R)] in
/-- A nonzero element has a nonzero left multiple in `Rs` when `s` has zero left annihilator. -/
theorem exists_mul_eq_mul {s x : R} (hs : s ∈ nonZeroDivisorsRight R) (hx : x ≠ 0) :
    ∃ r z : R, r * x = z * s ∧ r * x ≠ 0 := by
  obtain ⟨y, ⟨hys, hyx⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp
    (BezoutMcCoyCorners.isEssential_span_of_left_regular hs (Ideal.span {x})
      (by simpa [Submodule.span_singleton_eq_bot] using hx))
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hys
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hyx
  exact ⟨r, z, hz.symm, hy0⟩

/-- Clearing: a nonzero left annihilator of `g₀` and `g₁` has a nonzero multiple killing any
`h` whose image lies in `g₀Q + g₁Q`. -/
theorem exists_clear {x g₀ g₁ h : R} {α β : Q R} (hx : x ≠ 0) (h₀ : x * g₀ = 0)
    (h₁ : x * g₁ = 0) (hh : ι R h = ι R g₀ * α + ι R g₁ * β) :
    ∃ r : R, r * x ≠ 0 ∧ r * x * h = 0 := by
  obtain ⟨ρ, hρ, a, b, ha, hb⟩ := exists_common_num α β
  let ρ' : nonZeroDivisorsRight R := ⟨ρ, hρ⟩
  -- `c₁ c₀ gᵢ = mᵢ ρ`
  let c₀ := oreDenom g₀ ρ'
  let c₁ := oreDenom (c₀ * g₁) ρ'
  let m₀ := c₁ * oreNum g₀ ρ'
  let m₁ := oreNum (c₀ * g₁) ρ'
  have e₀ : (c₁ : R) * c₀ * g₀ = m₀ * ρ := by
    rw [mul_assoc, show (c₀ : R) * g₀ = oreNum g₀ ρ' * ρ from ore_eq g₀ ρ', ← mul_assoc]
  have e₁ : (c₁ : R) * c₀ * g₁ = m₁ * ρ := by
    rw [mul_assoc]; exact ore_eq (c₀ * g₁) ρ'
  have hker : (c₁ : R) * c₀ * h - (m₀ * a + m₁ * b) ∈ kernel R := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    calc ι R (c₁ * c₀ * h) = ι R (c₁ * c₀ * g₀) * α + ι R (c₁ * c₀ * g₁) * β := by
          rw [map_mul _ _ h, hh, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      _ = ι R (m₀ * a + m₁ * b) := by
          rw [e₀, e₁, map_mul _ m₀, map_mul _ m₁, mul_assoc, mul_assoc, ha, hb, map_add,
            map_mul _ m₀, map_mul _ m₁]
  obtain ⟨κ, hκ⟩ := mem_kernel_iff.mp hker
  obtain ⟨r, z, hrz, hr0⟩ := exists_mul_eq_mul (mul_mem κ.property (mul_mem c₁.property c₀.property)) hx
  have hm {g m : R} (hxg : x * g = 0) (e : (c₁ : R) * c₀ * g = m * ρ) : z * κ * m = 0 := by
    refine hρ _ ?_
    calc z * κ * m * ρ = z * (κ * (c₁ * c₀)) * g := by simp only [mul_assoc, ← e]
      _ = 0 := by rw [← hrz, mul_assoc, hxg, mul_zero]
  refine ⟨r, hr0, ?_⟩
  rw [mul_sub, sub_eq_zero] at hκ
  calc r * x * h = z * (κ * (c₁ * c₀ * h)) := by rw [hrz]; simp only [mul_assoc]
    _ = z * κ * m₀ * a + z * κ * m₁ * b := by rw [hκ]; simp only [mul_add, mul_assoc]
    _ = 0 := by rw [hm h₀ e₀, hm h₁ e₁, zero_mul, zero_mul, add_zero]

/-- If `g₀Q + g₁Q = Q` and the coefficients of `(1 - PX)(g₀ + g₁X)` lie in `g₀Q`, then `g₀` has
zero left annihilator. -/
theorem mem_denominators_of_relation (h : P_156.left R) {g₀ g₁ : R} {P s₀ t₀ α β : Q R}
    (h₁ : P * ι R g₀ = ι R g₁ + ι R g₀ * t₀) (h₂ : P * ι R g₁ = ι R g₀ * s₀)
    (hu : ι R g₀ * α + ι R g₁ * β = 1) : g₀ ∈ nonZeroDivisorsRight R := by
  intro z hz
  by_contra hz0
  obtain ⟨s, r, hr⟩ := exists_mul_ι_eq P
  obtain ⟨q, y, hqy, hq0⟩ := exists_mul_eq_mul s.property hz0
  have hy0 : y ≠ 0 := fun h0 => hq0 (by rw [hqy, h0, zero_mul])
  have hye : y * (s * g₀) = 0 := by rw [← mul_assoc, ← hqy, mul_assoc, hz, mul_zero]
  obtain ⟨a, ha0, ha⟩ := exists_clear (g₁ := 0) (h := s * g₁ - r * g₀) (α := -t₀) (β := 0)
    hy0 hye (mul_zero _) (by
      rw [map_sub, map_mul, map_mul, map_mul, ← hr, mul_assoc, h₁]
      noncomm_ring)
  obtain ⟨b, hb0, hb⟩ := exists_clear (g₁ := 0) (h := r * g₁) (α := s₀) (β := 0)
    ha0 (by rw [mul_assoc, hye, mul_zero]) (mul_zero _) (by
      rw [map_mul, map_mul, ← hr, mul_assoc, h₂, map_zero, zero_mul, add_zero, mul_assoc])
  obtain ⟨k, hk0, hk₀, hk₁⟩ := exists_ann h (f₀ := b * (a * y) * s) (f₁ := -(b * (a * y) * r))
    (g₀ := g₀) (g₁ := g₁) (fun h0 => hb0 (s.property _ h0))
    (by simp only [mul_assoc, hye, mul_zero])
    (by
      calc _ = b * (a * y * (s * g₁ - r * g₀)) := by noncomm_ring
        _ = 0 := by rw [ha, mul_zero])
    (by rw [neg_mul, mul_assoc, hb, neg_zero])
  obtain ⟨c, hc0, hc⟩ := exists_clear (h := 1) hk0 hk₀ hk₁ (by rw [map_one, hu])
  exact hc0 (by rwa [mul_one] at hc)

/-- The fraction ring is reduced modulo its Jacobson radical. -/
theorem mem_jacobson_of_sq_mem (h : P_156.left R) {p : Q R}
    (hp : p * p ∈ Ring.jacobson (Q R)) : p ∈ Ring.jacobson (Q R) := by
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun c => ?_
  rw [TauCeti.isUnit_one_add_mul_comm]
  set d := 1 + p * c with hd
  have hdu : IsUnit (d - p * d * c) := by
    have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
      (Ideal.mul_mem_right (-(c * c)) _ hp) 1
    convert this using 1
    rw [hd]; noncomm_ring
  obtain ⟨w, hw⟩ := hdu.exists_right_inv
  set t₀ := -(c * w * (p * p * d)) with ht
  have hs : d * (w * (p * p * d)) + p * d * t₀ = p * p * d := by
    calc _ = (d - p * d * c) * w * (p * p * d) := by rw [ht]; noncomm_ring
      _ = _ := by rw [hw, one_mul]
  obtain ⟨s, hsS, g₀, g₁, h₀, h₁⟩ := exists_common_num d (p * d - d * t₀)
  obtain ⟨v, hv⟩ := isUnit_ι hsS
  rw [← hv] at h₀ h₁
  have hvv (y : Q R) : (↑v⁻¹ : Q R) * (v * y) = y := by rw [← mul_assoc, v.inv_mul, one_mul]
  have hg : g₀ ∈ nonZeroDivisorsRight R := by
    refine mem_denominators_of_relation h (g₁ := g₁) (P := v * p * ↑v⁻¹) (s₀ := w * (p * p * d)) (t₀ := t₀)
      (α := w * ↑v⁻¹ - t₀ * (c * w * ↑v⁻¹)) (β := -(c * w * ↑v⁻¹)) ?_ ?_ ?_
    · rw [← h₀, ← h₁, mul_assoc, hvv]; noncomm_ring
    · rw [← h₀, ← h₁, mul_assoc, hvv]
      calc (v : Q R) * p * (p * d - d * t₀) = v * (p * p * d - p * d * t₀) := by noncomm_ring
        _ = v * (d * (w * (p * p * d))) := by rw [← eq_sub_of_add_eq hs]
        _ = _ := (mul_assoc _ _ _).symm
    · rw [← h₀, ← h₁]
      calc _ = v * ((d - p * d * c) * w) * ↑v⁻¹ := by noncomm_ring
        _ = 1 := by rw [hw, mul_one, v.mul_inv]
  have : d = ↑v⁻¹ * ι R g₀ := by rw [← h₀, hvv]
  rw [this]
  exact v⁻¹.isUnit.mul (isUnit_ι hg)

/-- The fraction ring is stably finite. -/
theorem isStablyFiniteRing_Q (h : P_156.left R) : IsStablyFiniteRing (Q R) := by
  refine isStablyFiniteRing_of_forall_isMaximal fun M hM =>
    ⟨Ring.jacobson (Q R), inferInstance, have := hM; Ring.jacobson_le_of_isMaximal M, ?_⟩
  have : IsReduced (Q R ⧸ Ring.jacobson (Q R)) := by
    rw [isReduced_iff_pow_one_lt 2 one_lt_two]
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_two] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_jacobson_of_sq_mem h hz)
  have : IsBezout (Q R) := isBezout_oreLocalization
  exact BezoutNI.isStablyFiniteRing_of_isReduced
    ((BezoutNI.pairCond_of_isBezout (Q R)).of_surjective _ Ideal.Quotient.mk_surjective)

/-- The localization kernel consists of left singular elements. -/
theorem mem_singularIdeal_of_mem_kernel {x : R} (hx : x ∈ kernel R) : x ∈ singularIdeal R := by
  obtain ⟨s, hs⟩ := mem_kernel_iff.mp hx
  exact mem_singularIdeal.mpr
    ((BezoutMcCoyCorners.isEssential_span_of_left_regular s.property).mono (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (mem_leftAnnihilator_singleton.mpr hs))))

end Fractions

end BezoutLeftMcCoy

open BezoutLeftMcCoy

variable {R : Type u} [Ring R]

/-- Every left Bézout, left McCoy ring is stably finite. -/
@[dart_ring_theorem]
theorem T_102703 : P_67.left R ∧ P_156.left R → P_42 R := by
  rintro ⟨hb, h⟩
  let : IsBezout R := hb
  let : IsDedekindFiniteMonoid R := T_570 h
  obtain ⟨ore⟩ := BezoutLeftMcCoy.nonempty_oreSet h
  let : OreSet (nonZeroDivisorsRight R) := ore
  have := isStablyFiniteRing_Q h
  exact isStablyFiniteRing_of_ker_le_singularIdeal (ι R) fun _ => mem_singularIdeal_of_mem_kernel

/-- The opposite-ring version of `T_102703`. -/
theorem T_102703_mirror : P_67.right R ∧ P_156.right R → P_42 R :=
  fun h => (P_42.symmetric_iff R).mpr (T_102703 (R := Rᵐᵒᵖ) h)

end DartLean
