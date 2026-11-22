module

public import DartLean.Slop.Annihilators.SimpleMcCoyHelpers
public import DartLean.Slop.Localization.GoldieQuotient
public import DartLean.Slop.Annihilators.McCoyKaschQuasiDuo
public import DartLean.Slop.Annihilators.McCoyCornerTriangular
public import DartLean.Slop.RingTheorems.T_569
public import DartLean.Slop.Localization.OreOfRegularUnits


@[expose] public section

/-! # Simple McCoy rings with a classical quotient ring are domains (T_100966)

Notation: `l(x) = {s : s x = 0}`, `r(x) = {s : x s = 0}`, `Z_r = RZ = {x : l(x) ≠ 0}`,
`Z_ℓ = LZ = {x : r(x) ≠ 0}`.

* `SimpleMcCoy.mul_eq_one_comm` — a simple left McCoy ring is Dedekind finite (`T_569_core`: its
  idempotents are trivial).
* `SimpleMcCoy.LZ_subset_RZ`, `RZ_subset_LZ` — let `R` be simple, McCoy on both
  sides, with every regular element a unit.  For `0 ≠ x ∈ Z_ℓ`, no `x s` is a unit (Dedekind
  finiteness would give `r(x) = 0`), so every `x s` lies in `Z_ℓ ∪ Z_r`; both are additive groups
  (`add_mem_RZ`, `add_mem_LZ`), so `xR ⊆ Z_ℓ` or `xR ⊆ Z_r`. The first puts `1 ∈ RxR ⊆ Z_ℓ`; so `x ∈
  Z_r`.
* `SimpleMcCoy.isDomain_of_forall_isUnit` — such a ring is a domain (`Z := Z_ℓ = Z_r` is a proper
  two-sided ideal, so `0`).
* `SimpleMcCoy.exists_poly_denom`, `P_156_left_oreLocalization`, `P_156_right_oreLocalization`,
  `isSimpleRing_oreLocalization`, `isUnit_of_mem_nonZeroDivisors_oreLocalization` — for a left
  Ore set `A⁰` the classical left quotient ring `Q = (A⁰)⁻¹A` inherits simplicity and both McCoy
  sides (common left denominators of polynomials, as in Huh–Lee–Smoktunowicz 2002 Thm 12), and
  every regular element of `Q` is a unit.
* `SimpleMcCoy.isDomain_of_oreSet` — simple ∧ McCoy (both sides) ∧ left Ore ⟹ domain.
-/

universe u

namespace DartLean

namespace SimpleMcCoy

open Polynomial

section ZeroDivisorIdeals

variable {R : Type u} [Ring R]

/-- The left zero-divisors `Z_ℓ = {x : ∃ c ≠ 0, x c = 0}`. -/
def LZ (R : Type*) [Ring R] : Set R := {x | ∃ c : R, c ≠ 0 ∧ x * c = 0}

theorem mem_LZ_iff_op {x : R} : x ∈ LZ R ↔ MulOpposite.op x ∈ RZ Rᵐᵒᵖ := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨MulOpposite.op c, by simpa using hc, by rw [← MulOpposite.op_mul, h,
      MulOpposite.op_zero]⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c.unop, by simpa using hc, ?_⟩
    simpa using congrArg MulOpposite.unop h

theorem mem_RZ_iff_op {x : R} : x ∈ RZ R ↔ MulOpposite.op x ∈ LZ Rᵐᵒᵖ := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨MulOpposite.op c, by simpa using hc, by rw [← MulOpposite.op_mul, h,
      MulOpposite.op_zero]⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c.unop, by simpa using hc, ?_⟩
    simpa using congrArg MulOpposite.unop h

theorem one_notMem_LZ : (1 : R) ∉ LZ R := by
  rintro ⟨c, hc, h⟩
  exact hc (by simpa using h)

theorem neg_mem_LZ {x : R} (hx : x ∈ LZ R) : -x ∈ LZ R := by
  obtain ⟨c, hc, h⟩ := hx
  exact ⟨c, hc, by rw [neg_mul, h, neg_zero]⟩

theorem mul_mem_LZ (a : R) {x : R} (hx : x ∈ LZ R) : a * x ∈ LZ R := by
  obtain ⟨c, hc, h⟩ := hx
  exact ⟨c, hc, by rw [mul_assoc, h, mul_zero]⟩

/-- In a simple right McCoy ring `Z_ℓ` is closed under addition (mirror of `add_mem_RZ`). -/
theorem add_mem_LZ (hs : IsSimpleRing R) (hm : P_156.right R) {x y : R} (hx : x ∈ LZ R)
    (hy : y ∈ LZ R) : x + y ∈ LZ R := by
  rw [mem_LZ_iff_op] at hx hy ⊢
  rw [MulOpposite.op_add]
  exact add_mem_RZ (R := Rᵐᵒᵖ) inferInstance hm hx hy

/-- A simple left McCoy ring is Dedekind finite. -/
theorem mul_eq_one_comm (hs : IsSimpleRing R) (hm : P_156.left R) {x y : R} (h : x * y = 1) :
    y * x = 1 := by
  have h37 : P_37 R := by
    by_contra h37
    exact T_569_core hs h37 hm
  have hidem : IsIdempotentElem (y * x) := by
    rw [IsIdempotentElem, show y * x * (y * x) = y * (x * y) * x by noncomm_ring, h, mul_one]
  rcases h37 _ hidem with h0 | h1
  · exfalso
    have : x = 0 := by
      calc x = x * y * x := by rw [h, one_mul]
        _ = x * (y * x) := by rw [mul_assoc]
        _ = 0 := by rw [h0, mul_zero]
    rw [this, zero_mul] at h
    exact zero_ne_one h
  · exact h1

/-- In a simple ring that is McCoy on both sides and in which every
regular element is a unit, every left zero-divisor is a right zero-divisor. -/
theorem LZ_subset_RZ (hs : IsSimpleRing R) (hl : P_156.left R) (hr : P_156.right R)
    (hreg : ∀ q : R, q ∈ nonZeroDivisors R → IsUnit q) {x : R} (hx : x ∈ LZ R) : x ∈ RZ R := by
  have : Nontrivial R := IsSimpleRing.instNontrivial
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_mem_RZ
  have hcase : ∀ s, x * s ∈ LZ R ∨ x * s ∈ RZ R := by
    intro s
    by_contra hns
    push Not at hns
    obtain ⟨h1, h2⟩ := hns
    have hreg' : x * s ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff.mpr
      ⟨fun c hc => by by_contra hc0; exact h1 ⟨c, hc0, hc⟩,
        fun c hc => by by_contra hc0; exact h2 ⟨c, hc0, hc⟩⟩
    obtain ⟨u, hu⟩ := hreg _ hreg'
    have h1' : x * (s * ↑u⁻¹) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
    have h2' := mul_eq_one_comm hs hl h1'
    obtain ⟨c, hc, hxc⟩ := hx
    exact hc (by
      calc c = (s * ↑u⁻¹) * x * c := by rw [h2', one_mul]
        _ = 0 := by rw [mul_assoc, hxc, mul_zero])
  by_cases hall : ∀ s, x * s ∈ LZ R
  · exfalso
    obtain ⟨k, p, q, hpq⟩ := SimpleRing.exists_sum_mul_mul_eq_one hx0
    have h1 : (1 : R) ∈ LZ R := by
      rw [← hpq]
      refine Finset.sum_induction _ (· ∈ LZ R) (fun a b ha hb => add_mem_LZ hs hr ha hb)
        ⟨1, one_ne_zero, zero_mul _⟩ fun i _ => ?_
      rw [mul_assoc]
      exact mul_mem_LZ _ (hall _)
    exact one_notMem_LZ h1
  · push Not at hall
    obtain ⟨s1, hs1⟩ := hall
    have hs1R : x * s1 ∈ RZ R := (hcase s1).resolve_left hs1
    by_contra hxR
    rcases hcase (s1 + 1) with h | h
    · apply hs1
      have := add_mem_LZ hs hr h (neg_mem_LZ hx)
      simpa [mul_add] using this
    · apply hxR
      have := add_mem_RZ hs hl h (neg_mem_RZ hs1R)
      simpa [mul_add] using this

/-- The other half of `LZ_subset_RZ` (the mirror, via `Rᵐᵒᵖ`). -/
theorem RZ_subset_LZ (hs : IsSimpleRing R) (hl : P_156.left R) (hr : P_156.right R)
    (hreg : ∀ q : R, q ∈ nonZeroDivisors R → IsUnit q) {x : R} (hx : x ∈ RZ R) : x ∈ LZ R := by
  rw [mem_RZ_iff_op] at hx
  rw [mem_LZ_iff_op]
  exact LZ_subset_RZ (R := Rᵐᵒᵖ) inferInstance hr
    ((RingProperty.left_iff_right_op R).mp hl) (DartLean.forall_isUnit_op_of_forall_isUnit hreg) hx

/-- A simple ring that is McCoy on both sides and in which every regular element
is a unit is a domain. -/
theorem isDomain_of_forall_isUnit (hs : IsSimpleRing R) (hl : P_156.left R)
    (hr : P_156.right R) (hreg : ∀ q : R, q ∈ nonZeroDivisors R → IsUnit q) : IsDomain R := by
  have : Nontrivial R := IsSimpleRing.instNontrivial
  have hleft : ∀ a z, z ∈ RZ R → a * z ∈ RZ R := fun a z hz =>
    LZ_subset_RZ hs hl hr hreg (mul_mem_LZ a (RZ_subset_LZ hs hl hr hreg hz))
  have : NoZeroDivisors R := ⟨fun {a b} hab => by
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr (RZ_eq_zero hs (fun x y => add_mem_RZ hs hl) hleft ⟨a, ha, hab⟩)⟩
  exact NoZeroDivisors.to_isDomain R

end ZeroDivisorIdeals

section Ore

open OreLocalization GoldieQuotient

variable {A : Type u} [Ring A] [OreSet (nonZeroDivisors A)]

local notation "Q" => OreLocalization (nonZeroDivisors A) A

/-- Every polynomial over `Q = (A⁰)⁻¹A` has a common left denominator. -/
theorem exists_poly_denom (F : Q[X]) :
    ∃ (s : nonZeroDivisors A) (F₁ : A[X]), C (ι (s : A)) * F = F₁.map ι := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨s, f₁, hf⟩ := hf
    obtain ⟨t, g₁, hg⟩ := hg
    set s' := OreSet.oreDenom (t : A) s with hs'
    set r' := OreSet.oreNum (t : A) s with hr'
    have hore : (s' : A) * t = r' * s := OreSet.ore_eq (t : A) s
    refine ⟨⟨(s' : A) * t, mul_mem s'.property t.property⟩, C r' * f₁ + C (s' : A) * g₁, ?_⟩
    have e1 : ι ((s' : A) * t) = ι r' * ι (s : A) := by rw [hore, map_mul]
    rw [mul_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C]
    congr 1
    · rw [e1, C_mul, mul_assoc, hf]
    · rw [map_mul, C_mul, mul_assoc, hg]
  | monomial n q =>
    obtain ⟨r, s, h⟩ := exists_mul_eq q
    exact ⟨s, monomial n r, by rw [C_mul_monomial, h, map_monomial]⟩

theorem map_ι_injective : Function.Injective (Polynomial.map (ι : A →+* Q)) :=
  Polynomial.map_injective _ ι_injective

/-- The normalisation step shared by both McCoy transfers. -/
theorem exists_reduction {f g : Q[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f * g = 0) :
    ∃ (v w : nonZeroDivisors A) (f₂ g₁ : A[X]), f₂ ≠ 0 ∧ g₁ ≠ 0 ∧ f₂ * g₁ = 0 ∧
      g₁.map ι = C (ι (v : A)) * g ∧
      f₂.map ι = C (ι (w : A)) * f * C (↑(isUnit_ι v).unit⁻¹ : Q) := by
  obtain ⟨v, g₁, hg1⟩ := exists_poly_denom g
  set u := (isUnit_ι v).unit with hu
  have huv : (u : Q) = ι (v : A) := IsUnit.unit_spec _
  obtain ⟨w, f₂, hf2⟩ := exists_poly_denom (f * C (↑u⁻¹ : Q))
  have hinv : C (↑u⁻¹ : Q) * C (u : Q) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
  have hinv' : C (u : Q) * C (↑u⁻¹ : Q) = 1 := by rw [← C_mul, Units.mul_inv, C_1]
  obtain ⟨w', hw'⟩ := isUnit_ι w
  have hwinv : C (↑w'⁻¹ : Q) * C (ι (w : A)) = 1 := by rw [← hw', ← C_mul, Units.inv_mul, C_1]
  refine ⟨v, w, f₂, g₁, ?_, ?_, ?_, hg1.symm, by rw [← hf2, mul_assoc]⟩
  · rintro rfl
    apply hf
    rw [Polynomial.map_zero] at hf2
    have h1 : f * C (↑u⁻¹ : Q) = 0 := by
      rw [← one_mul (f * _), ← hwinv, mul_assoc, hf2, mul_zero]
    calc f = f * C (↑u⁻¹ : Q) * C (u : Q) := by rw [mul_assoc, hinv, mul_one]
      _ = 0 := by rw [h1, zero_mul]
  · rintro rfl
    apply hg
    rw [Polynomial.map_zero, ← huv] at hg1
    calc g = C (↑u⁻¹ : Q) * (C (u : Q) * g) := by rw [← mul_assoc, hinv, one_mul]
      _ = 0 := by rw [hg1, mul_zero]
  · apply map_ι_injective
    rw [Polynomial.map_mul, Polynomial.map_zero, ← hf2, ← hg1, ← huv]
    calc C (ι (w : A)) * (f * C (↑u⁻¹ : Q)) * (C (u : Q) * g)
        = C (ι (w : A)) * f * (C (↑u⁻¹ : Q) * C (u : Q)) * g := by noncomm_ring
      _ = 0 := by rw [hinv, mul_one, mul_assoc, hfg, mul_zero]

/-- `Q` inherits left McCoy from `A`. -/
theorem P_156_left_oreLocalization (hl : P_156.left A) : P_156.left Q := by
  intro f g hf hg hfg
  obtain ⟨v, w, f₂, g₁, hf2, hg1, h, hgg, -⟩ := exists_reduction hf hg hfg
  obtain ⟨r, hr, hrg⟩ := hl f₂ g₁ hf2 hg1 h
  refine ⟨ι r * ι (v : A), ?_, ?_⟩
  · rw [Ne, (isUnit_ι v).mul_left_eq_zero, map_eq_zero_iff _ ι_injective]
    exact hr
  · rw [C_mul, mul_assoc, ← hgg, ← map_C, ← Polynomial.map_mul, hrg, Polynomial.map_zero]

/-- `Q` inherits right McCoy from `A`. -/
theorem P_156_right_oreLocalization (hr : P_156.right A) : P_156.right Q := by
  refine McCoyCorner.P_156_right_of fun f g hf hg hfg => ?_
  obtain ⟨v, w, f₂, g₁, hf2, hg1, h, -, hff⟩ := exists_reduction hf hg hfg
  obtain ⟨r, hr0, hfr⟩ := McCoyKaschQD.exists_mul_coeff_eq_zero_of_P_156_right hr hf2 hg1 h
  refine ⟨(↑(isUnit_ι v).unit⁻¹ : Q) * ι r, ?_, fun i => ?_⟩
  · rw [Ne, (Units.isUnit _).mul_right_eq_zero, map_eq_zero_iff _ ι_injective]
    exact hr0
  · have hc := congrArg (fun p => p.coeff i) hff
    simp only [coeff_map, coeff_mul_C, coeff_C_mul] at hc
    have h0 : ι (w : A) * (f.coeff i * ((↑(isUnit_ι v).unit⁻¹ : Q) * ι r)) = 0 := by
      rw [← mul_assoc, ← mul_assoc, ← hc, ← map_mul, hfr i, map_zero]
    exact (isUnit_ι w).mul_right_eq_zero.mp h0

theorem nontrivial_oreLocalization [Nontrivial A] : Nontrivial Q :=
  (ι_injective (B := A)).nontrivial

/-- `Q` inherits simplicity from `A`. -/
theorem isSimpleRing_oreLocalization (hs : IsSimpleRing A) : IsSimpleRing Q := by
  have : Nontrivial A := IsSimpleRing.instNontrivial
  have : Nontrivial Q := nontrivial_oreLocalization
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra! h
    refine hI (TwoSidedIdeal.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩)
    · rw [h y hy]; exact (⊥ : TwoSidedIdeal _).zero_mem
    · rw [TwoSidedIdeal.mem_bot] at hy
      rw [hy]; exact I.zero_mem
  obtain ⟨r, s, hrs⟩ := exists_mul_eq x
  have hrI : ι r ∈ I := hrs ▸ I.mul_mem_left _ _ hxI
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at hrs
    exact hx0 ((isUnit_ι s).mul_right_eq_zero.mp hrs)
  obtain ⟨k, p, q, hpq⟩ := SimpleRing.exists_sum_mul_mul_eq_one hr0
  have : ι (∑ i, p i * r * q i) ∈ I := by
    rw [map_sum]
    exact Finset.sum_induction _ (· ∈ I) (fun a b ha hb => I.add_mem ha hb) I.zero_mem fun i _ => by
      rw [map_mul, map_mul]
      exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hrI)
  rwa [hpq, map_one] at this

/-- Every regular element of `Q` is a unit. -/
theorem isUnit_of_mem_nonZeroDivisors_oreLocalization (q : Q) (hq : q ∈ nonZeroDivisors Q) :
    IsUnit q := by
  obtain ⟨a, s, h⟩ := exists_mul_eq q
  rw [mem_nonZeroDivisors_iff] at hq
  have ha : a ∈ nonZeroDivisors A := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h1 : ι (s : A) * (q * ι x) = 0 := by rw [← mul_assoc, h, ← map_mul, hx, map_zero]
      have := hq.1 _ ((isUnit_ι s).mul_right_eq_zero.mp h1)
      exact ι_injective (by rw [this, map_zero])
    · have h1 : ι x * ι (s : A) * q = 0 := by rw [mul_assoc, h, ← map_mul, hx, map_zero]
      have := (isUnit_ι s).mul_left_eq_zero.mp (hq.2 _ h1)
      exact ι_injective (by rw [this, map_zero])
  obtain ⟨u, hu⟩ := isUnit_ι s
  have : q = ↑u⁻¹ * ι a := by rw [← h, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact (Units.isUnit _).mul (isUnit_ι ⟨a, ha⟩)

/-- **T_100966 core (Ore on the left).** A simple ring that is McCoy on both sides and whose regular
elements form a left Ore set is a domain. -/
theorem isDomain_of_oreSet (hs : IsSimpleRing A) (hl : P_156.left A) (hr : P_156.right A) :
    IsDomain A := by
  have : Nontrivial A := IsSimpleRing.instNontrivial
  have hQ : IsDomain Q := isDomain_of_forall_isUnit (isSimpleRing_oreLocalization hs)
    (P_156_left_oreLocalization hl) (P_156_right_oreLocalization hr)
    isUnit_of_mem_nonZeroDivisors_oreLocalization
  have : NoZeroDivisors A :=
    (ι_injective (B := A)).noZeroDivisors ι (map_zero ι) (map_mul ι)
  exact NoZeroDivisors.to_isDomain A

end Ore

end SimpleMcCoy

end DartLean
