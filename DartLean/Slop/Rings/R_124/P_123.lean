module

public import DartLean.RingProperties.P_123.Def
public import DartLean.Slop.Rings.R_124.Def
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

namespace DartLean

open AddMonoidAlgebra

/-! # `RING_000124` (Cohn's `F₂[Γ]`) is **not** a GCD domain (`PROP_000123`)

DART's reason (`has_on_left = false`), following Cohn:

> `(1,2)` and `(2,1)` do not have a GCD.

Formally: the common divisors of the monomials `X^{(1,2)}` and `X^{(2,1)}` in `F₂[Γ]`,
`Γ = {(0,0)} ∪ ℚ_{>0}²`, are exactly the monomials `X^{(p,q)}` with `(p,q) ∈ Γ`, `p < 1`, `q < 1`
(`common_divisor_bounds`), a family with no greatest element for divisibility: from any such
`(p,q)` one passes to `((1+p)/2, (1+q)/2)`, again a common divisor, which does **not** divide
`X^{(p,q)}`.

The only real work is the classification of divisors of a monomial (`eq_single_of_mul_eq_single`):
a factorization of a monomial in a monoid algebra over a linearly ordered exponent monoid has
monomial factors.  `Γ ⊆ ℚ × ℚ` is only partially ordered, so we linearize it with the injective
additive weight `w(p, q) = p + √2 · q` into `ℝ` — injective exactly because `√2` is irrational.
Comparing the `w`-minimal and `w`-maximal exponents of the two factors forces each support to be
a singleton. -/

/-! ### The weight `w(p,q) = p + √2 q` -/

/-- An injective additive weight `Γ → ℝ`. -/
noncomputable def w124 (g : CohnMonoid) : ℝ :=
  ((g : ℚ × ℚ).1 : ℝ) + Real.sqrt 2 * ((g : ℚ × ℚ).2 : ℝ)

theorem w124_add (a b : CohnMonoid) : w124 (a + b) = w124 a + w124 b := by
  simp only [w124, AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem w124_injective : Function.Injective w124 := by
  intro a b hab
  have hq : (a : ℚ × ℚ).2 = (b : ℚ × ℚ).2 := by
    by_contra hne
    have hd : ((a : ℚ × ℚ).2 - (b : ℚ × ℚ).2 : ℚ) ≠ 0 := sub_ne_zero.mpr hne
    have hdR : (((a : ℚ × ℚ).2 - (b : ℚ × ℚ).2 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hd
    have key : Real.sqrt 2 * (((a : ℚ × ℚ).2 - (b : ℚ × ℚ).2 : ℚ) : ℝ)
        = (((b : ℚ × ℚ).1 - (a : ℚ × ℚ).1 : ℚ) : ℝ) := by
      simp only [w124] at hab
      push_cast
      nlinarith [hab]
    have hR : Real.sqrt 2 =
        (((b : ℚ × ℚ).1 - (a : ℚ × ℚ).1) / ((a : ℚ × ℚ).2 - (b : ℚ × ℚ).2) : ℚ) := by
      rw [Rat.cast_div, eq_div_iff hdR]
      exact key
    exact irrational_sqrt_two ⟨_, hR.symm⟩
  have hp : (a : ℚ × ℚ).1 = (b : ℚ × ℚ).1 := by
    simp only [w124, hq] at hab
    have : ((a : ℚ × ℚ).1 : ℝ) = ((b : ℚ × ℚ).1 : ℝ) := by linarith
    exact_mod_cast this
  exact Subtype.ext (Prod.ext hp hq)

/-! ### Divisors of a monomial are monomials -/

/-- If `a` is `w`-minimal in `supp u` and `b` is `w`-minimal in `supp v`, then `a + b` has a
unique representation as a sum of exponents from the two supports. -/
theorem uniqueAdd_of_min {u v : AddMonoidAlgebra (ZMod 2) CohnMonoid} {a b : CohnMonoid}
    (ha : ∀ x ∈ u.coeff.support, w124 a ≤ w124 x)
    (hb : ∀ y ∈ v.coeff.support, w124 b ≤ w124 y) :
    UniqueAdd u.coeff.support v.coeff.support a b := by
  intro x y hx hy hxy
  have h1 : w124 x + w124 y = w124 a + w124 b := by
    rw [← w124_add, ← w124_add, hxy]
  have hxa := ha x hx
  have hyb := hb y hy
  have hx' : w124 x = w124 a := by linarith
  have hy' : w124 y = w124 b := by linarith
  exact ⟨w124_injective hx', w124_injective hy'⟩

theorem uniqueAdd_of_max {u v : AddMonoidAlgebra (ZMod 2) CohnMonoid} {a b : CohnMonoid}
    (ha : ∀ x ∈ u.coeff.support, w124 x ≤ w124 a)
    (hb : ∀ y ∈ v.coeff.support, w124 y ≤ w124 b) :
    UniqueAdd u.coeff.support v.coeff.support a b := by
  intro x y hx hy hxy
  have h1 : w124 x + w124 y = w124 a + w124 b := by
    rw [← w124_add, ← w124_add, hxy]
  have hxa := ha x hx
  have hyb := hb y hy
  have hx' : w124 x = w124 a := by linarith
  have hy' : w124 y = w124 b := by linarith
  exact ⟨w124_injective hx', w124_injective hy'⟩

theorem single_one_ne_zero (m : CohnMonoid) :
    (single m (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) CohnMonoid) ≠ 0 := by
  intro h
  have := congrArg (fun x : AddMonoidAlgebra (ZMod 2) CohnMonoid => x.coeff m) h
  simp [coeff_single] at this

theorem support_single_one (m : CohnMonoid) :
    (single m (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support = {m} := by
  rw [coeff_single, Finsupp.support_single]
  simp

/-- **Divisors of a monomial are monomials.**  If `u * v` is a monomial then so is `u`. -/
theorem eq_single_of_mul_eq_single {u v : AddMonoidAlgebra (ZMod 2) CohnMonoid}
    {m : CohnMonoid} (h : u * v = single m 1) : ∃ e : CohnMonoid, u = single e 1 := by
  classical
  have hne : (single m (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) CohnMonoid) ≠ 0 :=
    single_one_ne_zero m
  have hu : u ≠ 0 := by rintro rfl; rw [zero_mul] at h; exact hne h.symm
  have hv : v ≠ 0 := by rintro rfl; rw [mul_zero] at h; exact hne h.symm
  have hus : u.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; simpa using hu
  have hvs : v.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; simpa using hv
  obtain ⟨a₀, ha₀, hamin⟩ := Finset.exists_min_image u.coeff.support w124 hus
  obtain ⟨a₁, ha₁, hamax⟩ := Finset.exists_max_image u.coeff.support w124 hus
  obtain ⟨b₀, hb₀, hbmin⟩ := Finset.exists_min_image v.coeff.support w124 hvs
  obtain ⟨b₁, hb₁, hbmax⟩ := Finset.exists_max_image v.coeff.support w124 hvs
  have hsupp : (u * v).coeff.support = {m} := by rw [h]; exact support_single_one m
  have hmin : a₀ + b₀ = m := by
    have hc : (u * v).coeff (a₀ + b₀) = u.coeff a₀ * v.coeff b₀ :=
      coeff_mul_add_of_uniqueAdd (uniqueAdd_of_min hamin hbmin)
    have hne' : (u * v).coeff (a₀ + b₀) ≠ 0 := by
      rw [hc]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha₀) (Finsupp.mem_support_iff.mp hb₀)
    have := Finsupp.mem_support_iff.mpr hne'
    rw [hsupp, Finset.mem_singleton] at this
    exact this
  have hmax : a₁ + b₁ = m := by
    have hc : (u * v).coeff (a₁ + b₁) = u.coeff a₁ * v.coeff b₁ :=
      coeff_mul_add_of_uniqueAdd (uniqueAdd_of_max hamax hbmax)
    have hne' : (u * v).coeff (a₁ + b₁) ≠ 0 := by
      rw [hc]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha₁) (Finsupp.mem_support_iff.mp hb₁)
    have := Finsupp.mem_support_iff.mpr hne'
    rw [hsupp, Finset.mem_singleton] at this
    exact this
  have hw : w124 a₀ + w124 b₀ = w124 a₁ + w124 b₁ := by
    rw [← w124_add, ← w124_add, hmin, hmax]
  have h1 : w124 a₀ ≤ w124 a₁ := hamin a₁ ha₁
  have h2 : w124 b₀ ≤ w124 b₁ := hbmin b₁ hb₁
  have ha : w124 a₀ = w124 a₁ := by linarith
  have hsub : u.coeff.support ⊆ {a₀} := by
    intro x hx
    rw [Finset.mem_singleton]
    refine w124_injective (le_antisymm ?_ (hamin x hx))
    rw [ha]; exact hamax x hx
  refine ⟨a₀, ?_⟩
  have hcoeff : u.coeff = Finsupp.single a₀ (1 : ZMod 2) := by
    refine Finsupp.eq_single_iff.mpr ⟨hsub, ?_⟩
    have hc0 : u.coeff a₀ ≠ 0 := Finsupp.mem_support_iff.mp ha₀
    revert hc0
    generalize u.coeff a₀ = c
    revert c
    decide
  calc u = .ofCoeff u.coeff := rfl
    _ = single a₀ 1 := by rw [hcoeff]; rfl

/-- The exponent form of divisibility between monomials. -/
theorem single_dvd_single_iff {e m : CohnMonoid} :
    (single e (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) CohnMonoid) ∣ single m 1 ↔
      ∃ f : CohnMonoid, e + f = m := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨f, rfl⟩ := eq_single_of_mul_eq_single (u := v) (v := single e 1) (m := m)
      (by rw [mul_comm]; exact hv.symm)
    rw [single_mul_single, mul_one] at hv
    refine ⟨f, ?_⟩
    have hcc := congrArg AddMonoidAlgebra.coeff hv
    simp only [coeff_single] at hcc
    exact (Finsupp.single_left_injective (b := (1 : ZMod 2)) one_ne_zero hcc).symm
  · rintro ⟨f, rfl⟩
    exact ⟨single f 1, by rw [single_mul_single, mul_one]⟩

/-! ### Cohn's two elements -/

/-- `(1,2) ∈ Γ`. -/
def alpha124 : CohnMonoid := ⟨(1, 2), one_two_mem_CohnMonoid⟩

/-- `(2,1) ∈ Γ`. -/
def beta124 : CohnMonoid := ⟨(2, 1), two_one_mem_CohnMonoid⟩

/-- Every common divisor exponent of `(1,2)` and `(2,1)` has both coordinates in `[0, 1)`. -/
theorem common_divisor_bounds {e : CohnMonoid}
    (ha : ∃ f : CohnMonoid, e + f = alpha124) (hb : ∃ f : CohnMonoid, e + f = beta124) :
    0 ≤ (e : ℚ × ℚ).1 ∧ (e : ℚ × ℚ).1 < 1 ∧ 0 ≤ (e : ℚ × ℚ).2 ∧ (e : ℚ × ℚ).2 < 1 := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  have he := e.property
  have hf' := f.property
  have hg' := g.property
  rw [mem_CohnMonoid] at he hf' hg'
  have hfa : ((f : ℚ × ℚ)).1 = 1 - (e : ℚ × ℚ).1 ∧ ((f : ℚ × ℚ)).2 = 2 - (e : ℚ × ℚ).2 := by
    have := congrArg (fun x : CohnMonoid => (x : ℚ × ℚ)) hf
    simp only [AddSubmonoid.coe_add, alpha124] at this
    constructor
    · have := congrArg Prod.fst this; simp at this; linarith
    · have := congrArg Prod.snd this; simp at this; linarith
  have hgb : ((g : ℚ × ℚ)).1 = 2 - (e : ℚ × ℚ).1 ∧ ((g : ℚ × ℚ)).2 = 1 - (e : ℚ × ℚ).2 := by
    have := congrArg (fun x : CohnMonoid => (x : ℚ × ℚ)) hg
    simp only [AddSubmonoid.coe_add, beta124] at this
    constructor
    · have := congrArg Prod.fst this; simp at this; linarith
    · have := congrArg Prod.snd this; simp at this; linarith
  rw [hfa.1, hfa.2] at hf'
  rw [hgb.1, hgb.2] at hg'
  rcases he with ⟨he1, he2⟩ | ⟨he1, he2⟩ <;>
    rcases hf' with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩ <;>
      rcases hg' with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩ <;>
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **`RING_000124` is not a GCD domain.** -/
theorem not_isGCDMonoid_R_124 : ¬ IsGCDMonoid (AddMonoidAlgebra (ZMod 2) CohnMonoid) := by
  rintro ⟨inst⟩
  set A : AddMonoidAlgebra (ZMod 2) CohnMonoid := single alpha124 1 with hA
  set B : AddMonoidAlgebra (ZMod 2) CohnMonoid := single beta124 1 with hB
  obtain ⟨e, he⟩ := eq_single_of_mul_eq_single
    (u := inst.gcd A B) (v := (inst.gcd_dvd_left A B).choose) (m := alpha124)
    (inst.gcd_dvd_left A B).choose_spec.symm
  have hda : (single e (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) CohnMonoid) ∣ A := by
    rw [← he]; exact inst.gcd_dvd_left A B
  have hdb : (single e (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) CohnMonoid) ∣ B := by
    rw [← he]; exact inst.gcd_dvd_right A B
  obtain ⟨he1, he2, he3, he4⟩ :=
    common_divisor_bounds (single_dvd_single_iff.mp hda) (single_dvd_single_iff.mp hdb)
  -- the strictly better common divisor
  set p : ℚ := (1 + (e : ℚ × ℚ).1) / 2 with hp
  set q : ℚ := (1 + (e : ℚ × ℚ).2) / 2 with hq
  have hpq : ((p, q) : ℚ × ℚ) ∈ CohnMonoid := Or.inr ⟨by simp [hp]; linarith, by simp [hq]; linarith⟩
  set c : CohnMonoid := ⟨(p, q), hpq⟩ with hc
  have hca : (single c (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) CohnMonoid) ∣ A := by
    refine single_dvd_single_iff.mpr ⟨⟨(1 - p, 2 - q), Or.inr ⟨by simp [hp]; linarith, by
      simp [hq]; linarith⟩⟩, ?_⟩
    apply Subtype.ext
    simp only [AddSubmonoid.coe_add, alpha124, hc]
    ext <;> simp
  have hcb : (single c (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) CohnMonoid) ∣ B := by
    refine single_dvd_single_iff.mpr ⟨⟨(2 - p, 1 - q), Or.inr ⟨by simp [hp]; linarith, by
      simp [hq]; linarith⟩⟩, ?_⟩
    apply Subtype.ext
    simp only [AddSubmonoid.coe_add, beta124, hc]
    ext <;> simp
  have hcd : (single c (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) CohnMonoid) ∣ single e 1 := by
    exact he ▸ inst.dvd_gcd hca hcb
  obtain ⟨h, hh⟩ := single_dvd_single_iff.mp hcd
  have := congrArg (fun x : CohnMonoid => (x : ℚ × ℚ).1) hh
  simp only [AddSubmonoid.coe_add, Prod.fst_add, hc] at this
  have hh' := h.property
  rw [mem_CohnMonoid] at hh'
  rcases hh' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [hp] at this <;> linarith

/-- DART records `PROP_000123` (GCD domain) as **false** for `RING_000124`. -/
@[dart_ring_property]
theorem not_P_123_R_124 : ¬ P_123 R_124 := by
  rintro ⟨hcomm, hdom, hgcd⟩
  exact not_isGCDMonoid_R_124 hgcd

end DartLean
