module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Jacobson.Radical
public import DartLean.Attributes

@[expose] public section

namespace DartLean

@[implicit_reducible]
def R_166 := FreeAlgebra ℤ ℕ

instance : Ring R_166 := inferInstanceAs (Ring (FreeAlgebra ℤ ℕ))

instance : IsDomain R_166 := inferInstanceAs (IsDomain (FreeAlgebra ℤ ℕ))

-- `R_166` is noncommutative (`P_1` is false, see `not_P_1_R_166`), so `ringKrullDim` (which needs
-- `CommSemiring`) is not statable for it. DART lists no dimensions for this ring anyway.

-- DART lists the Jacobson radical as `{0}`. (DART's justification is that a free algebra on ≥2
-- generators is a primitive ring; primitivity itself has no counterpart in Mathlib, but
-- semiprimitivity — which is what is actually listed — can be proved directly.)
namespace R_166

/-- `R_166` in its monoid-algebra guise: `ℤ`-linear combinations of words in countably many
letters. -/
abbrev A := MonoidAlgebra ℤ (FreeMonoid ℕ)

/-- A one-sided inverse in `ℤ[FreeMonoid ℕ]` is forced to be a scalar: `FreeMonoid` has the
`TwoUniqueProds` property, so if the supports of `u` and `v` were not both singletons, `u * v`
would have at least two nonzero coefficients and hence could not be `1`; and singleton supports
`{a}`, `{b}` with `a * b = 1` force `a = b = 1`, as `FreeMonoid` has no nontrivial units. -/
theorem eq_single_one_of_mul_eq_one {u v : A} (h : u * v = 1) :
    ∃ c : ℤ, v = MonoidAlgebra.single 1 c := by
  classical
  have hu0 : u ≠ 0 := by rintro rfl; simp at h
  have hv0 : v ≠ 0 := by rintro rfl; simp at h
  have hsu : u.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; simpa using hu0
  have hsv : v.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; simpa using hv0
  have key : ∀ a b, a ∈ u.coeff.support → b ∈ v.coeff.support →
      UniqueMul u.coeff.support v.coeff.support a b → a * b = 1 := by
    intro a b ha hb hab
    have hc := MonoidAlgebra.coeff_mul_mul_of_uniqueMul hab
    rw [h] at hc
    have hne : u.coeff a * v.coeff b ≠ 0 :=
      mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb)
    by_contra hab1
    exact hne (hc ▸ by simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Ne.symm hab1])
  by_cases hcard : 1 < u.coeff.support.card * v.coeff.support.card
  · obtain ⟨p1, hp1, p2, hp2, hne, hu1, hu2⟩ := TwoUniqueProds.uniqueMul_of_one_lt_card hcard
    rw [Finset.mem_product] at hp1 hp2
    have e1 := mul_eq_one.mp (key _ _ hp1.1 hp1.2 hu1)
    have e2 := mul_eq_one.mp (key _ _ hp2.1 hp2.2 hu2)
    exact absurd (Prod.ext (e1.1.trans e2.1.symm) (e1.2.trans e2.2.symm)) hne
  · rw [not_lt] at hcard
    have h1u : 1 ≤ u.coeff.support.card := Finset.card_pos.mpr hsu
    have h1v : 1 ≤ v.coeff.support.card := Finset.card_pos.mpr hsv
    obtain ⟨hcu, hcv⟩ := mul_eq_one.mp (le_antisymm hcard (by nlinarith))
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcu
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcv
    have huniq : UniqueMul u.coeff.support v.coeff.support a b := by
      intro p q hp hq _
      rw [ha, Finset.mem_singleton] at hp
      rw [hb, Finset.mem_singleton] at hq
      exact ⟨hp, hq⟩
    have hb1 : b = 1 := (mul_eq_one.mp (key a b (by rw [ha]; simp) (by rw [hb]; simp) huniq)).2
    refine ⟨v.coeff b, ?_⟩
    rw [← hb1]
    apply MonoidAlgebra.coeff_injective
    rw [MonoidAlgebra.coeff_single]
    exact Finsupp.eq_single_iff.mpr ⟨by rw [hb], rfl⟩

/-- The free algebra is semiprimitive. If `x` is in the Jacobson radical then for every `y` the
element `x * y + 1` has a left inverse, hence is a scalar by `eq_single_one_of_mul_eq_one`.
Taking `y = 1` shows `x` itself is a scalar `single 1 d`; taking `y` to be the first generator
turns that scalar into `single (of 0) d`, which can only be a scalar again when `d = 0`.

(Over `ℚ` — cf. `R_165` — one instead finishes by noting a nonzero scalar is a unit and so cannot
lie in the Jacobson radical; over `ℤ` that fails, since e.g. `2` is a nonzero non-unit, which is
why the second, generator-valued choice of `y` is needed here.) -/
theorem jacobson_eq_bot : Ring.jacobson (FreeAlgebra ℤ ℕ) = ⊥ := by
  have hjac : Ring.jacobson (FreeAlgebra ℤ ℕ)
      = Ideal.jacobson (⊥ : Ideal (FreeAlgebra ℤ ℕ)) := by
    rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.jacobson]; simp
  rw [eq_bot_iff]
  intro x hx
  set e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := ℕ)
  -- `y * x + 1` is a scalar for every `y`.
  have scalar : ∀ y : FreeAlgebra ℤ ℕ, ∃ c : ℤ, e y * e x + 1 = MonoidAlgebra.single 1 c := by
    intro y
    obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.mp (hjac ▸ hx) y
    rw [Ideal.mem_bot, sub_eq_zero] at hz
    have hz' : z * (y * x + 1) = 1 := by rw [mul_add, mul_one, ← mul_assoc]; exact hz
    exact eq_single_one_of_mul_eq_one (u := e z) (by simpa using congrArg e hz')
  -- Taking `y = 1`: `x` is a scalar.
  obtain ⟨c, hc⟩ := scalar 1
  have hex : e x = MonoidAlgebra.single 1 (c - 1) := by
    rw [map_one, one_mul] at hc
    rw [show e x = MonoidAlgebra.single (1 : FreeMonoid ℕ) c - 1 from
      by rw [← hc]; exact (add_sub_cancel_right _ _).symm, MonoidAlgebra.one_def,
      ← MonoidAlgebra.single_sub]
  -- Taking `y` to be the first generator: that scalar has to vanish.
  obtain ⟨c', hc'⟩ := scalar (e.symm (MonoidAlgebra.single (FreeMonoid.of 0) 1))
  rw [e.apply_symm_apply, hex, MonoidAlgebra.single_mul_single, one_mul, mul_one] at hc'
  have hone : (FreeMonoid.of 0 : FreeMonoid ℕ) ≠ 1 := FreeMonoid.of_ne_one _
  have hcoeff := congrArg (fun f : A => f.coeff (FreeMonoid.of 0)) hc'
  have hd : c - 1 = 0 := by
    simpa [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, MonoidAlgebra.one_def,
      Finsupp.single_apply, Ne.symm hone] using hcoeff
  have hx0 : x = 0 := by
    have : e x = 0 := by rw [hex, hd, MonoidAlgebra.single_zero]
    simpa using congrArg e.symm this
  simp [hx0]

end R_166

attribute [dart_ring] R_166

end DartLean
