module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Jacobson.Radical
public import DartLean.Attributes

@[expose] public section

namespace DartLean

@[implicit_reducible]
def R_165 := FreeAlgebra ℚ (Fin 2)

instance : Ring R_165 := inferInstanceAs (Ring (FreeAlgebra ℚ (Fin 2)))

instance : IsDomain R_165 := inferInstanceAs (IsDomain (FreeAlgebra ℚ (Fin 2)))

-- `R_165` is noncommutative (`P_1` is false, see `not_P_1_R_165`), so `ringKrullDim` (which needs
-- `CommSemiring`) is not statable for it. DART also lists "global dimension = 1" but that
-- dimension has no corresponding lemma name in this repo's template, so it's omitted too.

-- DART lists the Jacobson radical as `{0}`. (DART's justification is that a free algebra on ≥2
-- generators over a field is a primitive ring; primitivity itself has no counterpart in Mathlib,
-- but semiprimitivity — which is what is actually listed — can be proved directly.)
namespace R_165

/-- `R_165` in its monoid-algebra guise: `ℚ`-linear combinations of words in two letters. -/
abbrev A := MonoidAlgebra ℚ (FreeMonoid (Fin 2))

/-- A one-sided inverse in `ℚ[FreeMonoid (Fin 2)]` is forced to be a scalar: `FreeMonoid` has the
`TwoUniqueProds` property, so if the supports of `u` and `v` were not both singletons, `u * v`
would have at least two nonzero coefficients and hence could not be `1`; and singleton supports
`{a}`, `{b}` with `a * b = 1` force `a = b = 1`, as `FreeMonoid` has no nontrivial units. -/
theorem eq_single_one_of_mul_eq_one {u v : A} (h : u * v = 1) :
    ∃ c : ℚ, v = MonoidAlgebra.single 1 c := by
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

theorem isUnit_single_one {d : ℚ} (hd : d ≠ 0) :
    IsUnit (MonoidAlgebra.single (1 : FreeMonoid (Fin 2)) d) :=
  isUnit_iff_exists_inv.2 ⟨MonoidAlgebra.single 1 d⁻¹, by
    rw [MonoidAlgebra.single_mul_single, mul_inv_cancel₀ hd, one_mul, MonoidAlgebra.one_def]⟩

/-- The free algebra is semiprimitive: if `x` is in the Jacobson radical then `1 + x` has a left
inverse, hence is a scalar by `eq_single_one_of_mul_eq_one`, hence `x` is a scalar; a nonzero
scalar is a unit, which would make the Jacobson radical the whole ring. -/
theorem jacobson_eq_bot : Ring.jacobson (FreeAlgebra ℚ (Fin 2)) = ⊥ := by
  have hjac : Ring.jacobson (FreeAlgebra ℚ (Fin 2))
      = Ideal.jacobson (⊥ : Ideal (FreeAlgebra ℚ (Fin 2))) := by
    rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.jacobson]; simp
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.mp (hjac ▸ hx) 1
  rw [Ideal.mem_bot, sub_eq_zero] at hz
  have hz' : z * (x + 1) = 1 := by rw [mul_add, mul_one]; simpa using hz
  set e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 2)
  have he : e z * (e x + 1) = 1 := by simpa using congrArg e hz'
  obtain ⟨c, hc⟩ := eq_single_one_of_mul_eq_one he
  have hex : e x = MonoidAlgebra.single 1 (c - 1) := by
    have h1 : e x = MonoidAlgebra.single (1 : FreeMonoid (Fin 2)) c - 1 := by
      rw [← hc]; exact (add_sub_cancel_right _ _).symm
    rw [h1, MonoidAlgebra.one_def, ← MonoidAlgebra.single_sub]
  rcases eq_or_ne (c - 1) 0 with h0 | h0
  · rw [h0] at hex
    simp only [MonoidAlgebra.single_zero] at hex
    have hx0 : x = 0 := by simpa using congrArg e.symm hex
    simp [hx0]
  · exfalso
    have hux : IsUnit x := by
      have h2 : IsUnit (e x) := hex ▸ isUnit_single_one h0
      simpa using h2.map e.symm.toAlgHom.toRingHom
    exact absurd (Ideal.eq_top_of_isUnit_mem _ hx hux) (Ring.jacobson_lt_top _).ne

end R_165

attribute [dart_ring] R_165

end DartLean
