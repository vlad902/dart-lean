module

public import DartLean.Slop.Dimension.OsofskyExact

@[expose] public section

/-!
# `gl.dim ≥ 3` from a Boolean family of idempotents modulo a non-zero-divisor

Let `S` be a commutative ring with a non-zero-divisor `x` such that `S ⧸ (x)` carries a Boolean
family of idempotents `e : Set ℕ → S ⧸ (x)` (`e (S ∩ T) = e S * e T`, `e ∅ = 0`, `e {i} ≠ 0`).
Then `gl.dim S ≥ 3` (`three_le_globalDimension_of_quotient`; `three_le_globalDimension_of_family`
for a family in `S` itself whose singletons avoid `(x)`), and with a second non-zero-divisor `y` of
`S ⧸ (x)` and the family in `(S ⧸ (x)) ⧸ (y)`, `gl.dim S ≥ 4`
(`four_le_globalDimension_of_quotient₂`).  With `w.gl.dim S ≤ 1` and `#S ≤ 𝔠`, a family in `S`
whose singletons avoid `(x)` gives the exact value `gl.dim S = alephIndex 𝔠 + 2`
(`globalDimension_eq_of_family`).

This is the `ℵ₁` case of B. L. Osofsky, *Homological dimension and cardinality*, Trans. Amer.
Math. Soc. **151** (1970) 641–649, Theorem A, plus Kaplansky's first change of rings theorem: the
Boolean family gives a nice family of size `𝔠 ≥ ℵ₁` (`IsNiceFamily.of_boolean_uLift`), so
`alephIndexENat_add_two_le_globalDimension_of_quotient` (resp. `…_three_…_quotient₂`) applies.
-/

universe u

open Cardinal

namespace DartLean

open FlatChangeOfRings

theorem aleph_one_le_mk_uLift_set_nat : ℵ₁ ≤ #(ULift.{u} (Set ℕ)) := by
  rw [mk_uLift_set_nat]; exact aleph_one_le_continuum

theorem one_le_alephIndexENat_mk_uLift_set_nat :
    ((1 : ℕ) : ℕ∞) ≤ alephIndexENat #(ULift.{u} (Set ℕ)) :=
  le_alephIndexENat_of_aleph_le (by simpa using aleph_one_le_mk_uLift_set_nat)

/-- **`gl.dim S ≥ 3`** for a commutative ring `S` with a non-zero-divisor `x` such that `S ⧸ (x)`
carries a Boolean family of idempotents `e : Set ℕ → S ⧸ (x)` (ZFC; Osofsky's Theorem A at `ℵ₁`
plus Kaplansky's first change of rings theorem). -/
theorem three_le_globalDimension_of_quotient {S : Type u} [CommRing S] {x : S}
    (hx : x ∈ nonZeroDivisors S) (e : Set ℕ → Bq x) (h1 : ∀ S T, e (S ∩ T) = e S * e T)
    (h2 : e ∅ = 0) (h3 : ∀ i, e {i} ≠ 0) : (3 : WithBot ℕ∞) ≤ globalDimension.{u} S := by
  have h := alephIndexENat_add_two_le_globalDimension_of_quotient hx
    (IsNiceFamily.of_boolean_uLift e h1 h2 h3) aleph_one_le_mk_uLift_set_nat
  refine le_trans ?_ h
  have : (3 : ℕ∞) ≤ alephIndexENat #(ULift.{u} (Set ℕ)) + 1 + 1 := by
    calc (3 : ℕ∞) = (1 : ℕ) + 1 + 1 := by norm_num
      _ ≤ _ := by gcongr; exact one_le_alephIndexENat_mk_uLift_set_nat
  exact WithBot.coe_le_coe.mpr this

/-- **`gl.dim S ≥ 4`** for two successive non-zero-divisors: `x ∈ S⁰`, `y ∈ (S ⧸ (x))⁰`, and a
Boolean family of idempotents in `(S ⧸ (x)) ⧸ (y)`. -/
theorem four_le_globalDimension_of_quotient₂ {S : Type u} [CommRing S] {x : S}
    (hx : x ∈ nonZeroDivisors S) {y : Bq x} (hy : y ∈ nonZeroDivisors (Bq x)) (e : Set ℕ → Bq y)
    (h1 : ∀ S T, e (S ∩ T) = e S * e T) (h2 : e ∅ = 0) (h3 : ∀ i, e {i} ≠ 0) :
    (4 : WithBot ℕ∞) ≤ globalDimension.{u} S := by
  have h := alephIndexENat_add_three_le_globalDimension_of_quotient₂ hx hy
    (IsNiceFamily.of_boolean_uLift e h1 h2 h3) aleph_one_le_mk_uLift_set_nat
  refine le_trans ?_ h
  have : (4 : ℕ∞) ≤ alephIndexENat #(ULift.{u} (Set ℕ)) + 1 + 2 := by
    calc (4 : ℕ∞) = (1 : ℕ) + 1 + 2 := by norm_num
      _ ≤ _ := by gcongr; exact one_le_alephIndexENat_mk_uLift_set_nat
  exact WithBot.coe_le_coe.mpr this

/-- `three_le_globalDimension_of_quotient` for a Boolean family in `S` itself whose singletons avoid
`(x)`. -/
theorem three_le_globalDimension_of_family {S : Type u} [CommRing S] {x : S}
    (hx : x ∈ nonZeroDivisors S) (e : Set ℕ → S) (h1 : ∀ S T, e (S ∩ T) = e S * e T)
    (h2 : e ∅ = 0) (h3 : ∀ i, e {i} ∉ Ideal.span {x}) :
    (3 : WithBot ℕ∞) ≤ globalDimension.{u} S :=
  three_le_globalDimension_of_quotient hx (fun T ↦ Ideal.Quotient.mk _ (e T))
    (fun S T ↦ by simp only [h1, map_mul]) (by simp only [h2, map_zero])
    (fun i h ↦ h3 i (Ideal.Quotient.eq_zero_iff_mem.mp h))

/-- **Exact global dimension through a Boolean family modulo a non-zero-divisor.**  For a
commutative ring `S` with `#S ≤ 𝔠` and `w.gl.dim S ≤ 1`, a non-zero-divisor `x` and a Boolean
family `e : Set ℕ → S` of idempotents (`e (A ∩ B) = e A * e B`, `e ∅ = 0`) whose singletons avoid
`(x)` give `gl.dim S = alephIndex 𝔠 + 2`. -/
theorem globalDimension_eq_of_family {S : Type u} [CommRing S] [Nontrivial S] {x : S}
    (hx : x ∈ nonZeroDivisors S) (e : Set ℕ → S) (h1 : ∀ A B, e (A ∩ B) = e A * e B)
    (h2 : e ∅ = 0) (h3 : ∀ i, e {i} ∉ Ideal.span {x}) (hw : weakGlobalDim S ≤ 1)
    (hS : #S ≤ 𝔠) :
    globalDimension.{u} S = ((alephIndexENat Cardinal.continuum.{u} + 2 : ℕ∞) : WithBot ℕ∞) := by
  have he := IsNiceFamily.of_boolean_uLift (R := FlatChangeOfRings.Bq x)
    (fun T ↦ Ideal.Quotient.mk _ (e T)) (fun A B ↦ by simp only [h1, map_mul])
    (by simp only [h2, map_zero]) (fun i h ↦ h3 i (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have h := globalDimension_eq_of_quotient hx he hw (hS.trans_eq mk_uLift_set_nat.symm)
    (aleph_one_le_continuum.trans_eq mk_uLift_set_nat.symm)
  rw [h, mk_uLift_set_nat, add_assoc, one_add_one_eq_two]

end DartLean
