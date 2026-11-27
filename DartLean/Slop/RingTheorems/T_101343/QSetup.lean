module

public import DartLean.Slop.RingTheorems.T_100738
public import TauCeti.RingTheory.Jacobson.MulOpposite

@[expose] public section

universe u v w

namespace DartLean

/-! # The QF quotient ring of a finite-dimensional FPF ring as a two-sided order (for `T_101343`)

`IsOrder ι` says that `ι : R → Q` is injective and that every `q ∈ Q` is both a right fraction
`q ι(s) = ι(a)` and a left fraction `ι(s) q = ι(a)` with `ι(s)` a unit.  For such `ι`, finite
families have common denominators (`exists_right_denom`, `exists_left_denom`; these use only the
fractions of one side).

For `R` left FPF (`P_79.left`) of finite left uniform dimension (`P_85.left`) with the ACC on right
annihilators (`P_89.right`), the classical right quotient ring `QuotRing R` (an Ore localization of
`Rᵐᵒᵖ`, `FaticoniQF.ιQ`; it needs the right Ore instance of `FPFOre.P_94_right_of_P_79_left`) is:
* a two-sided order (`isOrder_ιQ`, the left fractions coming from `T_100738_mirror`);
* left self-injective (`injective_quotRing`) and right Noetherian (`isNoetherianRing_op_quotRing`),
  hence semiprimary (`isSemiprimaryRing_quotRing`) and Artinian on both sides
  (`isArtinianRing_quotRing`, `isArtinianRing_op_quotRing`), i.e. QF.
-/

namespace QF101343

open MulOpposite FaticoniQF

/-- `ι : R → Q` is injective and every element of `Q` is a right fraction `q ι(s) = ι(a)` and a
left fraction `ι(s) q = ι(a)` with `ι(s)` a unit. -/
structure IsOrder {R : Type v} {Q : Type w} [Ring R] [Ring Q] (ι : R →+* Q) : Prop where
  inj : Function.Injective ι
  right : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ q * ι s = ι a
  left : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ ι s * q = ι a

section Denominators

variable {R : Type v} {Q : Type w} [Ring R] [Ring Q] {ι : R →+* Q}

/-- A common right denominator of finitely many elements. -/
theorem exists_right_denom (hfrac : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ q * ι s = ι a) {n : ℕ}
    (q : Fin n → Q) :
    ∃ d : R, IsUnit (ι d) ∧ ∀ i, ∃ a : R, q i * ι d = ι a := by
  induction n with
  | zero => exact ⟨1, by simp, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨d, hd, hq⟩ := ih (fun i => q i.succ)
    obtain ⟨a₀, s, hs, h₀⟩ := hfrac (q 0 * ι d)
    refine ⟨d * s, by rw [map_mul]; exact hd.mul hs, fun i => ?_⟩
    refine Fin.cases ⟨a₀, by rw [map_mul, ← mul_assoc, h₀]⟩ (fun i => ?_) i
    obtain ⟨a, ha⟩ := hq i
    exact ⟨a * s, by rw [map_mul, ← mul_assoc, ha, map_mul]⟩

/-- A common left denominator of finitely many elements. -/
theorem exists_left_denom (hfrac : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ ι s * q = ι a) {n : ℕ}
    (q : Fin n → Q) :
    ∃ c : R, IsUnit (ι c) ∧ ∀ i, ∃ a : R, ι c * q i = ι a := by
  induction n with
  | zero => exact ⟨1, by simp, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨c, hc, hq⟩ := ih (fun i => q i.succ)
    obtain ⟨a₀, s, hs, h₀⟩ := hfrac (ι c * q 0)
    refine ⟨s * c, by rw [map_mul]; exact hs.mul hc, fun i => ?_⟩
    refine Fin.cases ⟨a₀, by rw [map_mul, mul_assoc, h₀]⟩ (fun i => ?_) i
    obtain ⟨a, ha⟩ := hq i
    exact ⟨s * a, by rw [map_mul, mul_assoc, ha, map_mul]⟩

end Denominators

section Ore

variable {R : Type u} [Ring R] [OreLocalization.OreSet (nonZeroDivisors Rᵐᵒᵖ)]

/-- The classical right quotient ring `R R⁰⁻¹`, modelled as `(Rᵐᵒᵖ[(R⁰)ᵐᵒᵖ⁻¹])ᵐᵒᵖ`; the codomain
of `FaticoniQF.ιQ`. -/
abbrev QuotRing (R : Type u) [Ring R] [OreLocalization.OreSet (nonZeroDivisors Rᵐᵒᵖ)] : Type u :=
  (OreLocalization (nonZeroDivisors Rᵐᵒᵖ) Rᵐᵒᵖ)ᵐᵒᵖ

/-- **`ιQ` is a two-sided order**: right fractions are native; left fractions come from the left
Ore condition of `T_100738_mirror`. -/
theorem isOrder_ιQ (h79 : P_79.{u}.left R) (h85 : P_85.left R) (h89 : P_89.right R) :
    IsOrder (ιQ (R := R)) := by
  have hQ := isRightQuot_ιQ (R := R)
  obtain ⟨inst⟩ : P_94.left R := (T_100738_mirror ⟨h79, h85, h89⟩).1
  refine ⟨hQ.inj, fun q => ?_, fun q => ?_⟩
  · obtain ⟨a, s, hs, h⟩ := hQ.frac q
    exact ⟨a, s, hQ.isUnit s hs, h⟩
  · obtain ⟨a, s, hs, v, hsv, -, rfl⟩ := hQ.exists_eq q
    have hore := inst.ore_eq a ⟨s, hs⟩
    refine ⟨inst.oreNum a ⟨s, hs⟩, inst.oreDenom a ⟨s, hs⟩,
      hQ.isUnit _ (inst.oreDenom a ⟨s, hs⟩).property, ?_⟩
    rw [← mul_assoc, ← map_mul, hore, map_mul, mul_assoc, hsv, mul_one]

/-- `QuotRing R` is left self-injective (`FaticoniQF.injective_self`). -/
theorem injective_quotRing (h79 : P_79.{u}.left R) (h85 : P_85.left R) (h89 : P_89.right R) :
    Module.Injective (QuotRing R) (QuotRing R) := by
  let _ : Module R (QuotRing R) := Module.compHom _ (ιQ (R := R))
  obtain ⟨E, _, _, ιE, hE⟩ := exists_isInjectiveHull (R := R) R
  exact injective_self isRightQuot_ιQ (fun _ _ => rfl)
    (injective_R h79 h85 h89 isRightQuot_ιQ (fun _ _ => rfl) hE)

/-- `QuotRing R` is right Noetherian (`FaticoniQF.isNoetherianRing_op`). -/
theorem isNoetherianRing_op_quotRing (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (h89 : P_89.right R) : IsNoetherianRing (QuotRing R)ᵐᵒᵖ := by
  let _ : Module R (QuotRing R) := Module.compHom _ (ιQ (R := R))
  obtain ⟨E, _, _, ιE, hE⟩ := exists_isInjectiveHull (R := R) R
  exact isNoetherianRing_op h89 isRightQuot_ιQ (injective_quotRing h79 h85 h89)
    (eq_zero_of_forall_mul h79 h85 isRightQuot_ιQ (fun _ _ => rfl) hE)

/-- `QuotRing R` is semiprimary. -/
theorem isSemiprimaryRing_quotRing (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (h89 : P_89.right R) : IsSemiprimaryRing (QuotRing R) :=
  isSemiprimaryRing_of_injective_of_isNoetherianRing_op (isNoetherianRing_op_quotRing h79 h85 h89)
    (injective_quotRing h79 h85 h89)

/-- `QuotRing R` is left Artinian. -/
theorem isArtinianRing_quotRing (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (h89 : P_89.right R) : IsArtinianRing (QuotRing R) :=
  isArtinianRing_of_isNoetherianRing_op_of_injective (isNoetherianRing_op_quotRing h79 h85 h89)
    (injective_quotRing h79 h85 h89)

/-- `QuotRing R` is right Artinian (Hopkins–Levitzki for the semiprimary ring `Qᵐᵒᵖ`). -/
theorem isArtinianRing_op_quotRing (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (h89 : P_89.right R) : IsArtinianRing (QuotRing R)ᵐᵒᵖ := by
  have := isSemiprimaryRing_quotRing h79 h85 h89
  have : IsSemiprimaryRing (QuotRing R)ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff (R := QuotRing R)).mpr inferInstance
  have hN : IsNoetherianRing (QuotRing R)ᵐᵒᵖ := isNoetherianRing_op_quotRing h79 h85 h89
  exact (IsSemiprimaryRing.isNoetherian_iff_isArtinian (R := (QuotRing R)ᵐᵒᵖ)).mp hN

end Ore

end QF101343

end DartLean
