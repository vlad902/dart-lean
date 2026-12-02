module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Duo.DuoINAnn
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

namespace DartLean

/-! # A left Bézout right uniform ring is left Ikeda–Nakayama

Right uniformity makes the elements with nonzero right annihilators into a two-sided
ideal. The complement satisfies a left Ore equation, by the calculation in Marks
and Mazurek, *On Annelidan, Distributive, and Bézout Rings*, Theorem 4.6 (opposite-ring
version). Applying this equation to coefficients of a common generator proves that the
right annihilator of an intersection is the union of the two right annihilators.
No published source for the resulting Ikeda–Nakayama rule is known.
-/

open MulOpposite

variable {R : Type*} [Ring R]

private theorem pairGenerator [IsBezout R] (a b : R) :
    ∃ c α β x y : R, α * c = a ∧ β * c = b ∧ x * a + y * b = c := by
  classical
  obtain ⟨c, hc⟩ := (IsBezout.isPrincipal_of_FG
    (Ideal.span ({a, b} : Set R)) ⟨{a, b}, by simp⟩).principal
  change Ideal.span ({a, b} : Set R) = Ideal.span {c} at hc
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.mp
    (hc ▸ Ideal.subset_span (by simp) : a ∈ Ideal.span {c})
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp
    (hc ▸ Ideal.subset_span (by simp) : b ∈ Ideal.span {c})
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp
    (hc ▸ Ideal.mem_span_singleton_self c : c ∈ Ideal.span {a, b})
  exact ⟨c, α, β, x, y, hα, hβ, hxy⟩

private theorem leftOreEquation [Nontrivial R] [IsBezout R]
    (hU : ∀ I J : Ideal Rᵐᵒᵖ, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥)
    (a : R) {s : R} (hs : s ∉ DuoIN.zd hU) :
    ∃ u v : R, u ∉ DuoIN.zd hU ∧ u * a = v * s := by
  let P := DuoIN.zd hU
  obtain ⟨c, α, σ, x, y, hα, hσ, hc⟩ := pairGenerator a s
  have hσ' : σ ∉ P := fun h => hs (hσ ▸ DuoIN.zd_mul_mem_right h c)
  by_cases hx : x ∈ P
  · refine ⟨1 - α * x, α * y, ?_, ?_⟩
    · intro h
      have h1 : (1 : R) ∈ P := by simpa using P.add_mem h (P.mul_mem_left α hx)
      exact hs (by simpa using P.mul_mem_left s h1)
    · calc
        (1 - α * x) * a = α * c - (α * x) * a := by rw [sub_mul, one_mul, hα]
        _ = (α * y) * s := by rw [← hc, mul_add, ← mul_assoc, ← mul_assoc, add_sub_cancel_left]
  · refine ⟨σ * x, 1 - σ * y, ?_, ?_⟩
    · intro h
      obtain ⟨z, hz, hzx⟩ := DuoIN.mem_zd.mp h
      exact hz (DuoIN.zd_regL hx z
        (DuoIN.zd_regL hσ' (x * z) (by rwa [← mul_assoc])))
    · calc
        (σ * x) * a = σ * c - (σ * y) * s := by rw [← hc, mul_add, ← mul_assoc, ← mul_assoc, add_sub_cancel_right]
        _ = (1 - σ * y) * s := by rw [hσ, sub_mul, one_mul]

/-- A left Bézout ring with a uniform right regular module is left Ikeda–Nakayama. -/
@[dart_ring_theorem]
theorem T_101699 : P_67.left R ∧ P_105.right R → P_106.left R := by
  rintro ⟨bezout, uniform⟩
  have : IsBezout R := bezout
  have : Nontrivial Rᵐᵒᵖ := uniform.1
  have : Nontrivial R := (opEquiv : R ≃ Rᵐᵒᵖ).nontrivial
  let P := DuoIN.zd uniform.2
  intro I J w
  constructor
  · intro hw
    have common_multiple {a b : R} (ha : a ∈ I) (hb : b ∈ J)
        (haw : a * w ≠ 0) (hbw : b * w ≠ 0) : False := by
      obtain ⟨c, α, β, x, y, hα, hβ, hc⟩ := pairGenerator a b
      by_cases hαP : α ∈ P
      · have hβP : β ∉ P := by
          intro hβP
          have hdiff : 1 - (x * α + y * β) ∉ P := by
            intro hp
            have h1 : (1 : R) ∈ P := by
              simpa using P.add_mem hp (P.add_mem (P.mul_mem_left x hαP) (P.mul_mem_left y hβP))
            obtain ⟨z, hz, h1z⟩ := DuoIN.mem_zd.mp h1
            exact hz (by simpa using h1z)
          have hc0 : c = 0 := DuoIN.zd_regL hdiff c (by
            rw [sub_mul, one_mul, add_mul, mul_assoc, mul_assoc, hα, hβ, hc, sub_self])
          exact haw (by rw [← hα, hc0, mul_zero, zero_mul])
        obtain ⟨u, v, hu, huv⟩ := leftOreEquation uniform.2 α hβP
        have he : u * a = v * b := by rw [← hα, ← hβ, ← mul_assoc, ← mul_assoc, huv]
        have hmem : u * a ∈ I ⊓ J := ⟨I.mul_mem_left u ha, he ▸ J.mul_mem_left v hb⟩
        exact haw (DuoIN.zd_regL hu _ (by rw [← mul_assoc]; exact hw _ hmem))
      · obtain ⟨u, v, hu, huv⟩ := leftOreEquation uniform.2 β hαP
        have he : u * b = v * a := by rw [← hα, ← hβ, ← mul_assoc, ← mul_assoc, huv]
        have hmem : u * b ∈ I ⊓ J := ⟨he ▸ I.mul_mem_left v ha, J.mul_mem_left u hb⟩
        exact hbw (DuoIN.zd_regL hu _ (by rw [← mul_assoc]; exact hw _ hmem))
    by_cases hI : ∀ a ∈ I, a * w = 0
    · exact ⟨w, 0, hI, fun _ _ => mul_zero _, (add_zero _).symm⟩
    · push Not at hI
      obtain ⟨a, ha, haw⟩ := hI
      refine ⟨0, w, fun _ _ => mul_zero _, fun b hb => ?_, (zero_add _).symm⟩
      by_contra hbw
      exact common_multiple ha hb haw hbw
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

/-- A right Bézout ring with a uniform left regular module is right Ikeda–Nakayama. -/
theorem T_101699_mirror : P_67.right R ∧ P_105.left R → P_106.right R :=
  fun ⟨h67, h105⟩ => T_101699 (R := Rᵐᵒᵖ)
    ⟨h67, (RingProperty.left_iff_right_op (P := P_105) R).mp h105⟩

end DartLean
