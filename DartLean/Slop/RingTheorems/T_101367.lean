module

public import DartLean.Slop.Socle.TopSimpleSocleHelpers
public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.Injectivity.FIInjectiveAbelianUGP
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_105.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101367` — top simple ∧ left uniform ∧ nonzero left socle ⟹ right UGP

No published source is known.  The closest result is in
W. K. Nicholson, *Annihilator-stability and unique generation*, J. Pure Appl. Algebra 221 (2017),
Thm. 28, which is about pseudo-morphic rings.

**Proof.** Let `S = Soc(_R R) ≠ 0`, a two-sided ideal.

1. `R` is left uniform, so every nonzero left ideal is essential and contains `S`; in particular
   `S ⊆ Rb` for every `b ≠ 0`.
2. `R` is top simple, so the right annihilator `r(S)` lies in `J(R)`
   (`TopSimpleSocle.ker_ρ_le_jacobson`).
3. Hence for `b ≠ 0`, `r(b) ⊆ r(Rb) ⊆ r(S) ⊆ J(R)`.
4. If `aR = bR` with `b ≠ 0`, write `a = b v`, `b = a w`. Then `1 - v w ∈ r(b) ⊆ J(R)` and
   `1 - w v ∈ r(a) ⊆ J(R)`, so `v w` and `w v` are units, and `v` is a unit with `a = b v`.
   If `b = 0` then `a = 0 = b · 1`.

The same-side conclusion (UGP on the left) fails (R_101556), and essentiality of the socle is
needed (Kasch (L) ∧ simple socle (L) does not suffice).
-/

variable {R : Type u} [Ring R]

namespace T_101367_aux

/-- In a top simple, left uniform ring with nonzero left socle, the right annihilator of every
nonzero element lies in `J(R)`. -/
theorem mem_jacobson_of_mul_eq_zero (h29 : P_29 R) (h105 : P_105.left R) (h100 : P_100.left R)
    {b y : R} (hb : b ≠ 0) (hby : b * y = 0) : y ∈ Ring.jacobson R := by
  have hS : Ring.socle R ≠ ⊥ := h100
  refine TopSimpleSocle.ker_ρ_le_jacobson h29 hS (TopSimpleSocle.mem_ker_ρ.mpr fun s hs => ?_)
  have hspan : Ideal.span {b} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hess : IsEssential (Ideal.span {b}) := fun K hK => h105.2 _ _ hspan hK
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (socle_le_of_isEssential hess hs)
  rw [mul_assoc, hby, mul_zero]

/-- `v w` and `w v` both units ⟹ `v` is a unit. -/
theorem isUnit_of_isUnit_mul_of_isUnit_mul {v w : R} (h1 : IsUnit (v * w)) (h2 : IsUnit (w * v)) :
    IsUnit v := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  -- right inverse `w p⁻¹`, left inverse `q⁻¹ w`
  have hr : v * (w * ↑p⁻¹) = 1 := by rw [← mul_assoc, ← hp, Units.mul_inv]
  have hl : (↑q⁻¹ * w) * v = 1 := by rw [mul_assoc, ← hq, Units.inv_mul]
  have heq : ↑q⁻¹ * w = w * ↑p⁻¹ := left_inv_eq_right_inv hl hr
  exact ⟨⟨v, w * ↑p⁻¹, hr, heq ▸ hl⟩, rfl⟩

end T_101367_aux

open T_101367_aux in
/-- **T_101367** (`0:29 ∧ 2:105 ∧ 2:100 ⟹ 3:157`): *top simple ∧ uniform (L) ∧ nonzero socle (L)
⟹ UGP ring (R)*. -/
@[dart_ring_theorem]
theorem T_101367 : P_29 R ∧ P_105.left R ∧ P_100.left R → P_157.right R := by
  rintro ⟨h29, h105, h100⟩
  refine FIAbelianUGP.exists_of_rightIdeal_eq fun a b ⟨v, hv⟩ ⟨w, hw⟩ => ?_
  by_cases hb : b = 0
  · subst hb
    exact ⟨1, isUnit_one, by simpa using hv⟩
  have ha : a ≠ 0 := by rintro rfl; exact hb (by simpa using hw)
  have h1 : 1 - v * w ∈ Ring.jacobson R :=
    mem_jacobson_of_mul_eq_zero h29 h105 h100 hb (by
      rw [mul_sub, mul_one, ← mul_assoc, ← hv, ← hw, sub_self])
  have h2 : 1 - w * v ∈ Ring.jacobson R :=
    mem_jacobson_of_mul_eq_zero h29 h105 h100 ha (by
      rw [mul_sub, mul_one, ← mul_assoc, ← hw, ← hv, sub_self])
  have u1 : IsUnit (v * w) := by
    simpa using isUnit_one_sub_of_mem_jacobson h1
  have u2 : IsUnit (w * v) := by
    simpa using isUnit_one_sub_of_mem_jacobson h2
  exact ⟨v, isUnit_of_isUnit_mul_of_isUnit_mul u1 u2, hv⟩

end DartLean
