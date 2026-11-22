module

public import DartLean.Slop.RingProperties.P_53.Def
public import DartLean.Slop.Regular.ExchangeElem

@[expose] public section

namespace DartLean

/-! # `T_100231` — a weakly clean ring is an exchange ring

**Citation** (`T_100231/CITE.yaml`): J. Šter, *Weakly clean rings*, J. Algebra 401 (2014) 1–12,
Proposition 2.3(i): every weakly clean element (`a - e - u ∈ (1 - e) R a`) is an exchange
element.  The theorem is exactly the entry; no strengthening.

Proof: from `a - e - u = (1 - e) r a`, multiplying on the left by `1 - e` and by `e` gives
`(1 - e) u = (1 - e)(1 - r) a` and `e u = -e (1 - a)`.  Hence the idempotent `g := u⁻¹ (1 - e) u`
lies in `R a` and `1 - g = u⁻¹ e u` lies in `R (1 - a)`: Nicholson's left-witness criterion, so
every element is suitable and `R` is an exchange ring. -/

variable {R : Type*} [Ring R]

/-- **Šter, Prop. 2.3(i)**: a weakly clean element is suitable (an exchange element). -/
theorem isSuitableElem_of_weaklyClean {a : R} (h : P53.WeaklyClean a) :
    ExchangeElem.IsSuitableElem a := by
  obtain ⟨e, u, r, he, ⟨U, rfl⟩, ha⟩ := h
  have hU : (U : R) = a - e - (1 - e) * r * a := by rw [← ha]; abel
  have hee : e * e = e := he.eq
  -- `(1 - e) U = (1 - e)(1 - r) a`
  have h1 : (1 - e) * (U : R) = (1 - e) * (1 - r) * a := by
    have key : (1 - e) * (a - e - (1 - e) * r * a) - (1 - e) * (1 - r) * a
        = (e - e * e) * (r * a - 1) := by noncomm_ring
    rw [hee, sub_self, zero_mul, sub_eq_zero] at key
    rw [hU, key]
  -- `e U = -e (1 - a)`
  have h2 : e * (U : R) = -e * (1 - a) := by
    have key : e * (a - e - (1 - e) * r * a) - -e * (1 - a)
        = (e * e - e) * (r * a - 1) := by noncomm_ring
    rw [hee, sub_self, zero_mul, sub_eq_zero] at key
    rw [hU, key]
  refine ExchangeElem.isSuitableElem_of_left_witnesses (e := (↑U⁻¹ : R) * (1 - e) * U)
    (r := (↑U⁻¹ : R) * (1 - e) * (1 - r)) (s := (↑U⁻¹ : R) * -e) ?_ ?_ ?_
  · change (↑U⁻¹ : R) * (1 - e) * U * ((↑U⁻¹ : R) * (1 - e) * U) = ↑U⁻¹ * (1 - e) * U
    calc (↑U⁻¹ : R) * (1 - e) * U * ((↑U⁻¹ : R) * (1 - e) * U)
        = (↑U⁻¹ : R) * (1 - e) * ((U : R) * ↑U⁻¹) * (1 - e) * U := by noncomm_ring
      _ = (↑U⁻¹ : R) * ((1 - e) * (1 - e)) * U := by rw [U.mul_inv]; noncomm_ring
      _ = (↑U⁻¹ : R) * (1 - e) * U := by rw [he.one_sub.eq]
  · rw [mul_assoc _ (1 - e), h1]; noncomm_ring
  · calc 1 - (↑U⁻¹ : R) * (1 - e) * U = (↑U⁻¹ : R) * U - (↑U⁻¹ : R) * (1 - e) * U := by
          rw [U.inv_mul]
      _ = (↑U⁻¹ : R) * (e * U) := by noncomm_ring
      _ = (↑U⁻¹ : R) * -e * (1 - a) := by rw [h2]; noncomm_ring

/-- **T_100231** (Šter, Prop. 2.3(i)): *weakly clean ⟹ exchange*. -/
@[dart_ring_theorem]
theorem T_100231 : P_53 R → P_47 R := fun h =>
  ExchangeElem.isExchange_of_forall_isSuitableElem fun a => isSuitableElem_of_weaklyClean (h a)

end DartLean
