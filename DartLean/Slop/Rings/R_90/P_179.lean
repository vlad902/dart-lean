module

public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.Rings.R_90.Elements

@[expose] public section

namespace DartLean

/-! # `RING_000090 = ℚ[x, y]/(x², xy)` is mininjective (`PROP_000179`)

The unique minimal ideal is `(x) = ker toPoly_90` (`isAtom_le_span_x_90`).  Let `Ra = (x)` be
minimal and let `l(a) ⊆ l(b)`.  Since `y·x = 0`, `y ∈ l(a)`, so `y·b = 0`; applying `toPoly_90`
gives `X · toPoly_90 b = 0` in the domain `ℚ[y]`, so `toPoly_90 b = 0`, i.e. `b ∈ (x) = Ra`.
By Nicholson–Yousif Lemma 2.1 (`P_179_left_iff_elementwise`) this is mininjectivity. -/

namespace R_90

theorem P_179_left_aux : P_179.left R_90 := by
  rw [P_179_left_iff_elementwise]
  intro a ha b hb
  have hspan : Ideal.span {a} = Ideal.span {x_90} :=
    (isAtom_span_x_90.le_iff.1 (isAtom_le_span_x_90 ha)).resolve_left ha.1
  have haX : a ∈ Ideal.span {x_90} := hspan ▸ Ideal.mem_span_singleton_self a
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 haX
  have hya : y_90 * a = 0 := by
    rw [← hs, mul_comm s, ← mul_assoc, mul_comm y_90, x_90_mul_y_90, zero_mul]
  have hyb : y_90 * b = 0 := hb y_90 hya
  have hpb : toPoly_90 b = 0 := by
    have h := congrArg toPoly_90 hyb
    rw [map_mul, toPoly_90_y_90, map_zero] at h
    exact (mul_eq_zero.1 h).resolve_left Polynomial.X_ne_zero
  have hbX : b ∈ Ideal.span {a} := hspan ▸ mem_span_x_90_iff.2 hpb
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hbX
  exact ⟨c, by rw [← hc, mul_comm]⟩

end R_90

/-- `R_90` is left mininjective. -/
@[dart_ring_property]
theorem P_179_left_R_90 : P_179.left R_90 := R_90.P_179_left_aux

/-- `R_90` is right mininjective (it is commutative). -/
@[dart_ring_property]
theorem P_179_right_R_90 : P_179.right R_90 :=
  RingProperty.right_of_isMulCommutative inferInstance R_90.P_179_left_aux

end DartLean
