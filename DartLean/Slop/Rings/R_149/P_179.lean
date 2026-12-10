module

public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.Rings.R_149.Subsets

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000149 = k[[x, y]]/(x², xy)` is mininjective (`PROP_000179`)

The unique minimal ideal is `(x) = ker φ₀`, where `φ₀ : R_149 → k[[y]]` sets `x := 0`
(`socle_le_span_x_149`, `isAtom_span_x_149`).  If `Ra` is minimal and `l(a) ⊆ l(b)`, then since
`y·x = 0` we get `y·a = 0`, so `y·b = 0`; applying `φ₀` gives `Y · φ₀ b = 0` in the domain
`k[[y]]`, so `φ₀ b = 0`, i.e. `b ∈ (x) = Ra`.  Conclude by Nicholson–Yousif Lemma 2.1
(`P_179_left_iff_elementwise`). -/

namespace R_149

theorem P_179_left_aux (prm : R_149.Param.{u}) : P_179.left (R_149 prm) := by
  rw [P_179_left_iff_elementwise]
  intro a ha b hb
  have hle : Ideal.span {a} ≤ Ideal.span {x_149 prm} := by
    exact (le_sSup (s := {p : Ideal (R_149 prm) | IsAtom p}) ha).trans
      (by rw [← socle_eq_sSup_atoms]; exact socle_le_span_x_149 prm)
  have hspan : Ideal.span {a} = Ideal.span {x_149 prm} :=
    ((isAtom_span_x_149 prm).le_iff.1 hle).resolve_left ha.1
  have haX : a ∈ Ideal.span {x_149 prm} := hspan ▸ Ideal.mem_span_singleton_self a
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 haX
  have hya : y_149 prm * a = 0 := by
    rw [← hs, mul_comm s, ← mul_assoc, mul_comm (y_149 prm), x_mul_y, zero_mul]
  have hyb : y_149 prm * b = 0 := hb _ hya
  have hpb : φ₀ prm b = 0 := by
    have h := congrArg (φ₀ prm) hyb
    rw [map_mul, φ₀_y, map_zero] at h
    exact (mul_eq_zero.1 h).resolve_left PowerSeries.X_ne_zero
  have hbX : b ∈ Ideal.span {a} := by
    rw [hspan, ← ker_φ₀]; exact hpb
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hbX
  exact ⟨c, by rw [← hc, mul_comm]⟩

end R_149

/-- `R_149` is left mininjective. -/
@[dart_ring_property]
theorem P_179_left_R_149 (prm : R_149.Param.{u}) : P_179.left (R_149 prm) :=
  R_149.P_179_left_aux prm

/-- `R_149` is right mininjective (it is commutative). -/
@[dart_ring_property]
theorem P_179_right_R_149 (prm : R_149.Param.{u}) : P_179.right (R_149 prm) :=
  RingProperty.right_of_isMulCommutative inferInstance (R_149.P_179_left_aux prm)

end DartLean
