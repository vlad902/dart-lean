module

public import DartLean.Slop.Rings.R_40.Def
public import DartLean.Slop.Rings.R_54.Properties
public import DartLean.Slop.RingTheorems.T_475
public import DartLean.Slop.Matrix.MatrixChainPInjective

@[expose] public section

/-! # `RING_000040 = M₂(R_54)` is principally injective (`PROP_000095`, both sides)

`R_54` is a commutative chain ring (`R_54.chain`), so divisibility is total, and it is
P-injective (`T_475_mirror` from the dual-ring property `P_91_right_R_54`).  For such rings
`M₂(R)` is P-injective on both sides (`MatrixChainPInj.P_95_left_matrix`,
`MatrixChainPInj.P_95_right_matrix`): every `2 × 2` matrix is `U · diag · V`, and the
double-annihilator identity `r(l(A)) = A·M₂(R)` holds entrywise for diagonal `A`.

(P-injectivity is not Morita invariant in general: `RING_000026 = M₂(R_110)` is a matrix ring over
a P-injective ring that is not P-injective.) -/

namespace DartLean

/-- Divisibility in the chain ring `R_54` is total. -/
theorem R_54.dvd_total (a b : R_54) : a ∣ b ∨ b ∣ a := by
  rcases R_54.chain (Ideal.span {a}) (Ideal.span {b}) with h | h
  · exact Or.inr (Ideal.span_singleton_le_span_singleton.mp h)
  · exact Or.inl (Ideal.span_singleton_le_span_singleton.mp h)

/-- `R_54` is P-injective: `l(a) ⊆ l(b)` implies `a ∣ b`. -/
theorem R_54.dvd_of_ann (a b : R_54) (h : ∀ x, x * a = 0 → x * b = 0) : a ∣ b := by
  obtain ⟨c, hc⟩ := (P_95_iff R_54).mp (T_475_mirror P_91_right_R_54) a b h
  exact ⟨c, hc⟩

/-- **`PROP_000095` (principally injective) holds on the left for `RING_000040`.** -/
@[dart_ring_property]
theorem P_95_left_R_40 : P_95.left R_40 :=
  MatrixChainPInj.P_95_left_matrix R_54.dvd_total R_54.dvd_of_ann

/-- **`PROP_000095` (principally injective) holds on the right for `RING_000040`.** -/
@[dart_ring_property]
theorem P_95_right_R_40 : P_95.right R_40 :=
  MatrixChainPInj.P_95_right_matrix R_54.dvd_total R_54.dvd_of_ann

end DartLean
