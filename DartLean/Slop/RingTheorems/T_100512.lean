module

public import DartLean.RingProperties.P_152.Def
public import DartLean.Slop.RingTheorems.T_100509

@[expose] public section

universe u

namespace DartLean

/-! # `T_100512` — a Boolean ring is not an algebraically closed field

**No citation.**  In a Boolean field `x (x - 1) = 0` forces `x ∈ {0, 1}`, so the field is `𝔽₂`,
which is finite and hence not algebraically closed (`T_100509`).  No pinpoint textbook location
was found.

**Strengthening.** The conclusion cannot be upgraded to "not quadratically closed": DaRT's
`PROP_000057` ("every element is a square") holds in `𝔽₂`.  "Boolean ⟹ not a
characteristic-0 field" is already derivable in DaRT. -/

variable {R : Type u} [Ring R]

/-- A Boolean field is finite (it is `𝔽₂`). -/
theorem finite_of_P_152_of_isField (h : P_152 R) (hf : IsField R) : Finite R := by
  let := hf.toField
  refine Finite.of_surjective (fun b : Bool => if b then (1 : R) else 0) fun x => ?_
  have hx : x * (x - 1) = 0 := by rw [mul_sub, mul_one, (h x).eq, sub_self]
  rcases mul_eq_zero.mp hx with h0 | h1
  · exact ⟨false, by simp [h0]⟩
  · exact ⟨true, by simp [(sub_eq_zero.mp h1)]⟩

/-- **T_100512** (DaRT side codes `0 ⟹ 0`): a Boolean ring is not an algebraically closed field. -/
@[dart_ring_theorem]
theorem T_100512 (h : P_152 R) : ¬ P_55 R := fun h55 =>
  not_P_55_of_P_43 (finite_of_P_152_of_isField h h55.1) h55

end DartLean
