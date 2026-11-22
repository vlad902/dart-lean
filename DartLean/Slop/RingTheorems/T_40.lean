module

public import DartLean.Slop.RingProperties.P_12.Def
public import DartLean.RingProperties.P_84.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000040`: "ring is strongly regular ⟹ ring is duo on the left and right".

`P_12` is strong regularity, formalized as von Neumann regularity (`∀ a, ∃ x, a = a * x * a`)
together with `IsReduced R`; `P_84` is the duo condition, formalized left-handed as "every (left)
ideal is two-sided".

Proof: given `a ∈ I` and `b : R`, pick `x` with `a = a * x * a`. Then `f := x * a` is idempotent
(`f * f = x * (a * x * a) = x * a = f`), hence central since `R` is reduced. Centrality gives
`f * a = a * f = a * x * a = a`, so
`a * b = (f * a) * b = f * (a * b) = (a * b) * f = (a * b * x) * a`,
which lies in `I` because `I` is a left ideal containing `a`. -/
@[dart_ring_theorem]
theorem T_40 : P_12 R → P_84.left R ∧ P_84.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_12, P_84]
  rintro ⟨hreg, hred⟩ I
  constructor
  intro a b ha
  obtain ⟨x, hx⟩ := hreg a
  have hf : (x * a) * (x * a) = x * a := by
    calc (x * a) * (x * a) = x * (a * x * a) := by simp only [mul_assoc]
      _ = x * a := by rw [← hx]
  have hfc := IsIdempotentElem.mul_comm_of_isReduced (R := R) hf
  have hfa : (x * a) * a = a := by
    rw [hfc a, ← mul_assoc, ← hx]
  have step : a * b = (a * b * x) * a := by
    calc a * b = ((x * a) * a) * b := by rw [hfa]
      _ = (x * a) * (a * b) := by rw [mul_assoc]
      _ = (a * b) * (x * a) := hfc (a * b)
      _ = (a * b * x) * a := by rw [← mul_assoc]
  rw [step]
  exact I.mul_mem_left _ ha

end DartLean
