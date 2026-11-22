module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_128.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000338`: commutative + semiprimitive ⟹ rad-nil.

`P_6` says `J(R) = ⊥`; `P_128` says the underlying set of `J(R)` is exactly the set of nilpotent
elements.  For a commutative ring `nilradical R ≤ Ring.jacobson R`
(`nilradical_le_jacobson`), so `J(R) = ⊥` forces every nilpotent element to be `0`, and
conversely `0` is nilpotent — giving the set equality with no extra hypotheses. -/
theorem T_338_aux {R : Type*} [CommRing R] (hj : Ring.jacobson R = ⊥) :
    (Ring.jacobson R : Set R) = {x : R | IsNilpotent x} := by
  have h1 : ∀ x : R, x ∈ Ring.jacobson R ↔ IsNilpotent x := by
    intro x
    refine ⟨fun hx ↦ ?_, fun hx ↦ nilradical_le_jacobson R (mem_nilradical.mpr hx)⟩
    rw [hj, Ideal.mem_bot] at hx
    exact hx ▸ IsNilpotent.zero
  ext x
  simpa using h1 x

@[dart_ring_theorem]
theorem T_338 : P_1 R ∧ P_6 R → P_128 R := by
  dsimp [P_1, P_6, P_128]
  rintro ⟨hcomm, hj⟩
  exact ⟨hcomm, @T_338_aux R (@IsMulCommutative.instCommRing R _ hcomm) hj⟩

end DartLean
