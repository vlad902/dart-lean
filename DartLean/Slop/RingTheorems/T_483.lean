module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Ring

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000483`: *"ring is domain `<==>` has Zero divisors $\{0\}$."* -/
@[dart_ring_theorem]
theorem T_483 : P_8 R ↔ zeroDivisors R = {0} := by
  have key : (∀ x : R, x ∈ nonZeroDivisors R ↔ x ≠ 0) ↔ zeroDivisors R = {0} := by
    simp only [zeroDivisors, Set.ext_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact forall_congr' fun x => (not_iff_not.symm.trans (by rw [not_not])).symm
  constructor
  · intro h
    have : IsDomain R := h
    rw [← key]
    exact fun x => mem_nonZeroDivisors_iff_ne_zero
  · intro h
    rw [← key] at h
    change IsDomain R
    rw [isDomain_iff_noZeroDivisors_and_nontrivial]
    constructor
    · constructor
      intro a b hab
      by_contra hcon
      push Not at hcon
      obtain ⟨ha, hb⟩ := hcon
      exact hb (((h a).mpr ha).1 b hab)
    · by_contra hnt
      rw [not_nontrivial_iff_subsingleton] at hnt
      have h0 : (0 : R) ∈ nonZeroDivisors R :=
        ⟨fun y _ => Subsingleton.elim y 0, fun y _ => Subsingleton.elim y 0⟩
      exact (h 0).mp h0 rfl

end DartLean
