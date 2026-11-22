module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Excellence.ExcellenceRulesBasic

@[expose] public section

universe u

namespace DartLean

open ExcellenceRulesBasic

/-- **T_100387** (not a DaRT `LOG` id; the proposed row is `T_100387/LOG.yaml`): *"ring is
commutative AND ring is hereditary on the left `===>` ring is J-1."*

No published source (`citation: []`).  Every ideal of `R_p` is projective
(`hereditary_localization`: an ideal of `R_p` is the localization of its contraction, and
projectivity base-changes).  A commutative local ring with all ideals projective is a domain
(`isDomain_of_isLocalRing_of_hereditary`) whose ideals are principal
(`isPrincipal_of_isLocalRing_of_hereditary`: the dual basis of a nonzero projective ideal has
trace `1`, so one coordinate is a unit).  So `R_p` is a local PID, i.e. a field or a DVR, a
regular local ring, and the regular locus is all of `Spec R`.

The entry's sketch cites Kaplansky's theorem (projective over local ⟹ free); the proof here
avoids it.  Statement identical to the entry. -/
@[dart_ring_theorem]
theorem T_100387 {R : Type u} [Ring R] (h : P_1 R ∧ P_70.left R) : P_141 R := by
  obtain ⟨hc, hher⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc', isOpen_regularLocus_of_hereditary R hher⟩

end DartLean
