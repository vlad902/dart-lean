module

public import DartLean.Slop.Injectivity.InjectivityRules
public import DartLean.RingProperties.P_64.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100429` — a Noetherian arithmetical ring is Ikeda–Nakayama

**Citation:** none (no published source identified; own proof).  The statement is exactly the entry's (both sides are given).

Proof (`InjectivityRules.P_106_left_of_arith_noetherian`): a local–global argument replaces the
entry's structure theory.  At each maximal `m` the localization is a chain ring, so say
`B_m ≤ C_m`; as `B` is finitely generated some `s ∉ m` has `s B ⊆ B ∩ C`, so `s a ∈ ann B`
whenever `a` kills `B ∩ C`.  Hence `a ∈ ann B + ann C` (`Arithmetical.le_of_forall_localization_le`).
Only finite generation of `B` is used. -/

variable {R : Type u} [Ring R]

/-- **T_100429**: arithmetical ∧ right Noetherian ⟹ right Ikeda–Nakayama. -/
@[dart_ring_theorem]
theorem T_100429 :
    P_159 R ∧ P_64.right R → P_106.right R :=
  fun ⟨hc0, hc1⟩ => by
  revert hc0 hc1
  rintro ⟨hcomm, hd⟩ h64
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing Rᵐᵒᵖ := h64
  have : IsNoetherianRing R := isNoetherianRing_of_ringEquiv _ (RingEquiv.toOpposite R).symm
  exact P_106.well_defined (RingEquiv.toOpposite R)
    (InjectivityRules.P_106_left_of_arith_noetherian hd)

/-- T_100429 on the left. -/
theorem T_100429_left : P_159 R → P_64.left R → P_106.left R := by
  rintro ⟨hcomm, hd⟩ h64
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := h64
  exact InjectivityRules.P_106_left_of_arith_noetherian hd

end DartLean
