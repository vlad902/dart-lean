module

public import DartLean.Slop.RingTheorems.T_101063
public import DartLean.Slop.RingTheorems.T_100376

@[expose] public section

universe u

namespace DartLean

/-! # `T_101064` — left V ∧ right FPF ∧ orthogonally finite ⟹ semisimple

**Citation.**  None: this project's own proof (see `T_101063` for the search).

**Proof.**  `R` is semiprime (a left V ring has `J(R) = 0`, `T_233`), so semiprime + right FPF +
orthogonally finite makes it Goldie on both sides (`T_100376`, Faith–Page 3.4(1)/3.16B).  The
boundedness step runs on the FPF side: for regular `a`, the largest two-sided ideal
`{x | Rx ⊆ aR}` inside `aR` contains a regular element (`T101063.exists_reg_core` applied to
`Rᵐᵒᵖ`).  Villamayor's lemma for the left V ring (`T101063.eq_top_of_vRing`) makes that ideal all
of `R`, so `ab = 1`, and `a (ba - 1) = 0` gives `ba = 1` (`T101063.isUnit_of_right`).  Every regular
element is a unit, so the semiprime left Goldie ring `R` is semisimple.  The mirror (right V, left FPF) is `T_101064_right`.
-/

variable {R : Type u} [Ring R]

/-- **T_101064** (`2:75 ∧ 3:79 ∧ 0:39 ⟹ 0:5`): *left V ring ∧ right FPF ∧ orthogonally finite ⟹
semisimple.* -/
@[dart_ring_theorem]
theorem T_101064 : P_75.{u}.left R ∧ P_79.{u}.right R ∧ P_39 R → P_5 R := by
  rintro ⟨hV, h79, h39⟩
  have hsemi : P_11 R :=
    Goldie.semiprime_of_jacobson_eq_bot (T_233Aux.T_233_jacobson_eq_bot_of_vRing hV)
  have hsemi' : P_11 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_11).1 hsemi
  obtain ⟨hGl, hGr⟩ := T_100376 ⟨h79, hsemi, h39⟩
  have hGr' : P_86.left Rᵐᵒᵖ := (RingProperty.right_iff_left_op R).1 hGr
  have hns := Goldie.isLeftNonsingular_of_semiprime hsemi hGl.2
  have hns' := Goldie.isLeftNonsingular_of_semiprime hsemi' hGr'.2
  exact Goldie.isSemisimpleRing_of_forall_isUnit hsemi hns hGl.1 fun a ha =>
    T101063.isUnit_of_right hV hsemi' hns' hGr'.1 h79 ha

/-- **T_101064, mirror** (`3:75 ∧ 2:79 ∧ 0:39 ⟹ 0:5`). -/
theorem T_101064_right : P_75.{u}.right R ∧ P_79.{u}.left R ∧ P_39 R → P_5 R := by
  rintro ⟨hV, h79, h39⟩
  have h := T_101064 (R := Rᵐᵒᵖ) ⟨(RingProperty.right_iff_left_op R).1 hV,
    (RingProperty.left_iff_right_op R).1 h79, (SymmetricRingProperty.symmetric_iff' R P_39).1 h39⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_5).2 h

end DartLean
