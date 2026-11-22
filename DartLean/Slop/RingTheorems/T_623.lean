module

public import DartLean.Slop.RingTheorems.T_622

@[expose] public section

universe u

namespace DartLean

/-! # `T_623` — an orthogonally finite Baer ring has DCC on annihilators

DART `LOG_000623`: *"ring is orthogonally finite AND ring is Baer ===> ring is DCC annihilator on
the left and right"* (`CITE_000732`: T. Y. Lam, *Lectures on Modules and Rings*, GTM 189,
Springer (1999), Theorem (7.55), last sentence, p. 264).  The ACC half is `LOG_000622`
(`T_622`); the left-handed proof `T_622Aux.P_90_left` is there.  The right side is the left side
for `Rᵐᵒᵖ`, as `P_39` and `P_7` are symmetric. -/

variable {R : Type u} [Ring R]

open T_622Aux in
/-- DART `LOG_000623`: *orthogonally finite ∧ Baer ⟹ DCC on left and right annihilators*. -/
@[dart_ring_theorem]
theorem T_623 : P_39 R ∧ P_7 R → P_90.left R ∧ P_90.right R := fun ⟨horth, h7⟩ =>
  ⟨P_90_left horth h7, P_90_left ((P_39.symmetric_iff R).mp horth) ((P_7.symmetric_iff R).mp h7)⟩

end DartLean
