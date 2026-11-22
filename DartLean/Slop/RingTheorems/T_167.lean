module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_2.Def
public import DartLean.RingTheorems.T_301

public import Mathlib.RingTheory.LittleWedderburn

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Domain ∧ finite ⟹ commutative ∧ division ring: Wedderburn's little theorem
(`Finite.isDomain_to_isField`, `Mathlib.RingTheory.LittleWedderburn`) gives `IsField R`, which is
exactly `P_54 R`; `T_301` already splits that into `P_1 R ∧ P_2 R`. -/
@[dart_ring_theorem]
theorem T_167 : P_8 R ∧ P_43 R → P_1 R ∧ P_2 R := by
  dsimp [P_8, P_43, P_1, P_2]
  rintro ⟨hdom, hfin⟩
  exact T_301.mp (Finite.isDomain_to_isField R)

end DartLean
