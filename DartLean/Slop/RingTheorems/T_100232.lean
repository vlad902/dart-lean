module

public import DartLean.Slop.Distributive.DistributiveQuasiDuo
public import DartLean.Slop.RingTheorems.T_227

@[expose] public section

universe u

namespace DartLean

/-! # `T_100232` — a right distributive ring is right quasi-duo

**Citation** (`T_100232/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Proposition 3.48(1) (for a right Bezout ring: right distributive ⟺ right
quasi-duo), with the forward direction from Proposition 3.46(4)/3.47 (every distributive module
is quasi-invariant).

**Generalization.**  The entry is the iff under right Bezout.  Its ⟸ half is DaRT's `LOG_227`;
its ⟹ half needs no Bezout hypothesis at all: `T_100232` (`LOG.yaml`) is *right distributive ⟹
right quasi-duo* for every ring.  The entry's iff itself is `T_100232_iff` (`LOG_2.yaml`). -/

variable {R : Type u} [Ring R]

/-- **T_100232, generalized** (DaRT side codes `3 ⟹ 3`): right distributive ⟹ right quasi-duo. -/
@[dart_ring_theorem]
theorem T_100232 : P_104.right R → P_96.right R :=
  DistributiveQuasiDuo.P_96_left_of_P_104_left (R := Rᵐᵒᵖ)

/-- **T_100232** as stated: for a right Bezout ring, right distributive ⟺ right quasi-duo. -/
theorem T_100232_iff (hb : P_67.right R) : P_104.right R ↔ P_96.right R :=
  ⟨T_100232, fun hq => T_227 (R := Rᵐᵒᵖ) ⟨hb, hq⟩⟩

end DartLean
