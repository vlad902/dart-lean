module

public import DartLean.Slop.Distributive.DistributiveQuasiDuo
public import DartLean.Slop.RingTheorems.T_227

@[expose] public section

universe u

namespace DartLean

/-! # `T_100282` — right Bezout + left quasi-duo ⟹ right distributive and right quasi-duo

**Citation** (`T_100282/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Proposition 3.48(2).  Statement as in the entry (no strengthening).

Proof (left-handed core `DistributiveQuasiDuo.P_96_left_of_P_67_left_of_P_96_right`): if a
maximal left ideal `M` were not two-sided, `1 = m + a x r` with `m, x ∈ M`; Bezout makes
`Rm + Rx = Rc`, so `1 ∈ RcR`; by Dedekind finiteness of right quasi-duo rings `cR` is proper,
inside a maximal right ideal, which is two-sided — contradiction.  Then `LOG_227` gives
distributivity. -/

variable {R : Type u} [Ring R]

/-- **T_100282** (DaRT side codes `3, 2 ⟹ 3, 3`). -/
@[dart_ring_theorem]
theorem T_100282 : P_67.right R ∧ P_96.left R → P_104.right R ∧ P_96.right R := by
  rintro ⟨hb, hq⟩
  have hq' : P_96.right R := DistributiveQuasiDuo.P_96_left_of_P_67_left_of_P_96_right
    (R := Rᵐᵒᵖ) hb ((RingProperty.left_iff_right_op R).mp hq)
  exact ⟨T_227 (R := Rᵐᵒᵖ) ⟨hb, hq'⟩, hq'⟩

end DartLean
