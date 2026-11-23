module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_128.Def
public import DartLean.Slop.RingProperties.P_137.Def
public import DartLean.Slop.Rings.R_128.NotJapanese
public import DartLean.RingProperties.P_8.Def

@[expose] public section

/-! # `R_128`: ring-property facts

Proofs of `P_m` facts about `R_128` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000128 × PROP_000137` (N-1): **lacks**

Reid's Theorem (iv) (Miles Reid, *Akizuki's counterexample*, arXiv:alg-geom/9503017): the
integral closure of `C_M` in its fraction field is not a finite `C_M`-module
(`R_128.not_module_finite_integralClosure`). -/

/-- **`RING_000128` is not N-1.** -/
@[dart_ring_property]
theorem not_P_137_R_128 (prm : R_128.Param) : ¬ P_137 (R_128 prm) := by
  rintro ⟨hcomm, hdom, hfin⟩
  exact R_128.not_module_finite_integralClosure (prm := prm) hfin

end

end DartLean
