module

public import DartLean.Slop.Rings.R_171.Properties
public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.RingProperties.P_44.Def
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_44`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- **`PROP_000044` (IBN) fails `METAPROP_000013` (`I`-adic completions)** over noncommutative
rings.  DaRT-unrecorded.  Take `R = S × k` with `S = R_171 prm` (Bergman's ring, no IBN) and `k`
its base field: `R` has IBN (it maps onto the IBN ring `k`, `invariantBasisNumber_of_ringHom`),
and `I = ker (R ↠ S) = 0 × k` is proper and idempotent (`x = x · (0, 1)`), so the `I`-adic
completion is `R ⧸ I ≅ S`, which lacks IBN (`not_MP_13_of_surjective_ker_mul_self_eq`).
(For commutative `R` MP_13 does hold for IBN: a nonzero commutative ring has IBN.) -/
@[dart_metaproperty]
theorem not_MP_13_P_44.{u} : ¬ MP_13.{u} P_44 := by
  obtain ⟨prm⟩ := R_171.Param.nonempty.{u}
  refine not_MP_13_of_surjective_ker_mul_self_eq (R := R_171 prm × prm.k)
    (RingHom.fst _ _) Prod.fst_surjective ?_ ?_ (not_P_44_R_171 prm)
  · refine le_antisymm Ideal.mul_le_right fun x hx ↦ ?_
    have hx1 : x.1 = 0 := hx
    have : x = x * (0, 1) := Prod.ext (by simp [hx1]) (by simp)
    rw [this]
    exact Ideal.mul_mem_mul hx (by simp [RingHom.mem_ker])
  · exact invariantBasisNumber_of_ringHom (RingHom.snd (R_171 prm) prm.k)

end DartLean
