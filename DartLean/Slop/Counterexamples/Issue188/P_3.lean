module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.OreExtension.OrePolyInner
public import DartLean.Slop.Radicals.SimpleRingRefutation
public import DartLean.Slop.Counterexamples.Issue188.Def

@[expose] public section

namespace DartLean

namespace Issue188

/-! # Issue #188: Cozzens' `E[t; ρ, δ]` is **not** simple (`PROP_000003`)

[dart_data issue #188](https://github.com/rschwiebert/dart_data/issues/188).  Cozzens'
construction `E[t; ρ, δ]` (Cozzens–Faith §3) is claimed to be simple.  In the realization that
construction actually produces, `x₀ ∈ E`
(`R_118.x_zero_mem_Efield`) and `δ(a) = ρ(a)x₀ − x₀a` is inner (`R_118.deltaE_eq_inner`).
Hence `t ↦ −x₀`, `a ↦ a` satisfies the defining relation `t a = ρ(a) t + δ(a)` inside `E`:

  `(−x₀)·a = −ρ(a)x₀ + (ρ(a)x₀ − x₀a)`,

so it defines a ring hom `R_118 → E` (`OrePoly.lift`) killing the nonzero element `t + x₀`.  Its
kernel is a nonzero proper two-sided ideal. -/

/-- The evaluation `E[t; ρ, δ] → E`, `t ↦ −x₀`. -/
noncomputable def R_118.evalNegX0 (prm : R_118.Param.{u}) :
    OrePoly (R_118.deltaE (k := prm.k)) →+* R_118.Coeff prm :=
  OrePoly.lift (R_118.deltaE (k := prm.k)) (RingHom.id _) (-R_118.innerElt prm) (fun a => by
    simp only [RingHom.id_apply, R_118.deltaE_eq_inner]
    noncomm_ring)

/-- **Cozzens' ring is not simple** (`PROP_000003`). -/
theorem not_P_3_R_118 (prm : R_118.Param.{u}) : ¬ P_3 (R_118 prm) := by
  have : ¬ IsSimpleRing (OrePoly (R_118.deltaE (k := prm.k))) := by
    refine not_isSimpleRing_of_ringHom (R_118.evalNegX0 prm)
      (x := OrePoly.X _ + OrePoly.C _ (R_118.innerElt prm))
      (OrePoly.X_add_C_ne_zero (R_118.deltaE_eq_inner (k := prm.k))) ?_
    rw [R_118.evalNegX0, map_add, OrePoly.lift_X, OrePoly.lift_C, RingHom.id_apply,
      neg_add_cancel]
  exact this

end Issue188

end DartLean
