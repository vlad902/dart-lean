module

public import DartLean.Slop.FPF.NISemilocalFPF.Geometry
public import DartLean.Slop.FPF.NISemilocalFPF.Trace
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.Socle.VRingRightNonsingularHelpers
public import TauCeti.RingTheory.Jacobson.MulOpposite

@[expose] public section

/-! # T_102290 — NI semipotent right quasi-duo left FPF rings are 2-primal

Semipotence puts the left singular ideal in the Jacobson radical. A single
trace test then suffices for the growth graph: any maximal right ideal
containing the extendible multipliers and the singular ideal would be
two-sided and contain all trace coefficients. Thus an extendible multiplier
can be chosen to be a unit, giving the forbidden nilpotent multiplier.
-/

namespace DartLean

open MulOpposite NISemilocalFPF

universe u

variable {R : Type u} [Ring R]

private theorem singular_le_jacobson (h48 : P_48 R) :
    (singularIdeal R).asIdeal ≤ Ring.jacobson R := by
  by_contra h
  obtain ⟨e, he, heid, hne⟩ := h48 _ h
  exact hne (VRingRightNonsingular.eq_zero_of_isIdempotentElem_of_isEssential heid
    (mem_singularIdeal.mp (TwoSidedIdeal.mem_asIdeal.mp he)))

private theorem exists_sub_mem_QSet_of_rightQuasiDuo (h79 : P_79.left R) (h96 : P_96.right R)
    {U : Submodule R R} (G : U →ₗ[R] R) (D : TwoSidedIdeal R)
    (hD : ∀ {u v : R}, (∀ x : U, (x : R) * u = G x * v) → u ∈ D) :
    ∃ d ∈ D, 1 - d ∈ QSet U G := by
  apply exists_sub_mem_QSet_of_sup_eq_top G D
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨n, w, hrel, hgen⟩ := exists_trace h79 U G (fun _ : PUnit.{u + 1} => 1)
  have hw (i : Fin n) (o : Option PUnit.{u + 1}) : op (w (i, o)) ∈ M := by
    cases o with
    | none =>
      apply hle ((show qIdeal G ≤ qIdeal G ⊔ D.op.asIdeal from le_sup_left) ?_)
      exact ⟨w (i, some PUnit.unit), fun x => by simpa using hrel i x PUnit.unit⟩
    | some j =>
      apply hle ((show D.op.asIdeal ≤ qIdeal G ⊔ D.op.asIdeal from le_sup_right) ?_)
      exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.mem_op_iff.mpr
        (hD fun x => by simpa using hrel i x j))
  let C : Ideal R :=
    { carrier := {x | op x ∈ M}
      zero_mem' := M.zero_mem
      add_mem' := M.add_mem
      smul_mem' := fun r {_} hx => h96 M hM _ hx (op r) }
  have h1 : (1 : R) ∈ C :=
    Submodule.span_le.mpr (by rintro _ ⟨⟨i, o⟩, rfl⟩; exact hw i o) hgen
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1)

/-- A semipotent, right quasi-duo NI ring that is left FPF is 2-primal. -/
@[dart_ring_theorem]
theorem T_102290 : P_33 R ∧ P_79.left R ∧ P_48 R ∧ P_96.right R → P_34 R := by
  rintro ⟨h33, h79, h48, h96⟩
  apply NITwoPrimal.P_34_of_P_33 h33
  intro P hP x hx
  by_contra hxP
  obtain ⟨a, ha, hat⟩ : ∃ a : R, IsNilpotent a ∧ a * x ∉ P := by
    by_contra! h
    exact (hP.2 x x (fun r => h _ (h33.2.2 x r hx))).elim hxP hxP
  obtain ⟨_, F, hZ, hforbid⟩ := exists_growth_graph h33 h79 hP hx hat
  obtain ⟨z, hz, hq⟩ := exists_sub_mem_QSet_of_rightQuasiDuo h79 h96 F (singularIdeal R)
    (fun h => hZ (r := 1) (fun y => by simpa using h y))
  obtain ⟨u, hu⟩ := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson
    (singular_le_jacobson h48 (TwoSidedIdeal.mem_asIdeal.mpr hz))
  have h1 : 1 ∈ QSet _ F := by
    have := QSet.mul_right hq (↑u⁻¹ : R)
    rwa [← hu, Units.mul_inv] at this
  obtain ⟨p, hp⟩ := h1
  apply hforbid (B := p * a) (h33.2.1 a p ha)
  intro y
  rw [← mul_assoc, hp y, mul_one]

end DartLean
