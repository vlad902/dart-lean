module

public import DartLean.Slop.Distributive.DualSemiperfect
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

/-! # Left distributive left dual rings with essential right socle are semiperfect

A minimal left ideal is two-sided by distributivity, so it meets the essential right socle.
The Jacobson radical annihilates this intersection on the right. Right multiplication by
a radical element is an endomorphism of the simple left ideal and therefore vanishes
everywhere once it kills a nonzero element. This verifies the radical-annihilation criterion
for semiperfectness. No published source for the implication was found.
-/

namespace DartLean

open MulOpposite DistributiveDual

universe u

variable {R : Type u} [Ring R]

/-- A left distributive left dual ring with essential right socle is semiperfect. -/
@[dart_ring_theorem]
theorem T_101817 : P_91.left R ∧ P_104.left R ∧ P_101.right R → P_25 R := by
  rintro ⟨hdual, hd, hess⟩
  refine semiperfect_of_jacobson_kills_atoms hd hdual fun T hT t ht y hy => ?_
  let : T.IsTwoSided := atom_isTwoSided hd hT
  let : IsSimpleModule R T := isSimpleModule_iff_isAtom.mpr hT
  let Q : Ideal Rᵐᵒᵖ :=
    { carrier := {x | x.unop ∈ T}
      zero_mem' := T.zero_mem
      add_mem' := fun hx hz => T.add_mem hx hz
      smul_mem' := fun r _ hx => T.mul_mem_right r.unop hx }
  have hQ : Q ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT.ne_bot
    intro hbot
    have hh : op x ∈ Q := hx
    rw [hbot, Ideal.mem_bot] at hh
    exact hx0 (op_injective hh)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess Q hQ)
  let g : T →ₗ[R] T := ((LinearMap.mulRight R y).comp T.subtype).codRestrict T
    (fun s => T.mul_mem_right y s.property)
  have hgw : g ⟨w.unop, hw.2⟩ = 0 := by
    apply Subtype.ext
    apply op_injective
    change op y * w = 0
    exact jacobson_mul_socle_eq_zero
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hy) hw.1
  rcases g.injective_or_eq_zero with hg | hg
  · exact (hw0 (unop_injective (congrArg Subtype.val (hg (hgw.trans (map_zero g).symm))))).elim
  · exact congrArg Subtype.val (DFunLike.congr_fun hg (⟨t, ht⟩ : T))

/-- The opposite-ring version. -/
theorem T_101817_right : P_91.right R ∧ P_104.right R ∧ P_101.left R → P_25 R := by
  rintro ⟨hdual, hd, hs⟩
  exact (P_25.symmetric_iff' R).mpr
    (T_101817 (R := Rᵐᵒᵖ) ⟨hdual, hd, (RingProperty.left_iff_right_op R).mp hs⟩)

end DartLean
