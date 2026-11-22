module

public import DartLean.Slop.Duo.YuQuasiDuo
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_33.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100406` — a one-sided quasi-duo ring with nil Jacobson radical is NI

**Citation** (`T_100406/CITE.yaml`): H.-P. Yu, *On quasi-duo rings*, Glasgow Math. J. 37 (1995)
21–31, Corollary 2.4 / its proof: in a (one-sided) quasi-duo ring every nilpotent element lies in
the Jacobson radical (`YuQD.isNilpotent_mem_jacobson_of_P_96_left`).  If `J` is nil, the
nilpotent elements are then exactly `J`, a two-sided ideal.

The statement is exactly the entry. -/

variable {R : Type u} [Ring R]

/-- **T_100406, left half**: a left quasi-duo ring with nil Jacobson radical is NI. -/
theorem T_100406_left (hqd : P_96.left R) (hnil : P_22 R) : P_33 R := by
  have hJ : ∀ x : R, IsNilpotent x → x ∈ Ring.jacobson R := fun x hx =>
    YuQD.isNilpotent_mem_jacobson_of_P_96_left hqd hx
  refine ⟨fun a b ha hb => hnil _ (add_mem (hJ a ha) (hJ b hb)),
    fun a r ha => hnil _ (Ideal.mul_mem_left _ r (hJ a ha)),
    fun a r ha => hnil _ ((Ring.jacobson R).mul_mem_right r (hJ a ha))⟩

/-- **T_100406** (Yu 1995): a left or right quasi-duo ring with nil Jacobson radical is NI. -/
@[dart_ring_theorem]
theorem T_100406 :
    (P_96.left R ∨ P_96.right R) ∧ P_22 R → P_33 R :=
  fun ⟨hqd, hnil⟩ => by
  rcases hqd with h | h
  · exact T_100406_left h hnil
  · exact (SymmetricRingProperty.symmetric_iff R P_33).mpr
      (T_100406_left (R := Rᵐᵒᵖ) h ((SymmetricRingProperty.symmetric_iff R P_22).mp hnil))

end DartLean
