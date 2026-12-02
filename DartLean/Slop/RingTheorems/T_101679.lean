module

public import DartLean.Slop.RingTheorems.T_101678

@[expose] public section

/-! # Right quasi-duo, left Kasch, left CS rings are semiperfect

A maximal right ideal supplied by right quasi-duo has a division quotient.
Passing through the opposite ring gives the two-sided maximal left quotient
used in the same primitive-idempotent count as for left quasi-duo. This argument
requires left CS rather than the full left Ikeda–Nakayama condition. The
Nicholson–Yousif and Camillo–Nicholson–Yousif texts supply ingredients rather
than the exact rule.
-/

namespace DartLean

open MulOpposite

universe u

namespace KaschCSQuasiDuo

variable {R : Type u} [Ring R]

theorem exists_maximal_of_quasiDuo_right (hqd : P_96.right R) (e : R) (he : IsIdempotentElem e)
    (h0 : e ≠ 0) : ∃ M : Ideal R, M.IsMaximal ∧ M.IsTwoSided ∧ e ∉ M := by
  obtain ⟨M, hM, hMtwo, heM⟩ :=
    exists_maximal_of_quasiDuo (R := Rᵐᵒᵖ) hqd (op e)
      (by change op e * op e = op e; rw [← op_mul, he.eq]) (fun h => h0 (op_injective h))
  have : M.IsTwoSided := hMtwo
  have : M.IsMaximal := hM
  let : DivisionRing (Rᵐᵒᵖ ⧸ M) := Ideal.Quotient.divisionRing M
  let f : R →+* (Rᵐᵒᵖ ⧸ M)ᵐᵒᵖ :=
    (RingHom.op (Ideal.Quotient.mk M)).comp (RingEquiv.opOp R).toRingHom
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z.unop
    exact ⟨x.unop, congrArg op hx⟩
  refine ⟨RingHom.ker f, RingHom.ker_isMaximal_of_surjective f hf, inferInstance, ?_⟩
  intro h
  exact heM (Ideal.Quotient.eq_zero_iff_mem.mp (op_injective (RingHom.mem_ker.mp h)))

end KaschCSQuasiDuo

/-- A left Kasch, left CS and right quasi-duo ring is semiperfect. -/
@[dart_ring_theorem]
theorem T_101679 {R : Type u} [Ring R] : P_81.left R ∧ P_110.left R ∧ P_96.right R → P_25 R :=
  fun ⟨hK, hCS, hqd⟩ =>
    KaschCSQuasiDuo.semiperfect_of_exists_maximal hK hCS
      (KaschCSQuasiDuo.exists_maximal_of_quasiDuo_right hqd)

/-- The opposite-ring form. -/
theorem T_101679_mirror {R : Type u} [Ring R] :
    P_81.right R ∧ P_110.right R ∧ P_96.left R → P_25 R :=
  fun ⟨hK, hCS, hqd⟩ => (P_25.symmetric_iff' R).mpr
    (T_101679 (R := Rᵐᵒᵖ) ⟨hK, hCS, RingProperty.right_op_of_left R hqd⟩)

end DartLean
