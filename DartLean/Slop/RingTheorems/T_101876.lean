module

public import DartLean.Slop.Injectivity.MininjectiveHelpers
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_6.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101876` — mininjective, essential socle, nonsingular ⟹ semiprimitive

**Citation** (`T_101876/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Mininjective rings*,
J. Algebra 187 (1997), Proposition 2.8(1), p. 558: if `S_r ⊆ S_l` and `S_r ⊆ess R_R` then
`J(R) ⊆ Z(R_R)`; combined with Theorem 1.14(4) (right mininjective ⟹ `S_r ⊆ S_l`).

Left-handed proof: a left mininjective ring has `soc(_R R) ⊆ soc(R_R)`, and `J` kills the
right socle: `s * j = 0` for `s ∈ soc(R_R)`, `j ∈ J`. So `soc(_R R) ≤ l(j)`, which is
therefore essential, so `j` is in the left singular ideal, which is `0`. -/

variable {R : Type u} [Ring R]

/-- **T_101876, left-handed form**: left mininjective, essential left socle and left nonsingular
imply `J(R) = 0`. -/
theorem T_101876_left (hmi : P_179.left R) (hess : P_101.left R) (hns : P_73.left R) :
    Ring.jacobson R = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro j hj
  have hJ : MulOpposite.op j ∈ Ring.jacobson Rᵐᵒᵖ :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj
  refine hns j (IsEssential.mono (fun s hs => ?_) hess)
  have := jacobson_mul_socle_eq_zero hJ (MinInjHelpers.op_mem_socle hmi hs)
  rw [← MulOpposite.op_mul] at this
  exact mem_leftAnnihilator_singleton.mpr (MulOpposite.op_injective (by simpa using this))

/-- **T_101876** (`3:179 ∧ 3:101 ∧ 3:73 ⟹ 0:6`): right mininjective, essential right socle and
right nonsingular imply semiprimitive. -/
@[dart_ring_theorem]
theorem T_101876 : P_179.right R ∧ P_101.right R ∧ P_73.right R → P_6 R := fun ⟨h1, h2, h3⟩ =>
  (P_6.symmetric_iff R).mpr (T_101876_left h1 h2 h3)

end DartLean
