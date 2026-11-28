module

public import DartLean.Slop.FPF.RadicalFirstLayer
public import DartLean.Slop.ChainConditions.JonahACCP
public import DartLean.Slop.RingProperties.P_97.Meta
public import DartLean.Slop.RingTheorems.T_388

@[expose] public section

namespace DartLean.FPFRadicalTNilpotent

open FPFRadicalFirstLayer FPFRadicalWidth

variable {R : Type*} [Ring R]

local notation "J" => Ring.jacobson R

/-- If an idempotent kills a left T-nilpotent radical modulo its square, the
radical kills the idempotent. Generalized Nakayama applies to its radical image. -/
theorem mul_eq_zero_of_first_layer {e : R} (he : IsIdempotentElem e)
    (hfirst : ∀ j ∈ J, j * e ∈ J ^ 2) (hT : IsLeftTNilpotent J)
    {j : R} (hj : j ∈ J) : j * e = 0 := by
  let L : Ideal R := Ideal.span {e}
  have hstep : J * L ≤ J * (J * L) := by
    calc
      J * L ≤ J ^ 2 * L := (radical_mul_span_singleton_eq_of_first_layer he hfirst).le
      _ = J * (J * L) := by rw [show (2 : ℕ) = 1 + 1 by decide,
        Submodule.pow_succ, Submodule.pow_one, mul_assoc]
  have hzero : J * L = ⊥ :=
    eq_of_le_sup_smul hT bot_le (by rwa [bot_sup_eq, Ideal.smul_eq_mul])
  have hmem : j * e ∈ J * L := Ideal.mem_mul_span_singleton.mpr ⟨j, hj, rfl⟩
  rw [hzero] at hmem
  exact Ideal.mem_bot.mp hmem

/-- Left FPF, a regular Jacobson quotient, a left T-nilpotent radical, and
finite left uniform dimension of the first radical layer imply stable finiteness. -/
theorem isStablyFiniteRing_of_left (hreg : IsVonNeumannRegular (R ⧸ J))
    (hfpf : P_79.left R) (hT : P_97.left R) (hwidth : FiniteFirstLayerWidth R) :
    IsStablyFiniteRing R := by
  apply isStablyFiniteRing_of_matrix_annihilation hreg hfpf
  intro n x y hxy j hj
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    exact mul_eq_zero_of_first_layer (FPFRegular.one_sub_mul_idem hxy)
      (fun r hr => matrix_mul_defect_mem_radical_sq hwidth 0 hxy hr)
      (MP_2_P_97 (n + 1) (Nat.succ_pos n) hT) hj

/-- Right FPF, a regular Jacobson quotient, a right T-nilpotent radical, and
finite right uniform dimension of the first radical layer imply stable finiteness. -/
theorem isStablyFiniteRing_of_right (hreg : IsVonNeumannRegular (R ⧸ J))
    (hfpf : P_79.right R) (hT : P_97.right R) (hwidth : FiniteFirstLayerWidth Rᵐᵒᵖ) :
    IsStablyFiniteRing R :=
  (P_42.symmetric_iff (R := R)).mpr
    (isStablyFiniteRing_of_left (P_31.symmetric hreg) hfpf hT hwidth)

/-- Right max supplies the right T-nilpotence needed in the right-FPF criterion. -/
theorem isStablyFiniteRing_of_right_max (hreg : IsVonNeumannRegular (R ⧸ J))
    (hfpf : P_79.right R) (hmax : P_148.right R) (hwidth : FiniteFirstLayerWidth Rᵐᵒᵖ) :
    IsStablyFiniteRing R :=
  isStablyFiniteRing_of_right hreg hfpf (T_388 hmax) hwidth

end DartLean.FPFRadicalTNilpotent
