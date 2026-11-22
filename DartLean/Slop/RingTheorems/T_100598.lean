module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.FPF.CommFPFQuotientInjective

@[expose] public section

universe u

namespace DartLean

/-! # `T_100598` — a commutative co-Hopfian FPF ring is self-injective

Over a commutative ring all sides agree.

**Citation.**  C. Faith and P. Pillay, *Classification of Commutative FPF Rings*, Notas de
Matemática 4, Universidad de Murcia (1990), Theorem 2.21 (FPF Theorem), (1) ⟹ (2): a commutative
FPF ring has self-injective classical quotient ring `Q_cl(R)`.  In a commutative co-Hopfian ring
every non-zero-divisor is a unit, so `R = Q_cl(R)`.  (Also stated in C. Faith and S. Page, *FPF
Ring Theory*, LMS LN 88 (1984), p. 1.29.)

**Proof.**  Faith–Pillay's general proof goes through the maximal quotient ring `Q_max(R)`, flat
epimorphisms and the radical of `Q_max(R)`.  In the classical case it collapses to an elementwise
argument inside an injective hull `E ⊇ R` (no ring structure on `E`, no `Q_max`):
`DartLean/Slop/FPF/CommFPFQuotientInjective.lean`.  For `z ∈ E` with conductor `T = (R : z)` and
singular ideal `Z`: elements of `E` with essential annihilator lie in `R` (FP 2.16); FPF on
`R + Rz` gives `1 = t₁ + t₂ z` with `t₁, t₂ ∈ T ⊇ Z` (FP 2.17); FPF on `R/ann a ⊕ R/K`
(`K` a complement) makes `R/Z` von Neumann regular (FP 2.19/2.20(1)); and then
`c = (1 - t₁ b₁)(1 - t₂ b₂) ∈ Z ⊆ T` with `1 - c ∈ T`, so `z ∈ R`. -/

variable {R : Type u} [Ring R]

/-- **T_100598** (`0:1 ∧ 2:83 ∧ 3:79 ⟹ 2:80`): *commutative ∧ co-Hopfian ∧ FPF ⟹ self-injective.* -/
@[dart_ring_theorem]
theorem T_100598 : P_1 R ∧ P_83.left R ∧ P_79.right R → P_80.left R := by
  rintro ⟨hcomm, h83, h79⟩
  have hcomm' : IsMulCommutative R := hcomm
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact DartLean.CommFPFQuotientInjective.injective_of_classical_of_P_79 h83
    ((RingProperty.left_iff_right_of_isMulCommutative hcomm').mpr h79)

/-- **T_100598, mirror** (`0:1 ∧ 3:83 ∧ 2:79 ⟹ 3:80`). -/
theorem T_100598_right : P_1 R ∧ P_83.right R ∧ P_79.left R → P_80.right R := by
  rintro ⟨hcomm, h83, h79⟩
  have hcomm' : IsMulCommutative R := hcomm
  exact (RingProperty.left_iff_right_of_isMulCommutative hcomm').mp
    (T_100598 ⟨hcomm, (RingProperty.left_iff_right_of_isMulCommutative hcomm').mpr h83,
      (RingProperty.left_iff_right_of_isMulCommutative hcomm').mp h79⟩)

end DartLean
