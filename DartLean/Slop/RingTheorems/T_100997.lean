module

public import DartLean.Slop.FPF.CommFPFHensel
public import DartLean.RingProperties.P_1.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100997` — commutative ∧ FPF ⟹ UGP

No citation: this project's own proof. Not found stated in C. Faith and D. V.
Pillay, *Classification of Commutative FPF Rings*, Notas de Matemática 4, Universidad de Murcia
(1990), C. Faith and S. Page, *FPF Ring Theory*, LMS Lecture Note Series 88 (1984), or C. Faith,
*Rings and Things and a Fine Array of Twentieth Century Associative Algebra* (1999).

**Proof** (`CommFPFHensel.P_157_left_of_P_79_left`), with `Q` the classical quotient ring:

1. `Q` is FPF and classical, hence self-injective (Faith–Pillay 2.21); elements of `Q` integral
   over `R` lie in `R` (Faith–Pillay 2.14, proved here directly from the FPF test on `R[q]`).
2. Given `Ra = Rb`, write `b = a y`, `a = b x`, `w = 1 - x y` (`w a = 0`).  An idempotent of
   `Q` (in `R` by 1) splits `w` into a singular part and a unit part; adjusting `x`, `y` along
   it makes `w` singular (essential annihilator in `Q`).
3. A Hensel lemma along singular elements of `Q` (`CommFPFHensel.exists_root`, via
   self-injectivity of `Q[T]/(g)` for monic `g`) gives a root `u ∈ Q` of the monic cubic
   `(T - y)(T² + e₀T + x) - w` with `u - y ∈ wQ`, so `a u = b`.  By 1, `u ∈ R`; the constant
   term `-1` makes `u` a unit of `R`.

Only "`R` is integrally closed in a commutative self-injective overring" is used.
-/

variable {R : Type u} [Ring R]

/-- **T_100997** (`0:1 ∧ 3:79 ⟹ 3:157`): *commutative ∧ FPF ⟹ UGP*. -/
@[dart_ring_theorem]
theorem T_100997 : P_1 R ∧ P_79.{u}.right R → P_157.right R := by
  rintro ⟨hcomm, h79⟩
  have : IsMulCommutative R := hcomm
  refine RingProperty.right_of_isMulCommutative hcomm ?_
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact CommFPFHensel.P_157_left_of_P_79_left
    ((RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr h79)

end DartLean
