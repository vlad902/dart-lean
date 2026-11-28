module

public import DartLean.Slop.RingTheorems.T_9
public import DartLean.Slop.RingTheorems.T_114
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_101061
public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.QuasiFrobenius.ACCAnnKaschHelpers
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.CSContinuous.CSKaschSocle
public import DartLean.Slop.RingTheorems.T_240
public import DartLean.Slop.Injectivity.FIInjectiveIZero
public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.Injectivity.FIGoldieJacobsonNil
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingTheorems.T_13
public import DartLean.Slop.RingTheorems.T_150
public import DartLean.Slop.RingTheorems.T_152
public import DartLean.Slop.RingTheorems.T_153
public import DartLean.Slop.RingTheorems.T_377
public import DartLean.Slop.RingTheorems.T_100002
public import DartLean.Slop.RingTheorems.T_103
public import DartLean.Slop.RingTheorems.T_100628
public import DartLean.Slop.RingTheorems.T_100653
public import DartLean.Slop.RingTheorems.T_100746
public import DartLean.Slop.RingTheorems.T_100471
public import DartLean.Slop.RingTheorems.T_100842

@[expose] public section

universe u

namespace DartLean

/-! # Right FI-injective ∧ ACC on left annihilators ∧ finite left uniform dimension ⟹ QF

* **`J = J(R)` is nilpotent** (`FIGoldieQF.isNilpotent_jacobson`).  `R` is left Goldie (`T_116`), so
  the prime radical `B` is nilpotent (Lanski, `FisherNil.isNilpotent_of_goldie`).  `R` is semiperfect
  (`FIIZero.p48_of_P_108_right`, `T_240`), so semilocal and of finite right uniform dimension (`T_100628`).  Then
  `J · l(B) = 0` (`FIGoldieNil.jacobson_mul_eq_zero`: finite annihilator tests modulo `B`, FI maps into
  the injective hull of `l(B)` make `R / r(l(B))` semiprime and right Goldie, and right fractions of its
  semisimple quotient ring kill `J · l(B)`), and `B` nilpotent with `J · l(B) = 0` gives `J` nilpotent
  (`isNilpotent_of_mul_leftAnnihilator`).
* With `J` nilpotent: `R` is orthogonally finite (`T_114`), lifts idempotents and is an I₀-ring, so
  semiperfect (`T_150`, `T_153`, `T_152`, `T_100653`, `T_377`, `T_100002`), hence semilocal (`T_103`);
  semilocal ∧ right FI ⟹ finite right uniform dimension (`T_100628`) ⟹ right continuous (`T_100746`);
  nilpotent radical ∧ left Goldie ∧ right continuous ⟹ left Artinian (`T_101061`), so left Noetherian
  (`T_9`), and left Noetherian ∧ right FI ⟹ QF (`P_19_of_P_64_left_of_P_108_right`). -/

namespace FIGoldieQF

variable {R : Type u} [Ring R]

/-- **Left Noetherian ∧ right FI-injective ⟹ QF**, assembled from rules already in the tree. -/
theorem P_19_of_P_64_left_of_P_108_right (h64 : P_64.left R) (h108 : P_108.right R) : P_19 R := by
  have h95 : P_95.right R := T_160 (R := Rᵐᵒᵖ) h108
  have h21 : P_21 R := (SymmetricRingProperty.symmetric_iff' R P_21).mpr
    (T_100109 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op R).mp h64, h95⟩)
  have h26 : P_26 R := T_152 (T_153 (Or.inl (T_150 h21).1))
  have h48 : P_48 R := (T_377.mp (T_100653 ⟨h108, h26⟩)).1
  have h39 : P_39 R := T_117 (Or.inl (T_13 h64))
  have h24 : P_24 R := (T_103.mp (T_100002.mp ⟨h48, h39⟩)).2
  have h110 : P_110.right R := T_100746_P_110 ⟨h108, T_100628 ⟨h24, h108⟩⟩
  exact T_100471_mirror ⟨h64, h110, h95⟩

/-- **Hard step.** ACC on left annihilators ∧ right FI-injective ∧ finite left uniform dimension ⟹
`J(R)` nilpotent. -/
theorem isNilpotent_jacobson (h89 : P_89.left R) (h108 : P_108.right R) (h85 : P_85.left R) :
    P_21 R := by
  have h86 : P_86.left R := T_116_mirror.mpr ⟨h89, h85⟩
  have h25 : P_25 R := T_240 ⟨FIIZero.p48_of_P_108_right h108 h89, Or.inl h85⟩
  have h85r : P_85.right R := T_100628 ⟨(T_103.mp h25).2, h108⟩
  have hB : IsNilpotent (primeRadical R).asIdeal :=
    FisherNil.isNilpotent_of_goldie h86 _ fun x hx =>
      isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp hx)
  exact isNilpotent_of_mul_leftAnnihilator hB fun k hk x hx =>
    FIGoldieNil.jacobson_mul_eq_zero h89 h108 h85r hB hk hx

/-- Nilpotent radical ∧ ACC on left annihilators ∧ right FI-injective ∧ finite left uniform dimension ⟹ QF, from rules already in the tree. -/
theorem P_19_of_P_21 (h21 : P_21 R) (h89 : P_89.left R) (h108 : P_108.right R)
    (h85 : P_85.left R) : P_19 R := by
  have h86 : P_86.left R := T_116_mirror.mpr ⟨h89, h85⟩
  have h39 : P_39 R := T_114 (Or.inl h85)
  have h26 : P_26 R := T_152 (T_153 (Or.inl (T_150 h21).1))
  have h48 : P_48 R := (T_377.mp (T_100653 ⟨h108, h26⟩)).1
  have h24 : P_24 R := (T_103.mp (T_100002.mp ⟨h48, h39⟩)).2
  have h92 : P_92.right R := T_100746 ⟨h108, T_100628 ⟨h24, h108⟩⟩
  exact P_19_of_P_64_left_of_P_108_right (T_9 (T_101061 ⟨h21, h86, h92⟩)) h108

end FIGoldieQF

end DartLean
