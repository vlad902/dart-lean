module

public import DartLean.Slop.RingTheorems.T_9
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_78
public import DartLean.Slop.RingTheorems.T_91
public import DartLean.Slop.RingTheorems.T_114
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_101027
public import DartLean.Slop.RingTheorems.T_101061
public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.QuasiFrobenius.ACCAnnKaschHelpers
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.CSContinuous.CSKaschSocle
public import DartLean.Slop.RingTheorems.T_240
public import DartLean.Slop.RingTheorems.T_100747
public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.Injectivity.FIGoldieJacobsonNil

@[expose] public section

universe u

namespace DartLean

/-! # `T_101315` — ACC on left annihilators ∧ right FI-injective ∧ finite left uniform dimension ⟺ QF

Strengthened from the implication `⟹` to `⟺`: a QF ring is left Noetherian (so left Goldie) and right
self-injective (so right FI-injective).

**Citation.**  No published source is known for right FI-injective left Goldie ⟹ QF (Faith's
theorem, Faith–Huynh 2002 Thm 4.1, needs right self-injectivity).

Proof of `⟹`.
* **`J = J(R)` is nilpotent** (`FIGoldieQF.isNilpotent_jacobson`).  `R` is left Goldie (`T_116`), so
  the prime radical `B` is nilpotent (Lanski, `FisherNil.isNilpotent_of_goldie`).  `R` is semiperfect
  (`T_100747`, `T_240`), so semilocal and of finite right uniform dimension (`T_100628`).  Then
  `J · l(B) = 0` (`FIGoldieNil.jacobson_mul_eq_zero`: finite annihilator tests modulo `B`, FI maps into
  the injective hull of `l(B)` make `R / r(l(B))` semiprime and right Goldie, and right fractions of its
  semisimple quotient ring kill `J · l(B)`), and `B` nilpotent with `J · l(B) = 0` gives `J` nilpotent
  (`isNilpotent_of_mul_leftAnnihilator`).
* With `J` nilpotent: `R` is orthogonally finite (`T_114`), lifts idempotents and is an I₀-ring, so
  semiperfect (`T_150`, `T_153`, `T_152`, `T_100653`, `T_377`, `T_100002`), hence semilocal (`T_103`);
  semilocal ∧ right FI ⟹ finite right uniform dimension (`T_100628`) ⟹ right continuous (`T_100746`);
  nilpotent radical ∧ left Goldie ∧ right continuous ⟹ left Artinian (`T_101061`), so left Noetherian
  (`T_9`), and left Noetherian ∧ right FI ⟹ QF (`T_101027`'s assembly). -/

namespace FIGoldieQF

variable {R : Type u} [Ring R]

/-- **Hard step.** ACC on left annihilators ∧ right FI-injective ∧ finite left uniform dimension ⟹
`J(R)` nilpotent. -/
theorem isNilpotent_jacobson (h89 : P_89.left R) (h108 : P_108.right R) (h85 : P_85.left R) :
    P_21 R := by
  have h86 : P_86.left R := T_116_mirror.mpr ⟨h89, h85⟩
  have h25 : P_25 R := T_240 ⟨T_100747 ⟨h108, h89⟩, Or.inl h85⟩
  have h85r : P_85.right R := T_100628 ⟨(T_103.mp h25).2, h108⟩
  have hB : IsNilpotent (primeRadical R).asIdeal :=
    FisherNil.isNilpotent_of_goldie h86 _ fun x hx =>
      isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp hx)
  exact isNilpotent_of_mul_leftAnnihilator hB fun k hk x hx =>
    FIGoldieNil.jacobson_mul_eq_zero h89 h108 h85r hB hk hx

/-- Nilpotent radical ∧ the hypotheses of `T_101315` ⟹ QF, from rules already in the tree. -/
theorem P_19_of_P_21 (h21 : P_21 R) (h89 : P_89.left R) (h108 : P_108.right R)
    (h85 : P_85.left R) : P_19 R := by
  have h86 : P_86.left R := T_116_mirror.mpr ⟨h89, h85⟩
  have h39 : P_39 R := T_114 (Or.inl h85)
  have h26 : P_26 R := T_152 (T_153 (Or.inl (T_150 h21).1))
  have h48 : P_48 R := (T_377.mp (T_100653 ⟨h108, h26⟩)).1
  have h24 : P_24 R := (T_103.mp (T_100002.mp ⟨h48, h39⟩)).2
  have h92 : P_92.right R := T_100746 ⟨h108, T_100628 ⟨h24, h108⟩⟩
  exact FICoherentQF.P_19_of_P_64_left_of_P_108_right (T_9 (T_101061 ⟨h21, h86, h92⟩)) h108

end FIGoldieQF

variable {R : Type u} [Ring R]

/-- **T_101315**: ACC on left annihilators ∧ right FI-injective ∧ finite left uniform dimension ⟺
quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T_101315 : P_89.left R ∧ P_108.right R ∧ P_85.left R ↔ P_19 R := by
  constructor
  · rintro ⟨h89, h108, h85⟩
    exact FIGoldieQF.P_19_of_P_21 (FIGoldieQF.isNilpotent_jacobson h89 h108 h85) h89 h108 h85
  · intro h19
    obtain ⟨h64, h80⟩ := T_78_mirror.mp h19
    obtain ⟨h89, h85⟩ := T_116_mirror.mp (T_10 h64)
    exact ⟨h89, T_91 (R := Rᵐᵒᵖ) h80, h85⟩

/-- Mirror of `T_101315`. -/
theorem T_101315_mirror : P_89.right R ∧ P_108.left R ∧ P_85.right R ↔ P_19 R :=
  by
  rw [RingProperty.right_iff_left_op R (P := P_89), RingProperty.left_iff_right_op R (P := P_108),
    RingProperty.right_iff_left_op R (P := P_85)]
  exact (T_101315 (R := Rᵐᵒᵖ)).trans (SymmetricRingProperty.symmetric_iff' R P_19).symm

end DartLean
