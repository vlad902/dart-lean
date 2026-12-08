module

public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.QuasiFrobenius.DualRing
public import DartLean.Slop.CSContinuous.QuasiContinuousOrthogonalCorners
public import DartLean.Slop.RingTheorems.T_239
public import DartLean.Slop.RingTheorems.T_138
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.CSContinuous.Continuous

@[expose] public section

universe u

namespace DartLean

/-! # Self-injectivity for fully prime quasi-continuous rings with a nontrivial idempotent

Utumi, *On Continuous Rings and Self Injective Rings* (1965), Theorem 7.6, gives the
continuous case. Here the orthogonal-summand decomposition of Mohamed–Müller,
*Continuous and Discrete Modules* (1990), Theorem 2.37, together with the mixed-corner
argument, replaces continuity and nonlocality by quasi-continuity and a nontrivial
idempotent. The sources give the decomposition and the original continuous case. A literature
search found no statement of this stronger rule.

Orthogonal complementary columns have zero mixed corners modulo the radical. In a prime
Jacobson quotient, their idempotents must therefore be trivial, so one of the columns vanishes.
If the ring were square-free, the same argument would make every idempotent trivial.
For the original continuous case, continuity gives semipotence and a semipotent ring with
only trivial idempotents is local.
-/

open QuasiContIC QCTypes

variable {R : Type u} [Ring R]

private theorem idem_trivial_of_prime_top_of_orth (hQC : IsQC R R)
    (hp : P_9 (R ⧸ Ring.jacobson R)) {e : R} (he : IsIdempotentElem e)
    (horth : Orth (Ideal.span {e}) (Ideal.span {1 - e})) :
    e = 0 ∨ e = 1 := by
  let q := Ideal.Quotient.mk (Ring.jacobson R)
  have hzero : ∀ a : R ⧸ Ring.jacobson R, q (1 - e) * a * q e = 0 := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact peirce_mem_jacobson_of_orth hQC he horth x
  rcases hp (q (1 - e)) (q e) hzero with hf | he0
  · right
    have hz := eq_zero_of_isIdempotentElem_of_mem_jacobson he.one_sub
      (Ideal.Quotient.eq_zero_iff_mem.mp hf)
    exact (sub_eq_zero.mp hz).symm
  · exact Or.inl (eq_zero_of_isIdempotentElem_of_mem_jacobson he
      (Ideal.Quotient.eq_zero_iff_mem.mp he0))

private theorem injective_of_prime_top (hqc : P_109.left R)
    (hp : P_9 (R ⧸ Ring.jacobson R)) (hntriv : ¬ P_37 R) : P_80.left R := by
  have hQC := isQC_of_P_109 hqc
  obtain ⟨D, P, hd⟩ := exists_decomp hQC
  obtain ⟨e, he, heD, heP⟩ := exists_isIdempotentElem_of_isCompl hd.compl
  obtain h0 | h1 := idem_trivial_of_prime_top_of_orth hQC hp he (heD ▸ heP ▸ hd.orth)
  · exact QCNonIBN.injective_of_relInj_top (by rw [heP, h0, sub_zero, Ideal.span_singleton_one]) hd.qi
  · exfalso
    apply hntriv
    have htop : D = ⊤ := by rw [heD, h1, Ideal.span_singleton_one]
    obtain hsq := hd.sqFree
    rw [htop] at hsq
    exact fun f hf =>
      idem_trivial_of_prime_top_of_orth hQC hp hf (orth_span_of_squareFree_top hsq hf)

/-- A fully prime left quasi-continuous ring with a nontrivial idempotent is left self-injective. -/
@[dart_ring_theorem]
theorem T_101708 [Nontrivial R] :
    P_17 R ∧ P_109.left R ∧ ¬ P_37 R → P_80.left R := by
  rintro ⟨h17, hqc, hntriv⟩
  let I := (Ring.jacobson R).toTwoSided
  have hI : I.asIdeal = Ring.jacobson R := Ideal.asIdeal_toTwoSided _
  have hproper : I ≠ ⊤ := by
    intro h
    apply (Ring.jacobson_lt_top R).ne
    rw [← hI, h, TwoSidedIdeal.top_asIdeal]
  have hp := P_9.well_defined (Ideal.quotEquivOfEq hI) (h17 I hproper)
  exact injective_of_prime_top hqc hp hntriv

/-- Right-handed form of the self-injectivity criterion. -/
theorem T_101708_right [Nontrivial R] :
    P_17 R ∧ P_109.right R ∧ ¬ P_37 R → P_80.right R := by
  rintro ⟨h17, hqc, hntriv⟩
  exact T_101708 (R := Rᵐᵒᵖ)
    ⟨P_17.symmetric h17, hqc,
      fun h => hntriv ((SymmetricRingProperty.symmetric_iff R P_37).mpr h)⟩

/-- A nonlocal fully prime left continuous ring is left self-injective. -/
theorem T_101708_of_continuous [Nontrivial R] :
    P_17 R ∧ P_92.left R ∧ ¬ P_23 R → P_80.left R := by
  rintro ⟨h17, hcont, hnl⟩
  refine T_101708 ⟨h17, T_138 hcont, fun h37 => hnl (T_239 ⟨?_, h37⟩)⟩
  intro I hI
  obtain ⟨x, hxI, hxJ⟩ := not_le_iff_exists_mem_notMem.mp hI
  obtain ⟨e, he, heI, hsmall⟩ := isSemiregularRing_of_isCSRing_of_isC2 hcont.1 hcont.2 x
  refine ⟨e, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxI) heI, he, fun h0 => hxJ ?_⟩
  simpa [h0] using hsmall

end DartLean

namespace DartLean

/-- A left quasi-continuous ring with a prime Jacobson quotient and a nontrivial idempotent
is left self-injective. -/
theorem P_80_left_of_prime_top_of_quasiContinuous {R : Type u} [Ring R]
    (hqc : P_109.left R) (hp : P_9 (R ⧸ Ring.jacobson R)) (hidem : ¬ P_37 R) : P_80.left R :=
  injective_of_prime_top hqc hp hidem

end DartLean
