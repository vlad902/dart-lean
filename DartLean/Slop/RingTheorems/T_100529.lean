module

public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.Distributive.Arithmetical
public import DartLean.Slop.Excellence.JTwoChainRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_100529` — a ?-ring is not J-2

**Citation.** None found; the argument is new.  As for `T_100520`, the statement is for the literal `P_134`, which
carries no Noetherian clause (under the classical Noetherian reading it is easy: a Noetherian
local chain ring is a DVR or Artinian, so has no nonzero nil prime that is not maximal).

**Proof.**  Let `P` be the nonzero nil prime contained in every prime.  Pick `0 ≠ a ∈ P` and a
maximal ideal `M` with `a/1 ≠ 0` in `T = R_M`.  `T` is a local chain ring (Jensen's theorem,
`P_159_iff_commRing`), J-2 (`IsJ2.of_isLocalization`), and `N = P·T` is a nonzero nil prime of
`T`.  `N` is not maximal, since otherwise `P = M` would be the unique maximal ideal of `R`,
contradicting "not local".  `JTwoChain.not_isJ2_of_chainRing` then says `T` is not J-2:
`T ⧸ N` is a J-2 valuation domain, hence a DVR (a J-2 valuation domain has finitely many primes,
by ACC and DCC arguments on its chain of primes), and the NN obstruction at the nil prime `N`
applies to the chain `Jₙ = {x ∈ N | x tⁿ ∈ cT}`, where `t` lifts a uniformizer of `T ⧸ N` and
`c T_N` is the (principal, by NN in `T_N`) maximal ideal of `T_N`.

Only "arithmetical", "nonzero prime contained in every prime" and "not local" are used; the
uniserial and h-local clauses are not. -/

variable {R : Type u} [Ring R]

/-- **T_100529** (DaRT side codes `0 ∧ 0 ⟹ ¬0`): a commutative ?-ring is not J-2. -/
@[dart_ring_theorem]
theorem T_100529 : P_175 R ∧ P_1 R → ¬ P_134 R := by
  rintro ⟨⟨hcomm, harith, ⟨P, hP0, hP, hmin, -, -, -⟩, hnl⟩, -⟩ h134
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hJ : IsJ2 R := h134.2
  have hloc := (P_159_iff_commRing R).mp harith
  have hnil : P ≤ nilradical R := by
    intro x hx
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    exact fun Q hQ => hmin Q hQ hx
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨M, hM, haM⟩ : ∃ (M : Ideal R) (_ : M.IsMaximal),
      algebraMap R (Localization.AtPrime M) a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ha0 (eq_zero_of_localization a hcon)
  let T := Localization.AtPrime M
  have htot : ∀ I J : Ideal T, I ≤ J ∨ J ≤ I := hloc M
  have hJT : IsJ2 T := IsJ2.of_isLocalization hJ M.primeCompl T
  have hPM : P ≤ M := hmin M hM.isPrime
  have hdisj : Disjoint (M.primeCompl : Set R) P :=
    Set.disjoint_left.mpr fun t ht htP => ht (hPM htP)
  let N : Ideal T := P.map (algebraMap R T)
  have hN : N.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl T P hP hdisj
  have hNc : N.comap (algebraMap R T) = P :=
    IsLocalization.under_map_of_isPrime_disjoint M.primeCompl T hP hdisj
  have hNnil : ∀ x ∈ N, IsNilpotent x := by
    have hle : N ≤ nilradical T := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact mem_nilradical.mpr ((mem_nilradical.mp (hnil hx)).map _)
    exact fun x hx => mem_nilradical.mp (hle hx)
  have hN0 : N ≠ ⊥ := fun h0 =>
    haM (by rw [← Ideal.mem_bot, ← h0]; exact Ideal.mem_map_of_mem _ haP)
  have hNm : N ≠ IsLocalRing.maximalIdeal T := by
    intro heq
    have hPeq : P = M := by
      rw [← hNc, heq]
      exact IsLocalization.AtPrime.under_maximalIdeal T M
    apply hnl
    refine IsLocalRing.of_unique_max_ideal ⟨M, hM, fun M' hM' => ?_⟩
    exact (hM.eq_of_le hM'.ne_top (hPeq ▸ hmin M' hM'.isPrime)).symm
  exact JTwoChain.not_isJ2_of_chainRing htot N hNnil hN0 hNm hJT

end DartLean
