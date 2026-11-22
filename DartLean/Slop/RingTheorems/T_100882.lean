module

public import DartLean.Slop.Regular.FisherSniderPrimeFactors
public import DartLean.Slop.RingTheorems.T_100470

@[expose] public section

universe u

namespace DartLean

/-! # `T_100882` — 2-primal rings: strongly π-regular ⟺ top regular ∧ nil radical

**Citation** (`T_100882/CITE.yaml`): Y. Hirano, *Some studies on strongly π-regular rings*,
Math. J. Okayama Univ. **20** (1978) 141–149, **Theorem 1, (1) ⟺ (4) ⟺ (6), p. 143**: for an
*N-ring* `R` (prime radical = set of nilpotents; exactly 2-primal in DaRT's minimal-primes sense by
G. Shin, Trans. Amer. Math. Soc. **184** (1973), Prop. 1.11), `R` is strongly π-regular iff `J` is
nil and `R ⧸ J` is π-regular, iff `R ⧸ N` is strongly regular.

**Generalization.**  The proposed entry was semiregular (`P_50`) ∧ nil radical ∧ 2-primal ⟹
strongly π-regular.  The lift/rad half of semiregular is not used: top regular (`P_31`, `R ⧸ J`
regular) suffices.  And the rule is an equivalence over 2-primal rings.

**Proof.**
* (⇒) `J` is nil in a strongly π-regular ring (`P_22_of_P_45`); a 2-primal π-regular ring is left
  quasi-duo (`P_96_left_of_P_34_of_P_46`, Lam–Dugas), and a left quasi-duo strongly π-regular ring
  is top regular (`P_31_of_P_96_left_of_P_45`).
* (⇐, `P_45_of_P_31_of_P_22_of_P_34`) by Fisher–Snider (`P_45_of_forall_isPrimeIdeal`) it is
  enough that `a` be strongly π-regular modulo every prime `P`.  Choose a minimal prime `Q ≤ P`;
  2-primal makes `Q` completely prime, so `Q` contains every nilpotent, hence `J ≤ Q`.  Pick `y`
  with `a - a y a ∈ J`.  If `a ∈ Q` then `a = a - a² · 0 ∈ P`.  Otherwise
  `(a y - 1) a ∈ Q` forces `a y - 1 ∈ Q`, and `a - a² y = -a (a y - 1) ∈ Q ≤ P`.

**Hypotheses.**  Nil radical is needed for (⇐) (`ℤ_(p)` is a semiregular domain, not strongly
π-regular), and 2-primal is needed (an infinite-dimensional `End_k(V)` is regular with `J = 0`,
not strongly π-regular).  Whether NI suffices in place of 2-primal was not settled. -/

namespace TwoPrimalStronglyPiRegular

variable {R : Type u} [Ring R]

open AbelianQDStronglyPiRegular LDQD

/-- In a 2-primal ring with nil Jacobson radical and `R ⧸ J` regular, every element is strongly
π-regular modulo every prime ideal. -/
theorem sprMod_of_isPrimeIdeal (hJ : P_31 R) (hnil : P_22 R) (h2 : P_34 R) (a : R)
    {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) : FisherSnider.SPRMod a P := by
  have h2 : ∀ P : TwoSidedIdeal R, Minimal IsPrimeIdeal P → P.asIdeal.IsPrime := h2
  have hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x := hnil
  have hJ : ∀ x : R ⧸ Ring.jacobson R, ∃ y : R ⧸ Ring.jacobson R, x = x * y * x := hJ
  obtain ⟨Q, hQmin, hQP⟩ := exists_isMinimalPrimeIdeal_le hP
  have hQ := h2 Q hQmin
  have hJQ : ∀ x ∈ Ring.jacobson R, x ∈ Q := by
    intro x hx
    obtain ⟨n, hn⟩ := hnil x hx
    have : x ^ n ∈ Q.asIdeal := by rw [hn]; exact Q.asIdeal.zero_mem
    simpa [TwoSidedIdeal.mem_asIdeal] using hQ.mem_of_pow_mem n this
  obtain ⟨y', hy'⟩ := hJ (Ideal.Quotient.mk _ a)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  have hmem : a * y * a - a ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq]; simpa [map_mul] using hy'.symm
  by_cases haQ : a ∈ Q
  · exact ⟨1, 0, one_pos, by simpa using hQP haQ⟩
  · have h1 : (a * y - 1) * a ∈ Q.asIdeal := by
      rw [TwoSidedIdeal.mem_asIdeal, sub_mul, one_mul]; exact hJQ _ hmem
    have h2 : a * y - 1 ∈ Q := by
      simpa [TwoSidedIdeal.mem_asIdeal] using
        (hQ.mem_or_mem h1).resolve_right (by simpa [TwoSidedIdeal.mem_asIdeal] using haQ)
    refine ⟨1, y, one_pos, hQP ?_⟩
    have : a ^ 1 - a ^ (1 + 1) * y = -(a * (a * y - 1)) := by noncomm_ring
    rw [this]
    exact Q.neg_mem (Q.mul_mem_left _ _ h2)

/-- **Hirano, Thm 1 (4) ⟹ (1)**, with `R ⧸ J` regular: a 2-primal top regular ring with nil
Jacobson radical is strongly π-regular. -/
theorem P_45_of_P_31_of_P_22_of_P_34 (hJ : P_31 R) (hnil : P_22 R) (h2 : P_34 R) : P_45 R := by
  intro a
  exact FisherSnider.exists_pow_eq_of_forall_isPrimeIdeal a
    fun _ hP => sprMod_of_isPrimeIdeal hJ hnil h2 a hP

/-- **Hirano, Thm 1 (1) ⟹ (4), (6)**: a 2-primal strongly π-regular ring is top regular with nil
Jacobson radical. -/
theorem P_31_and_P_22_of_P_45_of_P_34 (h : P_45 R) (h2 : P_34 R) : P_31 R ∧ P_22 R :=
  P_31_and_P_22_of_P_96_left_of_P_45 (P_96_left_of_P_34_of_P_46 h2 (T_125 h)) h

end TwoPrimalStronglyPiRegular

open TwoPrimalStronglyPiRegular in
/-- **T_100882**: a 2-primal ring is strongly π-regular iff it is top regular with nil Jacobson
radical. -/
@[dart_ring_theorem]
theorem T_100882 {R : Type u} [Ring R] :
    P_45 R ∧ P_34 R ↔ P_31 R ∧ P_22 R ∧ P_34 R :=
  ⟨fun ⟨h, h2⟩ => ⟨(P_31_and_P_22_of_P_45_of_P_34 h h2).1, (P_31_and_P_22_of_P_45_of_P_34 h h2).2,
    h2⟩, fun ⟨hJ, hnil, h2⟩ => ⟨P_45_of_P_31_of_P_22_of_P_34 hJ hnil h2, h2⟩⟩

end DartLean
