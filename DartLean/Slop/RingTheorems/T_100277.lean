module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.Regular.FisherSniderPrimeFactors
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-! # `T_100277` — a commutative ring is strongly π-regular iff it has Krull dimension `0`

**Citation** (`T_100277/CITE.yaml`): F. Kasch, *Modules and Rings*, LMS Monographs 17, Academic
Press (1982), Chapter 6, Exercise 10, (1) ⟺ (3): for a commutative ring, every chain
`xR ⊇ x²R ⊇ ⋯` becomes stationary iff every prime ideal is maximal.

Stated exactly as the entry, with `[Nontrivial R]` (the zero ring has Krull dimension `⊥`).

Proof.  (⟹) If `x ∉ P` for a prime `P` and `xⁿ = xⁿ⁺¹y`, then `xⁿ(1 − xy) = 0 ∈ P` forces
`1 − xy ∈ P`, so `P` is maximal.  (⟸) By Fisher–Snider (`FisherSnider.exists_pow_eq_of_forall_isPrimeIdeal`)
it suffices that each `x` is strongly π-regular modulo every prime `P`; `P` is maximal, so either
`x ∈ P` or `1 − xy ∈ P` for some `y`, and `x − x²y = x(1 − xy) ∈ P` in both cases. -/

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_100277 [Nontrivial R] :
    P_1 R ∧ P_45 R ↔ P_1 R ∧ ringClassicalKrullDim R = 0 :=
  and_congr_right_iff.mpr fun hc => by
  have hcomm : IsMulCommutative R := hc
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  rw [ringClassicalKrullDim_eq_ringKrullDim, ← ringKrullDimZero_iff_ringKrullDim_eq_zero,
    Ring.krullDimLE_zero_iff]
  constructor
  · intro hsr P hP
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1), ?_⟩
    intro J x hPJ hxP hxJ
    obtain ⟨n, y, hn, hxy⟩ := hsr x
    have hzero : x ^ n * (1 - x * y) = 0 := by
      have : x ^ n * (x * y) = x ^ n := by
        rw [← mul_assoc, ← pow_succ, ← hxy]
      rw [mul_sub, mul_one, this, sub_self]
    have hmemP : (1 : R) - x * y ∈ P := by
      rcases hP.mem_or_mem (hzero ▸ P.zero_mem : x ^ n * (1 - x * y) ∈ P) with h | h
      · exact absurd ((hP.pow_mem_iff_mem n hn).mp h) hxP
      · exact h
    have : (1 : R) = (1 - x * y) + x * y := by ring
    rw [this]
    exact J.add_mem (hPJ hmemP) (J.mul_mem_right y hxJ)
  · intro hmax x
    refine FisherSnider.exists_pow_eq_of_forall_isPrimeIdeal x fun P hP => ?_
    have hPm : P.asIdeal.IsMaximal :=
      (hmax P.asIdeal (isPrimeIdeal_iff_asIdeal_isPrime.mp hP))
    by_cases hx : x ∈ P.asIdeal
    · refine ⟨1, 0, one_pos, ?_⟩
      simpa using (TwoSidedIdeal.mem_asIdeal).mp hx
    · obtain ⟨y, i, hi, hyi⟩ := hPm.exists_inv hx
      refine ⟨1, y, one_pos, ?_⟩
      have : x ^ 1 - x ^ (1 + 1) * y = x * i := by
        rw [show i = 1 - y * x by rw [← hyi]; ring]; ring
      rw [this]
      exact (TwoSidedIdeal.mem_asIdeal).mp (P.asIdeal.mul_mem_left x hi)

end DartLean
