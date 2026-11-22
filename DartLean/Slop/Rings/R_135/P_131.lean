module

public import DartLean.Slop.Rings.R_135.P_132

@[expose] public section

open Polynomial

namespace DartLean

universe u

/-! # `RING_000135` is catenary, and `RING_000135[X]` is not

DaRT records `PROP_000131` (catenary) **true** for `RING_000135` (Stacks
[02JE](https://stacks.math.columbia.edu/tag/02JE), "catenary, not universally catenary").
Catenarity is immediate from `ringKrullDim (R_135 prm) = 2` (`R_135_krullDim_eq`) and
`P_131_of_ringKrullDim_eq_two`.

The failure of universal catenarity (`not_P_132_R_135`) is already witnessed by the polynomial
ring `A[t]` itself; `not_isCatenaryOrder_polynomial_R_135` extracts that statement. -/

/-- **`RING_000135` is catenary** (DaRT: `PROP_000131` true): it has Krull dimension `2`. -/
@[dart_ring_property]
theorem P_131_R_135 (prm : R_135.Param.{u}) : P_131 (R_135 prm) :=
  P_131_of_ringKrullDim_eq_two _ (((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans (R_135_krullDim_eq prm)))

namespace R_135

variable (prm : R_135.Param.{u})

/-- **`A[t]` is not catenary** for `A = R_135 prm`: the chains `0 ⋖ Q ⋖ 𝔐` (saturated) and
`0 ⊊ 𝔭_A[t] ⊊ 𝔫_A[t] ⊊ 𝔐` run between the same pair of primes. -/
theorem not_isCatenaryOrder_polynomial :
    ¬ IsCatenaryOrder (PrimeSpectrum (A_135 prm)[X]) := by
  intro hcat
  let b : PrimeSpectrum (A_135 prm)[X] := ⟨⊥, Ideal.isPrime_bot⟩
  let q : PrimeSpectrum (A_135 prm)[X] := ⟨Q prm, inferInstance⟩
  let m : PrimeSpectrum (A_135 prm)[X] := ⟨MM prm, inferInstance⟩
  let p' : PrimeSpectrum (A_135 prm)[X] :=
    ⟨Ideal.map C (pA prm), Ideal.isPrime_map_C_of_isPrime⟩
  let n' : PrimeSpectrum (A_135 prm)[X] :=
    ⟨Ideal.map C (nA prm), Ideal.isPrime_map_C_of_isPrime⟩
  have hbq : b ⋖ q := bot_covBy_Q prm
  have hqm : q ⋖ m := Q_covBy_MM prm
  have hbp : b < p' := by
    change ⊥ < Ideal.map C (pA prm)
    have := map_C_lt prm (bot_lt_pA prm)
    rwa [Ideal.map_bot] at this
  have hpn : p' < n' := map_C_lt prm (pA_lt_nA prm)
  have hnm : n' < m := map_C_nA_lt_MM prm
  let s : LTSeries (PrimeSpectrum (A_135 prm)[X]) :=
    LTSeries.mk 2 ![b, q, m] (Fin.strictMono_iff_lt_succ.mpr fun i => by
      fin_cases i
      · exact hbq.lt
      · exact hqm.lt)
  have hs : IsSaturatedChain b m s := ⟨rfl, rfl, fun i => by
    fin_cases i
    · exact hbq
    · exact hqm⟩
  let t : LTSeries (PrimeSpectrum (A_135 prm)[X]) :=
    LTSeries.mk 3 ![b, p', n', m] (Fin.strictMono_iff_lt_succ.mpr fun i => by
      fin_cases i
      · exact hbp
      · exact hpn
      · exact hnm)
  have := hcat.length_le_of_isSaturatedChain hs t rfl rfl
  change 3 ≤ 2 at this
  omega

end R_135

/-- **`RING_000135[X]` is not catenary.** -/
theorem not_P_131_polynomial_R_135 (prm : R_135.Param.{u}) : ¬ P_131 (R_135 prm)[X] := by
  rintro ⟨_, hcat⟩
  exact R_135.not_isCatenaryOrder_polynomial prm hcat

end DartLean
