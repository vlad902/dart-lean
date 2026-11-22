module

public import DartLean.Slop.Distributive.QRingRefutations
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_175.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100498` — an `I₀` ring is not a ?-ring

**Citation:** none (`citation: []`).  The closest published statement is W. K. Nicholson,
*I-rings*, Trans. Amer. Math. Soc. 207 (1975), §1, remark after Definition 1.2 ("any
`I₀`-ring with identity and no divisors of zero is a local ring"); the argument below is the same
but needs only that the idempotents are trivial, which is weaker than "no zero divisors", so that
remark is not cited as the source.

Proof: a prime `P` below every prime consists of nilpotents, so `e (1 - e) = 0 ∈ P` makes one of
the idempotents `e`, `1 - e` nilpotent, i.e. zero: the only idempotents are `0, 1`.  A non-local
ring has a maximal ideal `M` not inside `J(R)` (it is not inside a second maximal ideal), and
`I₀` gives a nonzero idempotent `e ∈ M`, hence `e = 1 ∈ M`.

**What the proof uses** (stronger than the row, not DaRT-expressible): only "commutative, some
prime lies below every prime, not local".  Uniseriality, `P ≠ 0`, arithmeticity and the h-local
clause of `P_175` are not used. -/

variable {R : Type u} [Ring R]

/-- **T_100498** (DaRT side codes `0 ⟹ ¬0`): an `I₀` ring is not a ?-ring. -/
@[dart_ring_theorem]
theorem T_100498 : P_48 R → ¬ P_175 R := by
  rintro h48 ⟨hcomm, -, ⟨P, -, hP, hmin, -, -, -⟩, hnl⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨M, hM, -⟩ := Ideal.exists_le_maximal P hP.ne_top
  obtain ⟨N, hN, hNM⟩ := QRing.exists_maximal_ne hnl hM
  have hMJ : ¬ M ≤ Ring.jacobson R := fun h => by
    have := hN
    exact hNM (hM.eq_of_le hN.ne_top (h.trans (Ring.jacobson_le_of_isMaximal N))).symm
  obtain ⟨e, heM, he, he0⟩ := h48 M hMJ
  have hmem : e * (1 - e) ∈ P := by
    rw [mul_sub, mul_one, he.eq, sub_self]; exact P.zero_mem
  rcases hP.mem_or_mem hmem with h | h
  · exact he0 (he.eq_zero_of_isNilpotent (InjectivityRules.isNilpotent_of_mem_least hmin h))
  · have h1 : (1 : R) - e = 0 :=
      he.one_sub.eq_zero_of_isNilpotent (InjectivityRules.isNilpotent_of_mem_least hmin h)
    have : e = 1 := by linear_combination -h1
    exact hM.ne_top ((Ideal.eq_top_iff_one _).mpr (this ▸ heM))

end DartLean
