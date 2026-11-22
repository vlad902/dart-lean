module

public import DartLean.Slop.Rings.R_196.Basic
public import DartLean.RingProperties.P_37.Def

@[expose] public section

namespace DartLean

open R_196 TrivSqZeroExt

/-- `PROP_000037` for `RING_000196`: the only idempotents are `0, 1`. If `e = (a, m)` with
`e² = e`, then `a² = a` in the domain `F`, so `a ∈ {0, 1}`, and then `m = a•m + m•a` forces
`m = 0` (for `a = 1` this reads `m = m + m`). -/
@[dart_ring_property]
theorem P_37_R_196 (prm : R_196.Param) : P_37 (R_196 prm) := by
  change ∀ e : T prm, IsIdempotentElem e → e = 0 ∨ e = 1
  intro e he
  have h1 : e.fst * e.fst = e.fst := by simpa using congrArg fst he.eq
  have h2 : e.fst • e.snd + MulOpposite.op e.fst • e.snd = e.snd := by
    have := congrArg snd he.eq
    simpa [snd_mul, add_comm] using this
  rcases (IsIdempotentElem.iff_eq_zero_or_one.mp h1) with h | h
  · left
    ext
    · simp [h]
    · simpa [h] using h2.symm
  · right
    ext
    · simp [h]
    · simp only [h, one_smul, MulOpposite.op_one] at h2
      simpa using h2

end DartLean
