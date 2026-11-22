module

public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.PI.PIModuleFinite

@[expose] public section

universe u

namespace DartLean

/-! # `T_100436` — a finite ring is a PI ring

**Citation**: none (`citation: []`); no published source was identified.  The argument: a
finite ring `R` is generated as a `ℤ`-module by its `N = |R|` elements, so the standard polynomial
`s_{N+1}` vanishes on `R` (`P51.P_51_of_moduleFinite` with the central subring `ℤ·1`); `s_{N+1}`
is multilinear with coefficient `1` on each of its (equal-length) words, hence monic in the sense
of `P_51`.

**Strengthening.**  None; the statement is the entry's. -/

variable {R : Type u} [Ring R]

/-- **T_100436**: a finite ring (`PROP_000043`) satisfies a (monic) polynomial identity
(`PROP_000051`). -/
@[dart_ring_theorem]
theorem T_100436 (h : P_43 R) : P_51 R := by
  have : Finite R := h
  exact P51.P_51_of_moduleFinite ℤ R

end DartLean
