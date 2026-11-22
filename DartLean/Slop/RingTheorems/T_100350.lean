module

public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.RingTheorems.T_100350.FactorialGorenstein
public import MathlibPRs.PR32035.RingTheory.Gorenstein.Localization

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # `T_100350` — a complete Cohen–Macaulay local UFD is Gorenstein

**Citation** (`T_100350/CITE.yaml`): W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, revised
ed., Cambridge Studies in Advanced Mathematics 39, Cambridge University Press (1998),
Corollary 3.3.19 (M. P. Murthy's theorem: a Cohen–Macaulay factorial local ring with a canonical
module is Gorenstein) together with Corollary 3.3.8 (a complete Cohen–Macaulay local ring has a
canonical module).  The source's hypothesis "has a canonical module" is not a DaRT property; the
rule uses "complete local" (`PROP_000143`) instead, which supplies it.

**Statement vs. entry.**  Same as the entry; no strengthening.

**Proof** (`DartLean/Slop/RingTheorems/T_100350/FactorialGorenstein.lean`, `isGorensteinLocalRing_of_ufd`).  The proof
avoids building canonical-module theory and works with the concrete canonical module
`ω = Hom_A(R, A)`.  By Cohen's structure theorem (Stacks 032D) `R` is finite over a regular local
subring `A`; `R` is Cohen–Macaulay of the same dimension, so it is a maximal Cohen–Macaulay
`A`-module and therefore free.  Then `ω` is a free `A`-module of the same rank, and a faithful
rank-one `R`-module.  A maximal ideal `J ≅ ω` (Noetherian induction) lies in no principal prime
of the UFD `R`, and a determinant argument over the UFD `A` plus incomparability gives
`J = R`: `ω` is cyclic.  Reducing modulo a regular system of parameters of `A` (an
`R`-regular sequence), the pairing `(r, s) ↦ ψ(rs)` makes the socle of `R/𝔪_A R` one-dimensional,
so `R` has type one; the Cohen–Macaulay type-one criterion (mathlib PR #33380,
`isGroensteinLocalRing_tfae`) gives Gorenstein. -/

variable {R : Type u} [Ring R]

/-- **T_100350**: a Cohen–Macaulay (`PROP_000117`), complete local (`PROP_000143`), unique
factorization domain (`PROP_000114`) is Gorenstein (`PROP_000121`). -/
@[dart_ring_theorem]
theorem T_100350 :
    P_117 R ∧ P_143 R ∧ P_114 R → P_121 R :=
  fun ⟨h117, h143, h114⟩ => by
  obtain ⟨hcomm, hnoeth, hCM⟩ := h117
  let : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨_hcomm, hloc, hcomplete⟩ := h143
  obtain ⟨_hcomm, hdom, hufm⟩ := h114
  have : IsNoetherianRing R := hnoeth
  have : IsCohenMacaulayRing R := hCM
  have : IsLocalRing R := hloc
  have : IsAdicComplete (maximalIdeal R) R := hcomplete
  have : IsDomain R := hdom
  have : UniqueFactorizationMonoid R := hufm
  have : IsCohenMacaulayLocalRing R :=
    IsCohenMacaulayLocalRing.of_isLocalRing_of_isCohenMacaulayRing R
  have : IsGorensteinLocalRing R := FactorialGorenstein.isGorensteinLocalRing_of_ufd R
  exact ⟨hcomm, hnoeth, IsGorensteinRing.of_isGorensteinLocalRing R⟩

end DartLean
