module

public import DartLean.Slop.Injectivity.SimpleInjectiveGorenstein
public import DartLean.Slop.Framework.AntiAutomorphic
public import DartLean.Slop.RingProperties.P_162.Meta
public import DartLean.Slop.RingProperties.P_121.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100422` — a Gorenstein ring is simple-injective

**Citation.**  None (no published source identified; `citation: []`).

**Proof** (`SimpleInjectiveGorenstein.P_107_left_of_isGorensteinRing`).  The formal proof differs
from the entry's sketch: it does not split `R` into QF factors and a zero-socle factor.  For
`f : T → R` with simple image `R s ≅ R/𝔪`, `𝔪 = ann s` is an associated prime; `R_𝔪` is
Gorenstein local hence Cohen–Macaulay (mathlib PR #33379), so its maximal ideal, being
associated, is minimal and `dim R_𝔪 = 0 = injdim R_𝔪`, i.e. `R_𝔪` is self-injective.  An
injective `R_𝔪`-module is injective over `R` (Baer, via `S⁻¹T`), so `T → R → R_𝔪` is
multiplication by some `c/u`; one `v ∉ 𝔪` kills the kernel of `R → R_𝔪` (Noetherian), and
inverting `v u` modulo `𝔪` on the `R/𝔪`-vector space `R s` gives `f = (· * c')`.

**Statement vs. entry.**  Same as the entry.  The proof only uses that `R_𝔪` is Gorenstein for the
maximal ideals `𝔪` that are associated primes of `R` (not DaRT-statable). -/

variable {R : Type u} [Ring R]

/-- **T_100422**: a (Noetherian, commutative) Gorenstein ring is simple-injective on both sides. -/
@[dart_ring_theorem]
theorem T_100422 (h : P_121 R) : P_107.left R ∧ P_107.right R := by
  obtain ⟨hcomm, hnoeth, hG⟩ := h
  have hl : P_107.left R := by
    let : CommRing R := IsMulCommutative.instCommRing
    have : IsNoetherianRing R := hnoeth
    have : IsGorensteinRing R := hG
    exact SimpleInjectiveGorenstein.P_107_left_of_isGorensteinRing
  exact ⟨hl,
    (RingProperty.left_iff_right_of_antiAutomorphic (P_162_of_isMulCommutative R hcomm)).mp hl⟩

end DartLean
