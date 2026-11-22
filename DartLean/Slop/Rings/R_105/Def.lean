module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import DartLean.Attributes
public import TauCeti.Data.Nat.Prime.Basic

@[expose] public section

namespace DartLean

/-! # `RING_000105`: `Ẑ`, the profinite completion of the integers

DART's `RING_000105` is `Ẑ = lim_{n} ℤ/nℤ` (inverse limit over the divisibility order on `ℕ`),
"or alternatively, the product ring of all `p`-adic integers for every prime `p`" — DART states
both characterizations and they agree (the standard theorem `Ẑ ≅ ∏_p ℤ_p`, by CRT taking the
inverse limit over `n = ∏ pᵏ` apart into its prime-power factors, exactly as done at smaller scale
for `RING_000150` (the `10`-adics, `= ℤ_2 × ℤ_5`) in `DartLean/Slop/Rings/R_150/Def.lean`).

Exactly as for `R_150`, the *product* characterization is used directly as the
formalized object: `R_105 := ∀ p : Nat.Primes, PadicInt p`, the (infinite) product of `PadicInt p`
over every prime `p`, using Mathlib's `Nat.Primes := {p : ℕ // p.Prime}` as the index type. -/

/-- DART's `RING_000105`: `Ẑ`, the profinite completion of `ℤ`, realized as `∏_p ℤ_p` (the
product of the `p`-adic integers over every prime `p`) — DART's own second characterization. -/
@[implicit_reducible]
def R_105 : Type := ∀ p : Nat.Primes, PadicInt (p : ℕ)

noncomputable instance : CommRing R_105 := by unfold R_105; infer_instance

noncomputable instance : Nontrivial R_105 := by unfold R_105; infer_instance

attribute [dart_ring] R_105

end DartLean
