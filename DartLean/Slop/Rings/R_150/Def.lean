module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import DartLean.Attributes

@[expose] public section

instance R_150_factPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

namespace DartLean

/-! # `RING_000150`: the 10-adic numbers

DART's `RING_000150` is the ring of formal power series `∑_{i=0}^∞ a_i · 10^i`, `a_i ∈
\{0,…,9\}` — the "10-adic numbers", i.e. `lim_n ℤ/10^nℤ`.

Since `10 = 2 · 5` with `gcd(2, 5) = 1`, the Chinese Remainder Theorem gives a ring isomorphism
`lim_n ℤ/10^nℤ ≅ (lim_n ℤ/2^nℤ) × (lim_n ℤ/5^nℤ) = ℤ_2 × ℤ_5`. Mathlib's `PadicInt` only supports
*prime* bases, so there is no bespoke "10-adic integers" type to match against; instead this CRT
decomposition into a product of the two existing `PadicInt` rings is used directly as the
formalized object, matching every property DART records for this ring (e.g. `PROP_000010`
"reduced", justified by DART as "product of two integral domains (2-adic and 5-adic integers)",
and `PROP_000024`/`PROP_000038`/`PROP_000066`/`PROP_000077`/`PROP_000100`, all justified the same
way — as facts about the *product* `ℤ_2 × ℤ_5`, not about a single uniform ring). -/
@[implicit_reducible]
noncomputable def R_150 := PadicInt 2 × PadicInt 5

noncomputable instance : CommRing R_150 := by unfold R_150; infer_instance

noncomputable instance : Nontrivial R_150 := by unfold R_150; infer_instance

attribute [dart_ring] R_150

end DartLean
