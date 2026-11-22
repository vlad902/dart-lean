module

public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.RingProperties.P_166.Meta
public import DartLean.Slop.Rings.R_63.Def
public import DartLean.Slop.Idealization.TrivialExtensionOverInt

@[expose] public section

universe u

namespace DartLean

open TrivSqZeroExt

/-! # `RING_000063 = T(ℤ, ℤ(2^∞))` is a `?`-ring (`PROP_000175`)

DART records `PROP_000175` for `RING_000063` as a **directly-input** fact, with citation
`CITE_000550`.  All four clauses are verified here:

1. **arithmetical** — `TrivInt.arithCriterion_trivSqZeroExt`, via the elementwise Jensen/Fuchs
   criterion; the input is that `ℤ(2^∞)` is divisible and uniserial;
2. **a nonzero minimal prime `P`, uniserial** — `P = 0 ⋉ ℤ(2^∞)` squares to zero, hence lies in
   every prime; the ideals below it are the submodules of `ℤ(2^∞)`, a chain;
3. **`R ⧸ P` an `h`-local domain** — `R ⧸ P ≅ ℤ`, and `ℤ` is `h`-local
   (`isHLocal_hlIntWitness`);
4. **not local** — `3` and `-2` are both non-units.

This is the witness that refutes `METAPROP_000001`, `000002`, `000007` and `000009` for
`PROP_000175`; see `DartLean/Slop/RingProperties/P_175/Meta.lean`. -/

/-- **`T(ℤ, M)` is a `?`-ring** whenever `M` is a nonzero divisible uniserial `ℤ`-module. -/
theorem P_175_trivSqZeroExt {M : Type u} [AddCommGroup M] [Module ℤᵐᵒᵖ M]
    [IsCentralScalar ℤ M] [Nontrivial M]
    (hdiv : ∀ n : ℤ, n ≠ 0 → ∀ y : M, ∃ z, n • z = y)
    (hcmp : ∀ x y : M, (∃ n : ℤ, n • x = y) ∨ (∃ n : ℤ, n • y = x)) :
    P_175 (TrivSqZeroExt ℤ M) := by
  refine ⟨CommMagma.to_isCommutative,
    (P_159_iff_arithCriterion _).mpr (TrivInt.arithCriterion_trivSqZeroExt hdiv hcmp),
    ⟨kerIdeal ℤ M, TrivInt.kerIdeal_ne_bot, TrivInt.kerIdeal_isPrime,
      TrivInt.kerIdeal_le_of_isPrime, ?_, ?_, ?_⟩, TrivInt.not_isLocalRing⟩
  · intro I J hI hJ
    exact TrivInt.ideal_le_total_of_le_kerIdeal hcmp I J hI hJ
  · exact (Ideal.Quotient.isDomain_iff_prime _).mpr TrivInt.kerIdeal_isPrime
  · exact DartLean.IsHLocal.of_ringEquiv' (TrivInt.quotKerEquiv M).symm isHLocal_hlIntWitness

/-- **DART `RING_000063` satisfies `PROP_000175`** (`CITE_000550`, a directly-input fact). -/
@[dart_ring_property]
theorem P_175_R_63 : P_175 R_63.{u} :=
  P_175_trivSqZeroExt Pru2.PruferTwo.divisible Pru2.PruferTwo.cyclic_comparable

end DartLean
