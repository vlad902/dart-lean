module

public import DartLean.Slop.Idealization.TrivialExtensionOverInt
public import Mathlib.Data.DFinsupp.Encodable
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

open TrivSqZeroExt

/-! # `RING_000043` — the Kasch, not semilocal ring

DART: *let `M` be the direct sum of `ℤ/pᵢℤ` where `pᵢ` is the `i`'th prime.  The ring `R` is the
trivial extension `T(ℤ, M)` of `M` by `ℤ`.*

So `R_43 = ℤ ⋉ (⨁_{p prime} ℤ/pℤ)`, Mathlib's `TrivSqZeroExt ℤ R_43M`.  DART records no subsets
for this ring; the recorded dimensions are cardinality `ℵ₀` (`R_43_card_eq`), composition length
`∞`, and classical Krull dimension `1` (`R_43_krullDim_eq`) — the square-zero ideal `0 ⋉ M`
is nil, so `Spec R_43 ≅ Spec ℤ`.

The general trivial-extension-over-`ℤ` API lives in
`DartLean/Slop/Idealization/TrivialExtensionOverInt.lean`, and the Krull-dimension step reuses
`ringKrullDim_quotient_of_le_nilradical` from `DartLean/Slop/Dimension/KrullDimNilKernel.lean`.
-/

/-! ### The module `M = ⨁_{p prime} ℤ/pℤ` -/

instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.property.ne_zero⟩

/-- The module of DART's `RING_000043`: `⨁_{p prime} ℤ/pℤ`.  A `def`, not an `abbrev`, so that
the `Module ℤᵐᵒᵖ` and `IsCentralScalar ℤ` instances that `TrivSqZeroExt ℤ _` needs are attached
here and nowhere else. -/
def R_43M : Type := DirectSum Nat.Primes fun p => ZMod (p : ℕ)

namespace R_43M

instance : AddCommGroup R_43M :=
  inferInstanceAs (AddCommGroup (DirectSum Nat.Primes fun p => ZMod (p : ℕ)))

instance : Countable R_43M :=
  inferInstanceAs (Countable (Π₀ p : Nat.Primes, ZMod (p : ℕ)))

/-- The prime `2`, as an element of `Nat.Primes`. -/
def primeTwo : Nat.Primes := Subtype.mk 2 Nat.prime_two

/-- The element of `⨁_p ℤ/pℤ` supported at the single prime `p`. -/
def single (p : Nat.Primes) (x : ZMod (p : ℕ)) : R_43M :=
  DirectSum.of (fun p : Nat.Primes => ZMod (p : ℕ)) p x

theorem single_eq_zero_iff {p : Nat.Primes} {x : ZMod (p : ℕ)} : single p x = 0 ↔ x = 0 := by
  rw [single, DirectSum.of, DFinsupp.singleAddHom_apply]
  exact DFinsupp.single_eq_zero

instance : Nontrivial R_43M := by
  refine ⟨single primeTwo 1, 0, ?_⟩
  rw [Ne, single_eq_zero_iff]
  decide

noncomputable instance : Module ℤᵐᵒᵖ R_43M :=
  Module.compHom _ ((RingEquiv.toOpposite ℤ).symm : ℤᵐᵒᵖ →+* ℤ)

instance : IsCentralScalar ℤ R_43M := ⟨fun _ _ => rfl⟩

end R_43M

/-! ### The ring -/

/-- **DART's `RING_000043`**: the trivial extension `T(ℤ, ⨁_p ℤ/pℤ)`. -/
@[implicit_reducible]
noncomputable def R_43 := TrivSqZeroExt ℤ R_43M

noncomputable instance : CommRing R_43 := inferInstanceAs (CommRing (TrivSqZeroExt ℤ R_43M))

instance : Nontrivial R_43 := inferInstanceAs (Nontrivial (TrivSqZeroExt ℤ R_43M))

instance : Countable R_43 := inferInstanceAs (Countable (ℤ × R_43M))

instance : Infinite R_43 := inferInstanceAs (Infinite (ℤ × R_43M))

/-- The square-zero ideal `0 ⋉ M` of `R_43` consists of nilpotents. -/
theorem R_43_kerIdeal_le_nilradical :
    (kerIdeal ℤ R_43M : Ideal (TrivSqZeroExt ℤ R_43M)) ≤ nilradical (TrivSqZeroExt ℤ R_43M) := by
  intro x hx
  refine ⟨2, ?_⟩
  have hfst : (TrivSqZeroExt.fst x : ℤ) = 0 := TrivInt.mem_kerIdeal_iff_fst.mp hx
  rw [sq]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_mul, hfst, zero_mul, TrivSqZeroExt.fst_zero]
  · rw [TrivSqZeroExt.snd_mul, hfst, zero_smul, MulOpposite.op_zero, zero_smul, add_zero,
      TrivSqZeroExt.snd_zero]

/-- `R_43` is commutative — DART's `is_commutative = true` (`PROP_000001`). -/
theorem R_43_mul_comm (x y : R_43) : x * y = y * x := mul_comm x y

attribute [dart_ring] R_43

end DartLean
