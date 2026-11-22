module

public import DartLean.Slop.Modules.PruferTwoGroup
public import DartLean.Attributes
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

universe u

namespace DartLean

open TrivSqZeroExt

/-! # `RING_000063`: `T(ℤ, ℤ(2^∞))`

DART's "finitely cogenerated, not semilocal ring" is the **trivial extension** of `ℤ` by the
Prüfer `2`-group,

```
R_63 = T(ℤ, ℤ(2^∞)) = ℤ ⋉ (ℚ ⧸ ℤ_(2)),      (a, m)(a', m') = (a a', a m' + a' m).
```

The module `ℤ(2^∞)` is `DartLean/Slop/Modules/PruferTwoGroup.lean`'s `Pru2.PruferTwo` (a `ULift` so the
whole ring lives in `Type u`, as the metaproperty statements require), and the ring-theoretic
facts are proved for a general divisible uniserial `M` in
`DartLean/Slop/Idealization/TrivialExtensionOverInt.lean`.

DART records `PROP_000175` ("?-ring") for this ring as a **directly-input** fact
(`CITE_000550`); that is proved in `P_175.lean`, and it is the witness that refutes
`METAPROP_000001`/`000002`/`000007`/`000009` for `PROP_000175`
(`DartLean/Slop/RingProperties/P_175/Meta.lean`). -/

/-- **DART `RING_000063`**, the trivial extension `T(ℤ, ℤ(2^∞))`. -/
@[implicit_reducible]
def R_63 : Type u := TrivSqZeroExt ℤ (Pru2.PruferTwo.{u})

noncomputable instance : CommRing R_63.{u} :=
  inferInstanceAs (CommRing (TrivSqZeroExt ℤ Pru2.PruferTwo.{u}))

instance : Nontrivial R_63.{u} :=
  inferInstanceAs (Nontrivial (TrivSqZeroExt ℤ Pru2.PruferTwo.{u}))

attribute [dart_ring] R_63

end DartLean
