module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import DartLean.Attributes

@[expose] public section

open NumberField IsDedekindDomain

namespace DartLean

-- `RING_000151` is `𝔸_ℚ`, the adele ring of `ℚ`. Mathlib's `AdeleRing R K` (for `R` a Dedekind
-- domain with fraction field `K`) is designed exactly for the instantiation `AdeleRing ℤ ℚ`
-- (its docstring calls this out explicitly), defined as
-- `InfiniteAdeleRing K × FiniteAdeleRing R K` with a derived `CommRing` instance.
@[implicit_reducible]
def R_151 := AdeleRing ℤ ℚ

noncomputable instance : CommRing R_151 := inferInstanceAs (CommRing (AdeleRing ℤ ℚ))

instance : Nontrivial R_151 :=
  -- Its infinite adele ring factor is a product of fields over a nonempty set of places.
  (RingHom.fst (NumberField.InfiniteAdeleRing ℚ) _ :
    AdeleRing ℤ ℚ →+* NumberField.InfiniteAdeleRing ℚ).domain_nontrivial

attribute [dart_ring] R_151

end DartLean
