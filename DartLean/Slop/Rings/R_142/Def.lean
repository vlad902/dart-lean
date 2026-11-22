module

public import DartLean.Slop.Rings.R_93.Def
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

namespace DartLean

/-! # `RING_000142` — Kaplansky's right-not-left hereditary ring

DART: *let `S = R_93`.  The required ring is `R = S ⊗_ℚ S`.*

`R_93` is a `ℚ`-algebra (it is a `Subalgebra ℚ (Module.End ℚ (ℕ →₀ ℚ))`), so the tensor product is
Mathlib's `Algebra.TensorProduct` of two noncommutative `ℚ`-algebras, which carries a `Ring` and an
`Algebra ℚ` structure.

Nontriviality is not automatic from `Nontrivial R_93` in general, but is here: every `ℚ`-module is
flat and `algebraMap ℚ R_93` is injective (`ℚ` is a field, `R_93` is nontrivial). -/

/-- `RING_000142`: `R_93 ⊗_ℚ R_93`. -/
@[implicit_reducible]
noncomputable def R_142 := TensorProduct ℚ R_93 R_93

noncomputable instance : Ring R_142 := inferInstanceAs (Ring (TensorProduct ℚ R_93 R_93))

noncomputable instance : Algebra ℚ R_142 :=
  inferInstanceAs (Algebra ℚ (TensorProduct ℚ R_93 R_93))

instance : Module.Flat ℚ R_93 := Module.Flat.of_free

instance : Nontrivial R_142 :=
  haveI : Nontrivial (TensorProduct ℚ R_93 R_93) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left ℚ R_93 R_93
      (algebraMap ℚ R_93).injective
  inferInstanceAs (Nontrivial (TensorProduct ℚ R_93 R_93))

/-- The two `ℚ`-algebra embeddings of `R_93` into `R_142`. -/
noncomputable def R_142.includeLeft : R_93 →ₐ[ℚ] R_142 :=
  Algebra.TensorProduct.includeLeft

noncomputable def R_142.includeRight : R_93 →ₐ[ℚ] R_142 :=
  Algebra.TensorProduct.includeRight

attribute [dart_ring] R_142

end DartLean
