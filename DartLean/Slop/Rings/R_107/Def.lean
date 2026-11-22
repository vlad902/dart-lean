module

public import Mathlib.Analysis.Real.Hyperreal
public import DartLean.Attributes
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

open Cardinal Filter

namespace DartLean

/-! # DART `RING_000107`: the hyperreals `*ℝ`

DaRT's description, verbatim:

> *"Let `S = ∏_{i ∈ ℕ} ℝ`, and let `T` be the ideal of sequences of finite support.  Select a
> maximal ideal `M` of `S` containing `T`.  The hyperreals can be realized as the quotient ring
> `R = S/T`."*  (The last `T` is evidently a typo for `M`: `S/T` is not a field.)

**The free parameter is `M`.**  The maximal ideals of `S = ∏ ℝ` are exactly the ideals
`M_U = {a | {i | a i = 0} ∈ U}` for ultrafilters `U` on `ℕ`, with `S/M_U` the ultrapower
`ℝ^ℕ/U = Filter.Germ U ℝ`; and `T ⊆ M_U` says precisely that every cofinite set lies in `U`, i.e.
`U ≤ cofinite` (`U` non-principal).  So `R_107` is the family of ultrapowers `ℝ^ℕ/U` over the
non-principal ultrafilters `U`, indexed by `R_107.Param`.

This cannot be pinned to Mathlib's `Hyperreal` (= the ultrapower by the particular `hyperfilter ℕ`)
without a ZFC-independent hypothesis: all such ultrapowers are isomorphic (as `ℵ₁`-saturated real
closed fields of size `𝔠`) under CH, but it is consistent with `¬CH` that two of them are not.
Mathlib's `Hyperreal` is the `R_107.Param.hyperreal` member. -/

/-- DaRT's free parameter for `RING_000107`: the maximal ideal `M ⊇ T` of `∏_{i ∈ ℕ} ℝ`, encoded by
the ultrafilter `U` with `M = {a | {i | a i = 0} ∈ U}`. -/
structure R_107.Param where
  /-- The ultrafilter on `ℕ`. -/
  U : Ultrafilter ℕ
  /-- `M ⊇ T`: every cofinite set is in `U` (`U` is non-principal). -/
  le_cofinite : (U : Filter ℕ) ≤ Filter.cofinite

/-- The member given by Mathlib's `hyperfilter`; `R_107 R_107.Param.hyperreal` is literally
Mathlib's `Hyperreal`. -/
noncomputable def R_107.Param.hyperreal : R_107.Param := ⟨hyperfilter ℕ, hyperfilter_le_cofinite⟩

/-- Vacuity guard: an empty `Param` would make every cell about `R_107` vacuously true. -/
instance R_107.Param.nonempty : Nonempty R_107.Param := ⟨R_107.Param.hyperreal⟩

/-- **DART `RING_000107`**: the ultrapower `ℝ^ℕ/U` for a non-principal ultrafilter `U`. -/
@[implicit_reducible]
noncomputable def R_107 (prm : R_107.Param) : Type := Filter.Germ (prm.U : Filter ℕ) ℝ

noncomputable instance (prm : R_107.Param) : Field (R_107 prm) := by unfold R_107; infer_instance

/-- The Mathlib-`hyperfilter` member is Mathlib's `Hyperreal`. -/
theorem R_107_hyperreal_eq : R_107 R_107.Param.hyperreal = Hyperreal := rfl

attribute [dart_ring] R_107

end DartLean
