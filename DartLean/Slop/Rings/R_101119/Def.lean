module

public import DartLean.Slop.Rings.R_108.Def
public import Mathlib.Order.Filter.Germ.Basic

@[expose] public section

/-! # R_101119: the countable ultrapower of the Koifman–Cozzens domain

This ring has no DaRT `RING` id.

`T = RING_000108 = k[y; D]` (`R_108`, `k` a universal differential field of characteristic `0`,
`y a = a y + D(a)`), `𝒰` a non-principal ultrafilter on `ℕ`, and `R_101119 = T^ℕ/𝒰`, the ring of
germs of sequences `ℕ → T` along `𝒰` (`Filter.Germ`, with the pointwise ring structure). Both `k`
and `𝒰` are free parameters (`R_101119.Param`); "non-principal" is `𝒰 ≤ cofinite`. -/

namespace DartLean

universe u

/-- The parameters of `R_101119`: a universal differential field (the parameter of `R_108`) and a
non-principal ultrafilter on `ℕ`. -/
structure R_101119.Param where
  /-- The universal differential field `k` of `RING_000108`. -/
  prm : R_108.Param.{u}
  /-- The ultrafilter. -/
  𝒰 : Ultrafilter ℕ
  /-- `𝒰` is non-principal. -/
  free : (𝒰 : Filter ℕ) ≤ Filter.cofinite

/-- Vacuity guard: the family is nonempty. -/
instance R_101119.Param.nonempty : Nonempty R_101119.Param.{u} :=
  ⟨⟨Classical.choice R_108.Param.nonempty, Filter.hyperfilter ℕ, Filter.hyperfilter_le_cofinite⟩⟩

/-- **R_101119**: the ultrapower `R_108^ℕ/𝒰`. -/
@[implicit_reducible]
def R_101119 (p : R_101119.Param.{u}) : Type u := (p.𝒰 : Filter ℕ).Germ (R_108 p.prm)

variable (p : R_101119.Param.{u})

noncomputable instance : Ring (R_101119 p) :=
  inferInstanceAs (Ring ((p.𝒰 : Filter ℕ).Germ (R_108 p.prm)))

instance : Nontrivial (R_101119 p) :=
  inferInstanceAs (Nontrivial ((p.𝒰 : Filter ℕ).Germ (R_108 p.prm)))

end DartLean
