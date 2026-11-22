module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Data.Rat.Encodable
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import DartLean.Attributes
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

open MvPowerSeries

namespace DartLean

universe u

/-! # DART `RING_000149`: `k[[x, y]]/(x², xy)`

DaRT: *`k[[x,y]]/(x^2,xy)` where `k` is a countably infinite field.*

`k` is a free parameter, so `R_149` is an explicit function of `R_149.Param`; nothing below
unfolds `R_149.Param.nonempty`'s witness `ℚ`.  `k[[x,y]]` is `MvPowerSeries (Fin 2) k` with
`x = X 0`, `y = X 1`, and the defining ideal
`I_149 = (x², xy)` is the same one as for `RING_000090 = ℚ[x,y]/(x², xy)`
(`Rings/R_90/Def.lean`), of which this ring is the power-series analogue. -/

/-- DaRT's free parameter for `RING_000149`: a **countably infinite field** `k`. -/
structure R_149.Param where
  /-- The underlying field. -/
  k : Type u
  [field : Field k]
  [countable : Countable k]
  [infinite : Infinite k]

attribute [instance] R_149.Param.field R_149.Param.countable R_149.Param.infinite

/-- Vacuity guard: an empty `Param` would make every cell about `R_149` vacuously true.  The
witness is `ℚ`, lifted into `Type u`. -/
instance R_149.Param.nonempty : Nonempty R_149.Param.{u} := ⟨{ k := ULift.{u} ℚ }⟩

/-- `k[[x, y]]`, the ring of formal power series in two commuting variables over `k`. -/
abbrev R_149Series (prm : R_149.Param.{u}) : Type u := MvPowerSeries (Fin 2) prm.k

/-- The defining ideal `(x², xy) ⊆ k[[x, y]]`. -/
noncomputable def I_149 (prm : R_149.Param.{u}) : Ideal (R_149Series prm) :=
  Ideal.span {X 0 ^ 2, X 0 * X 1}

theorem I_149_le_ker_constantCoeff (prm : R_149.Param.{u}) :
    I_149 prm ≤ RingHom.ker (constantCoeff : R_149Series prm →+* prm.k) := by
  rw [I_149, Ideal.span_le]
  rintro f (rfl | rfl) <;> simp [RingHom.mem_ker]

theorem I_149_ne_top (prm : R_149.Param.{u}) : I_149 prm ≠ ⊤ := by
  intro h
  have h1 : (1 : R_149Series prm) ∈ I_149 prm := h ▸ Submodule.mem_top
  have := I_149_le_ker_constantCoeff prm h1
  simp [RingHom.mem_ker] at this

/-- **DART `RING_000149`**: `k[[x, y]]/(x², xy)` for a countably infinite field `k`. -/
@[implicit_reducible]
noncomputable def R_149 (prm : R_149.Param.{u}) : Type u := R_149Series prm ⧸ I_149 prm

noncomputable instance (prm : R_149.Param.{u}) : CommRing (R_149 prm) :=
  inferInstanceAs (CommRing (R_149Series prm ⧸ I_149 prm))

instance (prm : R_149.Param.{u}) : Nontrivial (R_149 prm) :=
  Ideal.Quotient.nontrivial_iff.mpr (I_149_ne_top prm)

/-- The residue map `k[[x, y]] → R_149`. -/
noncomputable def π_149 (prm : R_149.Param.{u}) : R_149Series prm →+* R_149 prm :=
  Ideal.Quotient.mk (I_149 prm)

theorem π_149_surjective (prm : R_149.Param.{u}) : Function.Surjective (π_149 prm) :=
  Ideal.Quotient.mk_surjective

theorem π_149_eq_zero_iff (prm : R_149.Param.{u}) {f : R_149Series prm} :
    π_149 prm f = 0 ↔ f ∈ I_149 prm :=
  Ideal.Quotient.eq_zero_iff_mem

attribute [dart_ring] R_149

end DartLean
