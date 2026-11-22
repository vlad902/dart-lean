module

public import DartLean.Slop.PowerSeries.CoeffFiniteSubring
public import DartLean.Slop.Fields.ImperfectField
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import DartLean.Attributes

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000129`: a Noetherian ring that is neither Grothendieck nor Nagata

DaRT: *Let `k` be a field of characteristic `p > 0` such that `[k : kᵖ] = ∞`.  Let `A = k[[x]]`.
The required ring is the subring `R` of elements of `A` of the form `∑₀^∞ kᵢxⁱ` satisfying
`[kᵖ(k₀, k₁, k₂, …) : kᵖ] < ∞`.*

`(p, k)` is a **material** parameter, collected in `R_129.Param`, and the ring is an explicit
function of an arbitrary `prm : R_129.Param` — every cell about it is stated for an arbitrary
`prm`.  `R_129.Param.nonempty`'s witness is `p = 2`, `k = 𝔽₂(t₀, t₁, …)` (`DartLean/Slop/Fields/ImperfectField.lean`),
but nothing below unfolds it.

`kᵖ` is `(frobenius k p).fieldRange`, and the defining condition `[kᵖ(k₀, k₁, …) : kᵖ] < ∞` is
`CoeffFinite` of `DartLean/Slop/PowerSeries/CoeffFiniteSubring.lean`, which is also where the proof that these power
series form a subring lives (shared with `RING_000137`). -/

/-- DaRT's free parameter for `RING_000129`: a prime `p` and a field `k` of characteristic `p`
with `[k : kᵖ] = ∞`. -/
structure R_129.Param where
  /-- The characteristic. -/
  p : ℕ
  [pp : Fact p.Prime]
  /-- The base field. -/
  k : Type u
  [field : Field k]
  [char : CharP k p]
  /-- `[k : kᵖ] = ∞`. -/
  infinite_index : ¬ FiniteDimensional ↥(frobenius k p).fieldRange k

attribute [instance] R_129.Param.pp R_129.Param.field R_129.Param.char

/-- Vacuity guard: an empty `Param` would make every cell about `R_129` vacuously true.  The
witness is `p = 2` and `k = 𝔽₂(t₀, t₁, t₂, …)`, whose squares have infinite index. -/
instance R_129.Param.nonempty : Nonempty R_129.Param.{u} :=
  ⟨{ p := 2
     k := ImperfectField.{u}
     infinite_index := not_finiteDimensional_imperfectField.{u} }⟩

/-- The base field `k`. -/
abbrev R_129K (prm : R_129.Param.{u}) : Type u := prm.k

/-- `kᵖ ⊆ k`, the subfield of `p`-th powers. -/
noncomputable abbrev R_129Pth (prm : R_129.Param.{u}) : Subfield (R_129K prm) :=
  (frobenius (R_129K prm) prm.p).fieldRange

/-- `A = k[[x]]`. -/
abbrev R_129A (prm : R_129.Param.{u}) : Type u := PowerSeries (R_129K prm)

/-- **DART `RING_000129`**: the subring of `k[[x]]` of those `∑ kᵢxⁱ` with
`[kᵖ(k₀, k₁, …) : kᵖ] < ∞`. -/
@[implicit_reducible]
noncomputable def R_129 (prm : R_129.Param.{u}) : Type u :=
  ↥(coeffFiniteSubring (K := R_129K prm) ↥(R_129Pth prm))

noncomputable instance (prm : R_129.Param.{u}) : CommRing (R_129 prm) :=
  inferInstanceAs (CommRing ↥(coeffFiniteSubring (K := R_129K prm) ↥(R_129Pth prm)))

instance (prm : R_129.Param.{u}) : Nontrivial (R_129 prm) :=
  inferInstanceAs (Nontrivial ↥(coeffFiniteSubring (K := R_129K prm) ↥(R_129Pth prm)))

noncomputable instance (prm : R_129.Param.{u}) : IsDomain (R_129 prm) :=
  inferInstanceAs (IsDomain ↥(coeffFiniteSubring (K := R_129K prm) ↥(R_129Pth prm)))

/-- `R_129` really is a subring of `A = k[[x]]`, membership in it being DaRT's condition. -/
theorem mem_R_129 (prm : R_129.Param.{u}) {f : R_129A prm} :
    f ∈ coeffFiniteSubring (K := R_129K prm) ↥(R_129Pth prm) ↔ CoeffFinite ↥(R_129Pth prm) f :=
  Iff.rfl

/-- `x ∈ R`. -/
theorem X_mem_R_129 (prm : R_129.Param.{u}) : (PowerSeries.X : R_129A prm) ∈
    coeffFiniteSubring (K := R_129K prm) ↥(R_129Pth prm) :=
  X_mem_coeffFiniteSubring

attribute [dart_ring] R_129

end DartLean
