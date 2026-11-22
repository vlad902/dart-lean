module

public import DartLean.Slop.Rings.R_37.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Rings.R_37.EntireKrullDim
public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.Rings.R_37.P_68
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Analysis.Complex.Cardinality

@[expose] public section

open Complex Cardinal

namespace DartLean

/-- The identity function, as an entire function. -/
def R_37_id : R_37 := ⟨fun z => z, differentiable_id⟩

/-- `R_37` is not a field: `z ↦ z` is nonzero but not a unit. -/
theorem R_37_not_isField : ¬ IsField R_37 := by
  intro hfield
  have hne : R_37_id ≠ 0 := by
    intro h
    have := (R_37.eq_zero_iff.mp h) 1
    simp [R_37_id] at this
  obtain ⟨g, hg⟩ := hfield.mul_inv_cancel hne
  exact R_37.apply_ne_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨g, hg⟩) 0 rfl

/-- **DART's recorded cardinality `𝔠` for `RING_000037`.**  An entire function is continuous,
hence determined by its restriction to a countable dense subset of `ℂ`, so `|R_37| ≤ 𝔠 ^ ℵ₀ = 𝔠`;
and the constants give `𝔠 ≤ |R_37|`. -/
@[dart_ring_fact]
theorem R_37_card_eq : Cardinal.mk R_37 = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense ℂ
    have hinj : Function.Injective (fun f : R_37 => fun z : D => (f : ℂ → ℂ) z) := by
      intro f g h
      refine Subtype.ext ?_
      refine Continuous.ext_on hDdense (R_37.differentiable f).continuous
        (R_37.differentiable g).continuous ?_
      intro z hz
      exact congrFun h ⟨z, hz⟩
    have hD : Cardinal.mk D ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hDcount
    calc Cardinal.mk R_37 ≤ Cardinal.mk (D → ℂ) := Cardinal.mk_le_of_injective hinj
      _ = Cardinal.continuum ^ Cardinal.mk D := by
          rw [Cardinal.mk_arrow, Cardinal.mk_complex, Cardinal.lift_id, Cardinal.lift_id]
      _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
          Cardinal.power_le_power_left Cardinal.continuum_ne_zero hD
      _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
  · calc Cardinal.continuum = Cardinal.mk ℂ := Cardinal.mk_complex.symm
      _ ≤ Cardinal.mk R_37 := Cardinal.mk_le_of_injective R_37_const_injective

/-- DART's `DIM_000002` (composition length) for `RING_000037` (entire functions on `ℂ`): `∞`.
The ring is a domain (`instIsDomainR_37`) and `z ↦ z` is a nonzero non-unit (it vanishes at `0`,
while a unit vanishes nowhere), so the ring is not Artinian. -/
@[dart_ring_fact]
theorem R_37_length_eq : Module.length R_37 R_37 = ⊤ := by
  refine length_self_eq_top_of_isDomain (x := R_37_id) ?_ ?_
  · intro h
    have := congrArg (fun f : R_37 => (f : ℂ → ℂ) 1) h
    simp [R_37_id] at this
  · intro h
    exact R_37.apply_ne_zero_of_isUnit h 0 (by simp [R_37_id])

/-- DART's `DIM_000002` (composition length) for `RING_000037`, **right** value: `∞`.
`R_37` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_37_length_op_eq : Module.length R_37ᵐᵒᵖ R_37ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_37]; exact R_37_length_eq

/-- DART's `DIM_000001` (Krull dimension) for `RING_000037` (entire functions on `ℂ`): recorded
as `≥ 𝔠`, which this repo spells `= ⊤`.  Classical (Henriksen, *On the ideal structure of the
ring of entire functions*, Pacific J. Math. **2** (1952) 179–184, and *On the prime ideals of the
ring of entire functions*, Pacific J. Math. **3** (1953) 711–720).  The proof, in
`DartLean/Slop/Rings/R_37/EntireKrullDim.lean`, samples the vanishing orders at the integers `1, 2, 3, …`
to get an `ℕ`-indexed family of valuations on `R_37`, compares order profiles along a free
ultrafilter on `ℕ` to manufacture an infinite strictly decreasing chain of primes
(`ringKrullDim_eq_top_of_orderValuation`), and feeds it the Weierstrass factorization theorem to
realize the profiles `n ↦ n ^ k`. -/
@[dart_ring_fact]
theorem R_37_krullDim_eq : ringClassicalKrullDim R_37 = ⊤ :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (ringKrullDim_R_37_eq_top)

/-- DART's `DIM_000001` (Krull dimension) for `RING_000037`, **right** value: `≥ 𝔠`, i.e. `⊤`.
`R_37` is commutative, so it is isomorphic to its opposite (`RingEquiv.toOpposite`) and DART's
two cells agree. -/
@[dart_ring_fact]
theorem R_37_krullDim_op_eq : ringClassicalKrullDim R_37ᵐᵒᵖ = ⊤ := by
  rw [ringClassicalKrullDim_op]
  exact R_37_krullDim_eq

/-! ### `DIM_000005` (weak global dimension)

`R_37` is a **Bézout domain** (`P_68_left_R_37`, Helmer 1940) that is not a field
(`R_37_not_isField`: `z ↦ z` is a nonzero non-unit), so its weak global dimension is exactly
`1`: `≤ 1` because over a Bézout domain every torsion-free module is flat
(`weakGlobalDim_le_one_of_isBezout`, Stacks 0539), and `≠ 0` because a commutative domain of
weak dimension `0` is von Neumann regular, hence a field.

The *global* dimension route is unavailable: `R_37` is not Noetherian (`not_P_66_left_R_37`
exhibits a non-principal — indeed non-finitely-generated — ideal), so it is not hereditary.
Both DART cells are `1`, `R_37` being commutative.
-/

/-- DART's `DIM_000005` (weak global dimension) for `RING_000037`: **`1`**, left cell. -/
@[dart_ring_fact]
theorem R_37_weakGlobalDim_eq : weakGlobalDim R_37 = 1 :=
  weakGlobalDim_eq_one_of_isBezout_of_not_isField R_37 R_37_not_isField

/-- DART's `DIM_000005` (weak global dimension) for `RING_000037`: **`1`**, right cell. -/
@[dart_ring_fact]
theorem R_37_weakGlobalDim_op_eq : weakGlobalDim R_37ᵐᵒᵖ = 1 := by
  obtain ⟨hdom, hbez⟩ := P_68_right_R_37
  exact weakGlobalDim_eq_one_of_isBezout_of_not_isField R_37ᵐᵒᵖ
    (fun h => R_37_not_isField ((RingEquiv.toOpposite R_37).toMulEquiv.isField h))

end DartLean
