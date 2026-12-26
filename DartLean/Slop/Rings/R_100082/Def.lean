module

public import DartLean.Slop.Products.PiBooleanProducts
public import Mathlib.LinearAlgebra.Matrix.Action

@[expose] public section

/-! # `R_100082`: `∏_{n≥1} Mat_n(𝔽₂)`

`R_100082 = ∏ᵢ Mat_{i+1}(𝔽₂)`, an arbitrary product of simple Artinian rings, together with the
"diagonal" module `Wv = ∏ᵢ 𝔽₂^{i+1}` on which it acts coordinatewise.  Every factor is semisimple,
but the product is neither a left V ring nor left FPF (`Properties.lean`); this refutes `MP_6` for
`P_75` and `P_79`. -/

universe u

namespace DartLean

open Matrix

namespace R_100082

/-- The base field `𝔽₂`, in `Type u`. -/
abbrev Fld : Type u := F2Witness.{u}

/-- The index type `ℕ`, in `Type u`. -/
abbrev Ix : Type u := BoolIndex.{u}

/-- The dimension used at coordinate `i` — always positive. -/
def dm (i : Ix.{u}) : ℕ := i.down + 1

theorem dm_pos (i : Ix.{u}) : 0 < dm i := Nat.succ_pos _

/-- The `i`-th vector space `𝔽₂^{i+1}`. -/
abbrev Vec (i : Ix.{u}) : Type u := Fin (dm i) → Fld.{u}

/-- The `i`-th ring `Mat_{i+1}(𝔽₂)`. -/
abbrev Rg (i : Ix.{u}) : Type u := Matrix (Fin (dm i)) (Fin (dm i)) Fld.{u}

end R_100082

/-- Ring `R_100082`: the product ring `∏ᵢ Mat_{i+1}(𝔽₂)`. -/
abbrev R_100082 : Type u := ∀ i : R_100082.Ix.{u}, R_100082.Rg.{u} i

namespace R_100082

instance : Nontrivial R_100082.{u} :=
  have (i : Ix.{u}) : Nonempty (Fin (dm i)) := ⟨⟨0, dm_pos i⟩⟩
  inferInstance

/-- The product module `∏ᵢ 𝔽₂^{i+1}`. -/
abbrev Wv : Type u := ∀ i : Ix.{u}, Vec.{u} i

/-- The action of `R_100082` on `Wv` is coordinatewise matrix-vector multiplication. -/
theorem smul_apply (a : R_100082.{u}) (v : Wv.{u}) (i : Ix.{u}) : (a • v) i = a i *ᵥ v i := rfl

theorem Fld.eq_one_of_ne_zero {x : Fld.{u}} (h : x ≠ 0) : x = 1 := by
  revert h
  revert x
  decide

end R_100082

end DartLean
