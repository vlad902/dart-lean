module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import DartLean.Attributes
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraF2CentralInvolution

@[expose] public section

namespace DartLean

/-- `RING_000218` is `𝔽₂[D₄]`, the group algebra over `𝔽₂` of the dihedral group of order `8`
(Mathlib's `DihedralGroup 4`, the symmetries of a square). -/
@[implicit_reducible]
def R_218 := MonoidAlgebra (ZMod 2) (DihedralGroup 4)

noncomputable instance : Ring R_218 := by unfold R_218; exact MonoidAlgebra.ring

instance : Nontrivial R_218 :=
  inferInstanceAs (Nontrivial (MonoidAlgebra (ZMod 2) (DihedralGroup 4)))

noncomputable instance : Fintype R_218 := by
  dsimp [R_218]
  exact Fintype.ofEquiv (DihedralGroup 4 →₀ ZMod 2)
    ⟨MonoidAlgebra.ofCoeff, MonoidAlgebra.coeff, fun _ => rfl, fun _ => rfl⟩

attribute [dart_ring] R_218

namespace R_218.Aux

open DihedralGroup

/-! ### `D₄` modulo its centre

`Z(D₄) = {1, r²}`, `D₄/Z(D₄) ≅ C₂ × C₂`, so every square and every commutator lies in
`{1, r²}`; this is the input to `GroupAlgebraF2` (`GroupAlgebraF2CentralInvolution.lean`),
which makes `𝔽₂[D₄]` local with nil augmentation ideal. -/

/-- The central involution `r²` of `D₄`. -/
def z : DihedralGroup 4 := r 2

/-- `D₄` with its central involution `r²`. -/
def data : GroupAlgebraF2.CentralInvolutionData (DihedralGroup 4) where
  z := z
  z_mul_comm := by decide
  z_mul_z := by decide
  mul_self_cases := by decide
  mul_comm_cases := by decide

/-- `𝔽₂[D₄]`, the type underlying `R_218`. -/
abbrev A : Type := MonoidAlgebra (ZMod 2) (DihedralGroup 4)

instance instIsLocalRing : IsLocalRing A := GroupAlgebraF2.isLocalRing data

end R_218.Aux

instance : IsLocalRing R_218 := R_218.Aux.instIsLocalRing

end DartLean
