module

public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.CommutativeAlgebra.TorchRegularPoints

@[expose] public section

universe u

namespace DartLean

/-! # `T_100927` — ?-ring ∧ J-1 ⟹ J-0

**Proof.**  This project's own proof (no published source is known).  Let `P` be the unique
minimal prime of the ?-ring `R`, uniserial as an `R`-module, with `R` not local.  For `x ∈ P` the cyclic uniserial
module `R x ⊆ P` has a unique maximal submodule, so `ann x` lies in at most one maximal ideal; as
`R` is not local some `s ∉ P` kills `x` (`Torch.exists_notMem_mul_eq_zero`).  Hence `P R_P = 0`,
`R_P` is a field, and `P` is a regular point.  Under J-1 the regular locus is open, so it is itself
a nonempty open subset of the regular locus: J-0.

**Strengthening.**  Only "unique minimal prime, uniserial, `R` not local" is used (not
arithmeticity, nor `R ⧸ P` h-local); every ?-ring has a nonempty regular locus.
-/

namespace QRing

variable {R : Type u} [CommRing R]

/-- **The regular locus of a ring with a uniserial prime contained in every prime, which is not
local, is nonempty** (it contains that prime, at which the localization is a field). -/
theorem regularLocus_nonempty (hloc : ¬ IsLocalRing R) {P : Ideal R} (hP : P.IsPrime)
    (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    (hPuni : ∀ I J : Ideal R, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) :
    (regularLocus R).Nonempty := by
  have hf : IsField (Localization.AtPrime P) := Torch.isField_localization_of_torsion
    fun x hx => Torch.exists_notMem_mul_eq_zero hloc hP hPmin hPuni hx
  let _ : Field (Localization.AtPrime P) := hf.toField
  refine ⟨⟨P, hP⟩, ?_⟩
  change IsRegularLocalRing (Localization.AtPrime P)
  infer_instance

end QRing

variable {R : Type u} [Ring R]

/-- **T_100927** (matching `T_100927/LOG.yaml`, side codes `0:175 ∧ 0:141 ⟹ 0:142`):
*a ?-ring that is J-1 is J-0.* -/
@[dart_ring_theorem]
theorem T_100927 : P_175 R ∧ P_141 R → P_142 R := by
  rintro ⟨⟨hc, -, ⟨P, -, hP, hPmin, hPuni, -, -⟩, hloc⟩, ⟨_, hopen⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, regularLocus R, hopen, QRing.regularLocus_nonempty hloc hP hPmin hPuni, subset_rfl⟩

end DartLean
