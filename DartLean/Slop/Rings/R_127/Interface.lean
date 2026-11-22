module

public import DartLean.Slop.Rings.R_127.Def

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000127`: shared definitions for the Noetherian / normality proofs

Notation used by `Embedding.lean`, `Polynomial.lean`, `Noetherian.lean` (namespace `R_127.N`):

* `kS : k →+* S` — the structure map of `S = K[x, y, z₁, …]_𝔪`;
* `xS`, `yS` — the images of `x`, `y` in `S` (`zS_127` is the image of `z = z₁`);
* `toA : S →+* K⟦x⟧⟦y⟧` — the inclusion of `S` into `K[[x, y]]` (every element of `T ∖ 𝔪` has
  nonzero constant term, hence is a unit of `K⟦x⟧⟦y⟧`);
* `evalXYZ : K[X][Y][Z] →+* S` — the evaluation `X ↦ x`, `Y ↦ y`, `Z ↦ z`.  The polynomial ring
  `K[X, Y, Z]` is modelled as the iterated `Polynomial (Polynomial (Polynomial K))` with `X`
  innermost and `Z` outermost. -/

namespace R_127.N

open Polynomial

variable (prm : R_127.Param.{u})

/-- The structure map `K → S`. -/
noncomputable def kS : R_127k prm →+* S_127 prm :=
  (algebraMap (R_127T prm) (S_127 prm)).comp (algebraMap (R_127k prm) (R_127T prm))

/-- `x ∈ S`. -/
noncomputable def xS : S_127 prm := algebraMap (R_127T prm) (S_127 prm) (R_127.Core.xElt prm.w)

/-- `y ∈ S`. -/
noncomputable def yS : S_127 prm := algebraMap (R_127T prm) (S_127 prm) (R_127.Core.yElt prm.w)

/-- Elements of `T ∖ 𝔪` are units of `K⟦x⟧⟦y⟧`: their constant term is nonzero. -/
theorem isUnit_val_of_mem_primeCompl (t : (I_127 prm).primeCompl) :
    IsUnit ((R_127.Core.sub prm.w).val (t : R_127T prm)) := by
  have ht : (t : R_127T prm) ∉ R_127.Core.I prm.w := t.property
  rw [← R_127.Core.ker_augT prm.w prm.constantCoeff_eq, RingHom.mem_ker] at ht
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
  exact isUnit_iff_ne_zero.mpr ht

/-- **The inclusion `S ↪ K[[x, y]] = K⟦x⟧⟦y⟧`.** -/
noncomputable def toA : S_127 prm →+* R_127.Core.A (R_127k prm) :=
  IsLocalization.lift (M := (I_127 prm).primeCompl) (S := S_127 prm)
    (g := ((R_127.Core.sub prm.w).val : R_127T prm →+* R_127.Core.A (R_127k prm)))
    (isUnit_val_of_mem_primeCompl prm)

theorem toA_algebraMap (t : R_127T prm) :
    toA prm (algebraMap (R_127T prm) (S_127 prm) t) = (t : R_127.Core.A (R_127k prm)) :=
  IsLocalization.lift_eq _ _

/-- **`K[X][Y][Z] → S`**, `X ↦ x`, `Y ↦ y`, `Z ↦ z`. -/
noncomputable def evalXYZ : Polynomial (Polynomial (Polynomial (R_127k prm))) →+* S_127 prm :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom (kS prm) (xS prm)) (yS prm)) (zS_127 prm)

@[simp] theorem evalXYZ_X : evalXYZ prm X = zS_127 prm := by simp [evalXYZ]

@[simp] theorem evalXYZ_C_X : evalXYZ prm (C X) = yS prm := by simp [evalXYZ]

@[simp] theorem evalXYZ_C_C_X : evalXYZ prm (C (C X)) = xS prm := by simp [evalXYZ]

@[simp] theorem evalXYZ_C_C_C (c : R_127k prm) : evalXYZ prm (C (C (C c))) = kS prm c := by
  simp [evalXYZ]

end R_127.N

end DartLean
