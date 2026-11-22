module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_75.Def
public import DartLean.Slop.Rings.R_76.Def

@[expose] public section

namespace DartLean

namespace RR_34

/-- The embedding `ℤ[i] ↪ ℍ[ℤ]`, `a + bi ↦ ⟨a,b,0,0⟩`. -/
def emb : GaussianInt →+* Quaternion ℤ where
  toFun z := ⟨z.re, z.im, 0, 0⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [QuaternionAlgebra.mk_mul_mk, Zsqrtd.re_mul, Zsqrtd.im_mul]

theorem emb_injective : Function.Injective emb := by
  intro x y hxy
  have h1 := congrArg QuaternionAlgebra.re hxy
  have h2 := congrArg QuaternionAlgebra.imI hxy
  simp only [emb] at h1 h2
  ext <;> assumption

end RR_34

/-- `RINGRELATION_000034`: `RING_000076` (ℤ[i]) `SUBRING_OF` `RING_000075` (Lipschitz quaternions). -/
@[dart_ring_rel]
theorem RR_34 : SubringOf R_76 R_75 := ⟨RR_34.emb, RR_34.emb_injective⟩

end DartLean
