module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_157.Def
public import DartLean.Slop.Rings.R_218.Def

@[expose] public section

namespace DartLean

namespace RR_231

open DihedralGroup

/-- `D₄ → S₄`: the symmetries of a square as permutations of its vertices `0, 1, 2, 3`. The
rotation `r 1` is the 4-cycle `finRotate 4`, and `sr 0` is the reflection `i ↦ -i`. -/
def toPermFun : DihedralGroup 4 → Equiv.Perm (Fin 4)
  | r i => finRotate 4 ^ (i.val)
  | sr i => Equiv.neg (Fin 4) * finRotate 4 ^ (i.val)

/-- The group embedding `D₄ ↪ S₄`. -/
def toPerm : DihedralGroup 4 →* Equiv.Perm (Fin 4) where
  toFun := toPermFun
  map_one' := by decide
  map_mul' := by decide

theorem toPerm_injective : Function.Injective toPerm := by decide

end RR_231

/-- `RINGRELATION_000231`: `RING_000218` (`𝔽₂[D₄]`) `SUBRING_OF` `RING_000157` (`𝔽₂[S₄]`),
induced by the embedding `D₄ ↪ S₄` of the symmetries of a square into the permutations of its
vertices. -/
@[dart_ring_rel]
theorem RR_231 : SubringOf R_218 R_157 :=
  ⟨MonoidAlgebra.mapDomainRingHom (ZMod 2) RR_231.toPerm,
    MonoidAlgebra.mapDomain_injective RR_231.toPerm_injective⟩

end DartLean
