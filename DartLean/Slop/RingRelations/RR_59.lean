module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_4.Def
public import DartLean.Slop.Rings.R_87.Def

@[expose] public section

namespace DartLean

/-- The diagonal embedding `ℂ ↪ R_87 = [[ℂ, ℍ], [0, ℍ]]`, `c ↦ [[c, ι(c)], [0, 0]]`, where
`ι = R_87emb : ℂ ↪ ℍ` is the embedding used to give `ℍ` its `ℂ`-module structure. Since both
diagonal entries move together under `ι`, this is a ring homomorphism (unlike either bare corner
inclusion, which would not send `1 ↦ 1`). -/
noncomputable def RR_59.incl : ℂ →+* R_87 where
  toFun c := R_87.mk c (R_87emb c) 0
  map_one' := by rw [map_one]; exact R_87.mk_one
  map_mul' c c' := by
    rw [R_87.mk_mul_mk]
    simp [map_mul]
  map_zero' := by rw [map_zero]; exact R_87.mk_zero
  map_add' c c' := by
    rw [map_add, R_87.mk_add_mk, add_zero]

theorem RR_59.incl_injective : Function.Injective RR_59.incl := by
  intro c c' h
  have := (R_87.mk_eq_mk_iff (a := c) (b := R_87emb c) (n := 0)
    (a' := c') (b' := R_87emb c') (n' := 0)).mp h
  exact this.1

/-- `RINGRELATION_000059`: `RING_000004` (`ℂ`) `SUBRING_OF` `RING_000087` (Berberian's
incompressible Baer ring, the triangular ring `[[ℂ, ℍ], [0, ℍ]]`). The diagonal embedding
`c ↦ [[c, ι(c)], [0, 0]]` is injective. -/
@[dart_ring_rel]
theorem RR_59 : SubringOf R_4 R_87 :=
  ⟨RR_59.incl, RR_59.incl_injective⟩

end DartLean
