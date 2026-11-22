module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_30.Def
public import DartLean.Slop.Rings.R_195.Def

@[expose] public section

namespace DartLean

namespace RR_175

/-- The off-diagonal entry `b` (position `(0,1)`) of an element of `RING_000195`. -/
def πb (x : ↥S_195) : ZMod 2 := x.val.2 0 1

theorem πb_e195 (a : ℤ) (b : ZMod 2) (c : ℤ) (d u v : ZMod 2) (w : ℤ) (z : ZMod 2) :
    πb (e195 a b c d u v w z) = b := by simp [πb, e195, m195]

/-- `RING_000195 → RING_000030`, forgetting the parameters `c, d, v, w, z`: send `a ↦ a`
(position `(0,0)`), `u ↦ b` (`R_30`'s diagonal entry, position `(1,1)`), and `b ↦ n` (`R_30`'s
off-diagonal entry, position `(0,1)`). Matching DaRT's multiplication formula
(`m195_mul`/`R_30.mk_mul_mk`) shows this is a ring hom. -/
noncomputable def toR30 : R_195 →+* R_30 where
  toFun x := R_30.mk (πa x) (πu x) (πb x)
  map_one' := by rw [e195_one]; simp [πa_e195, πu_e195, πb_e195]
  map_zero' := by rw [e195_zero]; simp [πa_e195, πu_e195, πb_e195]
  map_add' x y := by
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    rw [e195_add]
    simp [πa_e195, πu_e195, πb_e195, R_30.mk_add_mk]
  map_mul' x y := by
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    rw [e195_mul]
    simp only [πa_e195, πu_e195, πb_e195]
    rw [R_30.mk_mul_mk]

theorem toR30_surjective : Function.Surjective toR30 := by
  intro y
  obtain ⟨a, b, n, rfl⟩ := R_30.exists_mk y
  exact ⟨e195 a n 0 0 b 0 0 0, by simp [toR30, πa_e195, πu_e195, πb_e195]⟩

end RR_175

/-- `RINGRELATION_000175`: `RING_000030` (right-not-left nonsingular ring `[[ℤ, ℤ/2], [0, ℤ/2]]`)
`IMAGE_OF` `RING_000195` (Small's Noetherian, non-Ore ring), via the map forgetting the `c, d, v,
w, z` parameters and reading `a` (position `(0,0)`), `u` (position `(1,1)`) and `b` (position
`(0,1)`) into `R_30`'s three data. -/
@[dart_ring_rel]
theorem RR_175 : ImageOf R_30 R_195 := ⟨RR_175.toR30, RR_175.toR30_surjective⟩

end DartLean
