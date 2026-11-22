module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_168.UnitVectors

@[expose] public section

namespace DartLean

namespace RR_227Aux

open R_168

/-- Coordinate `0` on the corner `e₁ R_168 e₁` (`e₁ = R_168_e 0`). -/
def ψ : (R_168_e_idem 0).Corner →+* ℤ where
  toFun x := ev 0 x.val
  map_one' := by change ev 0 (R_168_e 0) = 1; simp only [ev_e, ite_true]
  map_mul' x y := map_mul (ev 0) x.val y.val
  map_zero' := map_zero (ev 0)
  map_add' x y := map_add (ev 0) x.val y.val

theorem ψ_injective : Function.Injective ψ := by
  intro x y hxy
  have hx := ((Subsemigroup.mem_corner_iff (R_168_e_idem 0)).mp x.property).1
  have hy := ((Subsemigroup.mem_corner_iff (R_168_e_idem 0)).mp y.property).1
  refine Subtype.ext <| ext_ev fun n => ?_
  rw [← hx, ← hy, map_mul, map_mul, ev_e]
  split_ifs with h
  · subst h; rw [one_mul, one_mul]; exact hxy
  · simp

theorem ψ_surjective : Function.Surjective ψ := fun n =>
  ⟨n, by rw [map_intCast, Int.cast_id]⟩

end RR_227Aux

open RR_227Aux in
/-- `RINGRELATION_000227`: `RING_000001` (`ℤ`) `CORNER_OF` `RING_000168` (eventually constant
sequences in `ℤ`), using the idempotent `e₁ = (1, 0, 0, …)`: the corner `e₁ R_168 e₁` is the
first coordinate, and coordinate `0` (`RR_227Aux.ψ`) is a ring isomorphism onto `ℤ`. -/
@[dart_ring_rel]
theorem RR_227 : CornerOf R_1 R_168 :=
  ⟨R_168_e 0, R_168_e_idem 0, ⟨(RingEquiv.ofBijective ψ ⟨ψ_injective, ψ_surjective⟩).symm⟩⟩

end DartLean
