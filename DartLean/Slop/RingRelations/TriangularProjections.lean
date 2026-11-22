module

public import DartLean.Slop.Triangular.TriangularSerial

/-!
# Corner projections of a triangular ring

`[[A, N], [0, B]] = Triangular A B N` surjects onto each corner ring `A` and `B` by forgetting the
other entries — `[[a, n], [0, b]] ↦ a` and `[[a, n], [0, b]] ↦ b`. Used by several `RINGRELATION`s
of the shape "a triangular ring's corner is a homomorphic image of it".
-/

@[expose] public section

namespace DartLean

namespace Triangular

variable {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- The corner projection `[[a, n], [0, b]] ↦ a` onto the top-left ring `A`. -/
def projA : Triangular A B N →+* A where
  toFun := entA
  map_one' := by rw [← mk_one_one_zero]; exact entA_mk 1 1 0
  map_mul' := entA_mul
  map_zero' := by rw [← mk_zero_zero_zero]; exact entA_mk 0 0 0
  map_add' := entA_add

/-- The corner projection `[[a, n], [0, b]] ↦ b` onto the bottom-right ring `B`. -/
def projB : Triangular A B N →+* B where
  toFun := entB
  map_one' := by rw [← mk_one_one_zero]; exact entB_mk 1 1 0
  map_mul' := entB_mul
  map_zero' := by rw [← mk_zero_zero_zero]; exact entB_mk 0 0 0
  map_add' := entB_add

@[simp] theorem projA_mk (a : A) (b : B) (n : N) : projA (mk a b n) = a := entA_mk a b n
@[simp] theorem projB_mk (a : A) (b : B) (n : N) : projB (mk a b n) = b := entB_mk a b n

theorem projA_surjective : Function.Surjective (projA (A := A) (B := B) (N := N)) :=
  fun a => ⟨mk a 0 0, entA_mk a 0 0⟩

theorem projB_surjective : Function.Surjective (projB (A := A) (B := B) (N := N)) :=
  fun b => ⟨mk 0 b 0, entB_mk 0 b 0⟩

end Triangular

end DartLean
