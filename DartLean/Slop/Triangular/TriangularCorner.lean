module

public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.Framework.RingRelation

/-!
# The diagonal corners of a triangular ring

For the triangular ring `R = [[A, N], [0, B]]` (`Triangular A B N`), the diagonal idempotents
`e = [[1, 0], [0, 0]]` and `eB = [[0, 0], [0, 1]]` cut out the corner rings `eRe ≅ A` and
`fRf ≅ B`.  Hence `CornerOf A R` and `CornerOf B R` (DaRT's `CORNER_OF`), feeding
`CornerOf.not_MP_7`.
-/

@[expose] public section

namespace DartLean

namespace Triangular

variable {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- The diagonal idempotent `eB = [[0, 0], [0, 1]]`. -/
def eB : Triangular A B N := mk 0 1 0

theorem isIdempotentElem_eB : IsIdempotentElem (eB : Triangular A B N) := by
  rw [IsIdempotentElem, eB, mk_mul_mk]
  simp

theorem mk_mem_corner_e (a : A) :
    (mk a 0 0 : Triangular A B N) ∈ Subsemigroup.corner (e : Triangular A B N) := by
  refine (Subsemigroup.mem_corner_iff isIdempotentElem_e).mpr ⟨?_, ?_⟩ <;>
    · rw [e, mk_mul_mk]; simp

theorem mk_mem_corner_eB (b : B) :
    (mk 0 b 0 : Triangular A B N) ∈ Subsemigroup.corner (eB : Triangular A B N) := by
  refine (Subsemigroup.mem_corner_iff isIdempotentElem_eB).mpr ⟨?_, ?_⟩ <;>
    · rw [eB, mk_mul_mk]; simp

theorem eq_mk_of_mem_corner_e {x : Triangular A B N} (hx : x ∈ Subsemigroup.corner e) :
    x = mk x.fst.1 0 0 := by
  obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff isIdempotentElem_e).mp hx
  obtain ⟨a, b, n, rfl⟩ : ∃ a b n, x = mk a b n := ⟨_, _, _, (mk_fst_snd x).symm⟩
  rw [e, mk_mul_mk] at h1
  rw [e, mk_mul_mk] at h2
  obtain ⟨-, hb, -⟩ := mk_eq_mk_iff.mp h1
  obtain ⟨-, -, hn⟩ := mk_eq_mk_iff.mp h2
  simp only [zero_mul, MulOpposite.op_zero, zero_smul, smul_zero, add_zero] at hb hn
  rw [fst_mk, mk_eq_mk_iff]
  exact ⟨rfl, hb.symm, hn.symm⟩

theorem eq_mk_of_mem_corner_eB {x : Triangular A B N} (hx : x ∈ Subsemigroup.corner eB) :
    x = mk 0 x.fst.2 0 := by
  obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff isIdempotentElem_eB).mp hx
  obtain ⟨a, b, n, rfl⟩ : ∃ a b n, x = mk a b n := ⟨_, _, _, (mk_fst_snd x).symm⟩
  rw [eB, mk_mul_mk] at h1
  rw [eB, mk_mul_mk] at h2
  obtain ⟨ha, -, hn⟩ := mk_eq_mk_iff.mp h1
  clear h2
  simp only [zero_mul, zero_smul, smul_zero, zero_add] at ha hn
  rw [fst_mk, mk_eq_mk_iff]
  exact ⟨ha.symm, rfl, hn.symm⟩

/-- `eRe ≅ A` for `e = [[1, 0], [0, 0]]`. -/
def cornerEquivA : A ≃+* (isIdempotentElem_e (A := A) (B := B) (N := N)).Corner where
  toFun a := ⟨mk a 0 0, mk_mem_corner_e a⟩
  invFun x := x.val.fst.1
  left_inv a := by simp
  right_inv x := Subtype.ext (eq_mk_of_mem_corner_e x.property).symm
  map_mul' a a' := Subtype.ext (by
    change mk (a * a') 0 0 = mk a 0 0 * mk a' 0 0
    rw [mk_mul_mk]; simp)
  map_add' a a' := Subtype.ext (by
    change mk (a + a') 0 0 = mk a 0 0 + mk a' 0 0
    rw [mk_add_mk]; simp)

/-- `fRf ≅ B` for `eB = [[0, 0], [0, 1]]`. -/
def cornerEquivB : B ≃+* (isIdempotentElem_eB (A := A) (B := B) (N := N)).Corner where
  toFun b := ⟨mk 0 b 0, mk_mem_corner_eB b⟩
  invFun x := x.val.fst.2
  left_inv b := by simp
  right_inv x := Subtype.ext (eq_mk_of_mem_corner_eB x.property).symm
  map_mul' b b' := Subtype.ext (by
    change mk 0 (b * b') 0 = mk 0 b 0 * mk 0 b' 0
    rw [mk_mul_mk]; simp)
  map_add' b b' := Subtype.ext (by
    change mk 0 (b + b') 0 = mk 0 b 0 + mk 0 b' 0
    rw [mk_add_mk]; simp)

/-- The top-left corner ring `A` is a corner of `[[A, N], [0, B]]`. -/
theorem cornerOf_A : CornerOf A (Triangular A B N) :=
  ⟨e, isIdempotentElem_e, ⟨cornerEquivA⟩⟩

/-- The bottom-right corner ring `B` is a corner of `[[A, N], [0, B]]`. -/
theorem cornerOf_B : CornerOf B (Triangular A B N) :=
  ⟨eB, isIdempotentElem_eB, ⟨cornerEquivB⟩⟩

end Triangular

end DartLean
