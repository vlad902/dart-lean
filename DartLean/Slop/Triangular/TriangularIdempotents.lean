module

public import DartLean.Slop.Triangular.TriangularRing

/-! # Idempotents of triangular rings

`Triangular.isIdempotentElem_iff_of_trivial_idempotents` describes the idempotents of
`Triangular A B N` (the ring `[[A, N], [0, B]]`) when `A` and `B` have only the trivial
idempotents `0` and `1`.
-/

@[expose] public section

namespace DartLean

namespace Triangular

variable {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- **Idempotents of a triangular ring `[[A, N], [0, B]]`** whose diagonal rings have only trivial
idempotents: `[[0,0],[0,0]]`, `[[1,0],[0,1]]` (the off-diagonal entry must vanish), and the two
families `[[1, n],[0, 0]]`, `[[0, n],[0, 1]]` with arbitrary `n`. -/
theorem isIdempotentElem_iff_of_trivial_idempotents
    (hA : ∀ a : A, IsIdempotentElem a → a = 0 ∨ a = 1)
    (hB : ∀ b : B, IsIdempotentElem b → b = 0 ∨ b = 1) (x : Triangular A B N) :
    IsIdempotentElem x ↔
      (x.fst.1 = 0 ∧ x.fst.2 = 0 ∧ x.snd.val = 0) ∨ (x.fst.1 = 1 ∧ x.fst.2 = 1 ∧ x.snd.val = 0) ∨
        (x.fst.1 = 1 ∧ x.fst.2 = 0) ∨ (x.fst.1 = 0 ∧ x.fst.2 = 1) := by
  rw [← mk_fst_snd x]
  generalize x.fst.1 = a
  generalize x.fst.2 = b
  generalize x.snd.val = n
  simp only [fst_mk, snd_mk]
  change mk a b n * mk a b n = mk a b n ↔ _
  rw [mk_mul_mk, mk_eq_mk_iff]
  simp only [TriBimod.val_of]
  constructor
  · rintro ⟨ha, hb, hn⟩
    rcases hA a ha with rfl | rfl <;> rcases hB b hb with rfl | rfl
    · left; refine ⟨rfl, rfl, ?_⟩; simpa using hn.symm
    · right; right; right; exact ⟨rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl⟩
    · right; left; refine ⟨rfl, rfl, ?_⟩; simpa using hn
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

end Triangular

end DartLean
