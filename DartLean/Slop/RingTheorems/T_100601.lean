module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_84.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100601` — left Artinian ∧ right duo ⟹ right Artinian

**Proof.**  The DCC analogue of `T_100573`: in a right duo ring every right ideal is
two-sided, hence a left ideal, so `I ↦ I` is an order embedding of the right ideals into the left
ideals, and DCC on left ideals gives DCC on right ideals.
-/

open MulOpposite

variable {R : Type u} [Ring R]

/-- If every left ideal of `Rᵐᵒᵖ` (= right ideal of `R`) is two-sided, DCC on left ideals of `R`
gives DCC on left ideals of `Rᵐᵒᵖ`. -/
theorem isArtinianRing_op_of_forall_isTwoSided [IsArtinianRing R]
    (hduo : ∀ I : Ideal Rᵐᵒᵖ, I.IsTwoSided) : IsArtinianRing Rᵐᵒᵖ := by
  let φ : Ideal Rᵐᵒᵖ →o Ideal R :=
    { toFun := fun I =>
        { carrier := {x | op x ∈ I}
          add_mem' := fun {a b} ha hb => by
            change op (a + b) ∈ I; rw [op_add]; exact I.add_mem ha hb
          zero_mem' := by change op (0 : R) ∈ I; rw [op_zero]; exact I.zero_mem
          smul_mem' := fun c x hx => by
            have := hduo I
            change op (c * x) ∈ I
            rw [op_mul]; exact I.mul_mem_right (op c) hx }
      monotone' := fun I J h x hx => h hx }
  have hinj : Function.Injective φ := fun I J h => by
    ext z
    exact SetLike.ext_iff.mp h (unop z)
  have : WellFoundedLT (Ideal R) := ‹IsArtinianRing R›
  exact (φ.monotone.strictMono_of_injective hinj).wellFoundedLT

/-- **T_100601** (`2:63 ∧ 3:84 ⟹ 3:63`): *left Artinian ∧ right duo ⟹ right Artinian.* -/
@[dart_ring_theorem]
theorem T_100601 : P_63.left R ∧ P_84.right R → P_63.right R := by
  rintro ⟨h63, h84⟩
  have : IsArtinianRing R := h63
  exact isArtinianRing_op_of_forall_isTwoSided h84

/-- Mirror of T_100601 (`3:63 ∧ 2:84 ⟹ 2:63`): *right Artinian ∧ left duo ⟹ left Artinian.* -/
theorem T_100601_left : P_63.right R ∧ P_84.left R → P_63.left R := by
  rintro ⟨h63, h84⟩
  have h := T_100601 (R := Rᵐᵒᵖ) ⟨h63, (RingProperty.left_iff_right_op R).mp h84⟩
  exact (RingProperty.left_iff_right_op R).mpr h

end DartLean
