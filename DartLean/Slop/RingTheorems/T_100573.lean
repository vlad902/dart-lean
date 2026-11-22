module

public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_84.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100573` — left Noetherian ∧ right duo ⟹ right Noetherian

**Proof.**  In a right duo ring every right ideal is two-sided, hence a left ideal, and inclusion
of right ideals is inclusion of the underlying sets.  So `I ↦ I` is an order embedding of the right
ideals into the left ideals, and ACC on left ideals gives ACC on right ideals.  The same argument
works for DCC (left Artinian ∧ right duo ⟹ right Artinian), a separate row.  The side pairing
matters: left Noetherian ∧ left duo does not give right Noetherian.
-/

open MulOpposite

variable {R : Type u} [Ring R]

/-- If every left ideal of `Rᵐᵒᵖ` (= right ideal of `R`) is two-sided, ACC on left ideals of `R`
gives ACC on left ideals of `Rᵐᵒᵖ`. -/
theorem isNoetherianRing_op_of_forall_isTwoSided [IsNoetherianRing R]
    (hduo : ∀ I : Ideal Rᵐᵒᵖ, I.IsTwoSided) : IsNoetherianRing Rᵐᵒᵖ := by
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
  refine monotone_stabilizes_iff_noetherian.mp fun f => ?_
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹_› (φ.comp f)
  exact ⟨n, fun m hm => hinj (hn m hm)⟩

/-- **T_100573** (`2:64 ∧ 3:84 ⟹ 3:64`): *left Noetherian ∧ right duo ⟹ right Noetherian.* -/
@[dart_ring_theorem]
theorem T_100573 : P_64.left R ∧ P_84.right R → P_64.right R := by
  rintro ⟨h64, h84⟩
  have : IsNoetherianRing R := h64
  exact isNoetherianRing_op_of_forall_isTwoSided h84

/-- Mirror of T_100573 (`3:64 ∧ 2:84 ⟹ 2:64`): *right Noetherian ∧ left duo ⟹ left Noetherian.* -/
theorem T_100573_left : P_64.right R ∧ P_84.left R → P_64.left R := by
  rintro ⟨h64, h84⟩
  have h := T_100573 (R := Rᵐᵒᵖ) ⟨h64, (RingProperty.left_iff_right_op R).mp h84⟩
  exact (RingProperty.left_iff_right_op R).mpr h

end DartLean
