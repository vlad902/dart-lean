module

public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Socle.ModuleSocle

@[expose] public section

universe u

namespace DartLean

/-! # `T_100904` — left duo ∧ simple right socle ⟹ nonzero left socle

**Proof.**  Elementary; a search of DaRT's publications found no source, so this is the project's
own proof.  Let `T = soc(R_R)`.  It is a two-sided ideal (left multiplication by `r` is a
right-module map, so it carries `T` into `T`), and by `P_98` (right) it is a minimal right ideal,
so `T ≠ 0`.  Let `0 ≠ L ⊆ T` be a left ideal.  By left duo `L` is two-sided, hence a nonzero right
ideal inside the minimal right ideal `T`, so `L = T`.  Thus `T` is a minimal left ideal and
`soc(_RR) ⊇ T ≠ 0`.

The mirror
(`T_100904_mirror`, right duo ∧ simple left socle ⟹ nonzero right socle) is the same statement on
`Rᵐᵒᵖ`. -/

open MulOpposite

variable {R : Type u} [Ring R]

/-- **T_100904** (DaRT side codes `2:84 ∧ 3:98 ⟹ 2:100`): *left duo ∧ simple right socle ⟹ nonzero
left socle*. -/
@[dart_ring_theorem]
theorem T_100904 : P_84.left R ∧ P_98.right R → P_100.left R := by
  rintro ⟨hduo, h98⟩
  -- `T = soc(R_R)`, as an ideal of `Rᵐᵒᵖ`; it is an atom and two-sided.
  set T : Ideal Rᵐᵒᵖ := Ring.socle Rᵐᵒᵖ with hTdef
  have hT : IsAtom T := isSimpleModule_iff_isAtom.mp h98
  -- `T` read back in `R` is a left ideal.
  let L : Ideal R :=
    { carrier := {x | op x ∈ T}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simpa using T.add_mem ha hb
      smul_mem' := fun c x hx => by
        simpa using Ideal.IsTwoSided.mul_mem_of_left (I := T) (op c) hx }
  have hL : IsAtom L := by
    refine ⟨fun h => hT.1 ?_, fun J hJ => ?_⟩
    · rw [eq_bot_iff]
      intro z hz
      have : unop z ∈ L := by simpa [L] using hz
      rw [h] at this
      simpa using (Submodule.mem_bot R).mp this
    · have := hduo J
      let J' : Ideal Rᵐᵒᵖ :=
        { carrier := {z | unop z ∈ J}
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb => by simpa using J.add_mem ha hb
          smul_mem' := fun c z hz => by simpa using J.mul_mem_right (unop c) hz }
      have hJ'T : J' < T := by
        refine lt_of_le_of_ne (fun z hz => (hJ.le hz : op (unop z) ∈ T)) fun h => hJ.ne ?_
        ext x
        refine ⟨fun hx => hJ.le hx, fun hx => ?_⟩
        have : op x ∈ J' := h ▸ hx
        simpa [J'] using this
      have h0 := hT.2 J' hJ'T
      rw [eq_bot_iff]
      intro x hx
      have : op x ∈ J' := by simpa [J'] using hx
      rw [h0] at this
      simpa using (Submodule.mem_bot Rᵐᵒᵖ).mp this
  intro h
  have : L ≤ Ring.socle R := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hL)
  rw [h, le_bot_iff] at this
  exact hL.1 this

/-- The mirror of **T_100904**: *right duo ∧ simple left socle ⟹ nonzero right socle*. -/
theorem T_100904_mirror : P_84.right R ∧ P_98.left R → P_100.right R := fun ⟨h84, h98⟩ =>
  T_100904 (R := Rᵐᵒᵖ) ⟨h84, RingProperty.right_op_of_left R h98⟩

end DartLean
