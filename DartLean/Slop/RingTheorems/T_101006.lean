module

public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_99.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101006` — left FPF ∧ right finite uniform dimension ⟹ finitely generated left socle

No citation: this project's own proof.

**Proof.** `FPFSocle.fg_socle` needs only that there is no infinite independent
family of nonzero (f.g.) two-sided ideals. A two-sided ideal is also a right ideal
(`FPFSocle.opIdeal`), and sums of two-sided ideals are the same additive subgroup whether taken
as left or right ideals (`FPFSocle.iSupIndep_opIdeal`), so such a family would be an infinite
independent family of nonzero right ideals, contradicting finite right uniform dimension.
-/

namespace FPFSocle

variable {R : Type u} [Ring R]

/-- A two-sided ideal `I` (given as a left ideal with `RightClosed I`), viewed as a right ideal,
i.e. a left ideal of `Rᵐᵒᵖ`. -/
def opIdeal (I : Ideal R) (h : RightClosed I) : Submodule Rᵐᵒᵖ Rᵐᵒᵖ where
  carrier := {y | y.unop ∈ I}
  add_mem' ha hb := add_mem ha hb
  zero_mem' := zero_mem I
  smul_mem' c _ hy := h _ hy c.unop

@[simp] theorem mem_opIdeal {I : Ideal R} {h : RightClosed I} {y : Rᵐᵒᵖ} :
    y ∈ opIdeal I h ↔ y.unop ∈ I := Iff.rfl

theorem toAddSubmonoid_opIdeal (I : Ideal R) (h : RightClosed I) :
    (opIdeal I h).toAddSubmonoid =
      I.toAddSubmonoid.map (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).toAddMonoidHom := by
  ext y
  simp only [Submodule.mem_toAddSubmonoid, AddSubmonoid.mem_map]
  constructor
  · intro hy
    exact ⟨y.unop, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

/-- An independent family of two-sided ideals stays independent as a family of right ideals. -/
theorem iSupIndep_opIdeal {ι : Type*} (I : ι → Ideal R) (h : ∀ i, RightClosed (I i))
    (hind : iSupIndep I) : iSupIndep fun i => opIdeal (I i) (h i) := by
  rw [iSupIndep_def] at hind ⊢
  intro i
  rw [Submodule.disjoint_def]
  intro y hy hy'
  have hmem : y.unop ∈ ⨆ (j) (_ : j ≠ i), I j := by
    rw [← Submodule.mem_toAddSubmonoid, Submodule.iSup_toAddSubmonoid] at hy'
    simp only [Submodule.iSup_toAddSubmonoid, toAddSubmonoid_opIdeal] at hy'
    rw [← Submodule.mem_toAddSubmonoid]
    simp only [Submodule.iSup_toAddSubmonoid]
    simp only [← AddSubmonoid.map_iSup] at hy'
    obtain ⟨x, hx, rfl⟩ := AddSubmonoid.mem_map.mp hy'
    exact hx
  have := (Submodule.disjoint_def.mp (hind i)) _ hy hmem
  simpa using congrArg MulOpposite.op this

end FPFSocle

variable {R : Type u} [Ring R]

/-- **T_101006** (side codes `2:79 ∧ 3:85 ⟹ 2:99`). -/
@[dart_ring_theorem]
theorem T_101006 : P_79.left R ∧ P_85.right R → P_99.left R :=
  fun ⟨h79, h85⟩ => FPFSocle.fg_socle h79 fun I hI hind =>
    h85 ⟨fun n => FPFSocle.opIdeal (I n) (hI n).2.1,
      fun n h0 => (hI n).2.2.1 (by
        ext x
        simpa using congrArg (MulOpposite.op x ∈ ·) h0),
      FPFSocle.iSupIndep_opIdeal I (fun n => (hI n).2.1) hind⟩

/-- **T_101006, mirror** (side codes `3:79 ∧ 2:85 ⟹ 3:99`). -/
theorem T_101006_right : P_79.right R ∧ P_85.left R → P_99.right R :=
  fun ⟨h79, h85⟩ => T_101006 (R := Rᵐᵒᵖ) ⟨h79, RingProperty.right_op_of_left R h85⟩

end DartLean
