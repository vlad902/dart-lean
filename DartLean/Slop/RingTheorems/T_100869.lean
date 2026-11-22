module

public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import Mathlib.RingTheory.FiniteLength

@[expose] public section

universe u

namespace DartLean

/-! # `T_100869` — uniform (R) ∧ nonzero socle (L) ∧ f.g. socle (L) ⟹ subdirectly irreducible

**Proof.**  Elementary; this is the project's own proof.  The left socle `S = soc(_R R)` is a two-sided ideal; being a
nonzero finitely generated semisimple left module it has finite length, so among the nonzero
two-sided ideals contained in `S` there is one, `T`, minimal (well-foundedness of the left
submodules of `S`).  For a nonzero two-sided ideal `J`, `T` and `J` are nonzero right ideals, so
`T ⊓ J ≠ 0` by right uniformity (`twoSided_inf_ne_bot`); minimality gives `T ⊓ J = T`, i.e.
`T ≤ J`.  So `T` is the monolith.

Only "any two nonzero two-sided ideals meet" and "the left socle is a nonzero left Artinian
module" are used.  The mirror `T_100869_left` follows by passing to `Rᵐᵒᵖ`.
-/

namespace UniformSocleSI

variable {R : Type u} [Ring R]

/-- Right uniformity makes any two nonzero two-sided ideals meet. -/
theorem twoSided_inf_ne_bot (h105 : P_105.right R) {I J : TwoSidedIdeal R} (hI : I ≠ ⊥)
    (hJ : J ≠ ⊥) : I ⊓ J ≠ ⊥ := by
  obtain ⟨-, hu⟩ := h105
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra! h; exact hI (eq_bot_iff.mpr fun z hz => (TwoSidedIdeal.mem_bot _).mpr (h z hz))
  obtain ⟨y, hyJ, hy0⟩ : ∃ y ∈ J, y ≠ 0 := by
    by_contra! h; exact hJ (eq_bot_iff.mpr fun z hz => (TwoSidedIdeal.mem_bot _).mpr (h z hz))
  have hne : ∀ z : R, z ≠ 0 → Ideal.span {MulOpposite.op z} ≠ ⊥ := fun z hz h =>
    hz (MulOpposite.op_injective ((Ideal.span_singleton_eq_bot.mp h).trans MulOpposite.op_zero.symm))
  obtain ⟨w, ⟨hwx, hwy⟩, hw0⟩ : ∃ w ∈ Ideal.span {MulOpposite.op x} ⊓ Ideal.span {MulOpposite.op y},
      w ≠ 0 := by
    by_contra! h
    exact hu _ _ (hne x hx0) (hne y hy0) ((Submodule.eq_bot_iff _).mpr h)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hwx
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hwy
  intro hbot
  have hmem : x * a.unop ∈ I ⊓ J := by
    refine ⟨I.mul_mem_right _ _ hxI, ?_⟩
    have : x * a.unop = y * b.unop := by
      have := congrArg MulOpposite.unop hb
      simpa using this.symm
    rw [this]; exact J.mul_mem_right _ _ hyJ
  rw [hbot] at hmem
  apply hw0
  have : x * a.unop = 0 := hmem
  simpa using congrArg MulOpposite.op this

/-- A right uniform ring with a nonzero finitely generated left socle is subdirectly
irreducible. -/
theorem P_178_of (h105 : P_105.right R) (h100 : P_100.left R) (h99 : P_99.left R) :
    P_178 R := by
  set S : Ideal R := Ring.socle R with hSdef
  have : Module.Finite R S := ⟨(Submodule.fg_top S).mpr h99⟩
  have : IsArtinian R S := inferInstance
  let f : TwoSidedIdeal R → Submodule R S := fun T => Submodule.comap S.subtype T.asIdeal
  let C : Set (TwoSidedIdeal R) := {T | T ≠ ⊥ ∧ T.asIdeal ≤ S}
  have hC : S.toTwoSided ∈ C := by
    refine ⟨fun h => h100 ?_, fun x hx => ?_⟩
    · rw [Submodule.eq_bot_iff]
      intro x hx
      have : x ∈ S.toTwoSided := Ideal.mem_toTwoSided.mpr hx
      rw [h] at this
      exact this
    · exact Ideal.mem_toTwoSided.mp (TwoSidedIdeal.mem_asIdeal.mp hx)
  obtain ⟨T, ⟨hT0, hTS⟩, hmin⟩ :=
    (InvImage.wf f wellFounded_lt).has_min C ⟨_, hC⟩
  refine ⟨T, hT0, fun J hJ x hxT => ?_⟩
  have hTJ : T ⊓ J ∈ C := ⟨twoSided_inf_ne_bot h105 hT0 hJ,
    fun y hy => hTS (TwoSidedIdeal.mem_asIdeal.mpr
      ((TwoSidedIdeal.mem_inf _).mp (TwoSidedIdeal.mem_asIdeal.mp hy)).1)⟩
  have hmemf : ∀ (T' : TwoSidedIdeal R) (y : S), y ∈ f T' ↔ (y : R) ∈ T' := fun T' y =>
    Submodule.mem_comap.trans TwoSidedIdeal.mem_asIdeal
  have hle : f (T ⊓ J) ≤ f T := fun y hy =>
    (hmemf _ _).mpr ((TwoSidedIdeal.mem_inf _).mp ((hmemf _ _).mp hy)).1
  have heq : f (T ⊓ J) = f T := by
    by_contra hne
    exact hmin _ hTJ (lt_of_le_of_ne hle hne)
  have hxS : x ∈ S := hTS (TwoSidedIdeal.mem_asIdeal.mpr hxT)
  have : (⟨x, hxS⟩ : S) ∈ f (T ⊓ J) := heq ▸ (hmemf _ _).mpr hxT
  exact ((TwoSidedIdeal.mem_inf _).mp ((hmemf _ _).mp this)).2

end UniformSocleSI

variable {R : Type u} [Ring R]

/-- **T_100869** (matching `T_100869/LOG.yaml`): *uniform (R) ∧ nonzero socle (L) ∧ finitely generated
socle (L) ⟹ subdirectly irreducible.* -/
@[dart_ring_theorem]
theorem T_100869 : P_105.right R ∧ P_100.left R ∧ P_99.left R → P_178 R :=
  fun ⟨h105, h100, h99⟩ => UniformSocleSI.P_178_of h105 h100 h99

/-- Mirror of `T_100869`: uniform (L) ∧ nonzero socle (R) ∧ f.g. socle (R) ⟹ s.i. -/
theorem T_100869_left : P_105.left R ∧ P_100.right R ∧ P_99.right R → P_178 R :=
  fun ⟨h105, h100, h99⟩ => P_178.well_defined (RingEquiv.opOp R).symm
    (P_178.symmetric (T_100869 (R := Rᵐᵒᵖ)
      ⟨P_105.well_defined (RingEquiv.opOp R) h105, h100, h99⟩))

end DartLean
