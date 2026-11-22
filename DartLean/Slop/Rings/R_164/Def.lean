module

public import DartLean.Slop.Socle.Socle
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import DartLean.Attributes
public import Mathlib.RingTheory.LocalRing.Basic
public import DartLean.Slop.Framework.ZMod

@[expose] public section

namespace DartLean

/-! # DART `RING_000164`: `ℤ[X]/(X², 4X, 8)`

Every element is `a + bX` with `a ∈ ℤ/8` and `b ∈ ℤ/4` (the relation `4X = 0` cuts the
coefficient of `X` down to `ℤ/4`), so the ring has `8 · 4 = 32` elements, matching DART.  As with
`RING_000139` this is a trivial extension `T(ℤ/8, ℤ/4)`, where `ℤ/8` acts on `ℤ/4` through the
reduction map — Mathlib's `TrivSqZeroExt (ZMod 8) (ZMod 4)`.

The `ℤ/8`-module structure on `ℤ/4` is
supplied below by restricting scalars along `ZMod.castHom : ℤ/8 → ℤ/4`. -/

/-- `ℤ/4` as a `ℤ/8`-module, via the reduction ring hom `ℤ/8 → ℤ/4`. -/
instance ZMod4_module_ZMod8 : Module (ZMod 8) (ZMod 4) :=
  Module.compHom (ZMod 4) (ZMod.castHom (show (4 : ℕ) ∣ 8 by norm_num) (ZMod 4))

/-- The same action read on the opposite ring — needed because `TrivSqZeroExt R M` is a
*bimodule* construction. `ℤ/8` is commutative, so the two actions agree. -/
instance ZMod4_module_ZMod8_op : Module (ZMod 8)ᵐᵒᵖ (ZMod 4) :=
  Module.compHom (ZMod 4)
    ((ZMod.castHom (show (4 : ℕ) ∣ 8 by norm_num) (ZMod 4)).comp
      ((RingEquiv.toOpposite (ZMod 8)).symm.toRingHom))

instance : IsCentralScalar (ZMod 8) (ZMod 4) := ⟨fun _ _ ↦ rfl⟩

/-- DART `RING_000164`, `ℤ[X]/(X², 4X, 8) = T(ℤ/8, ℤ/4)`. -/
@[implicit_reducible]
def R_164 := TrivSqZeroExt (ZMod 8) (ZMod 4)

instance : CommRing R_164 := inferInstanceAs (CommRing (TrivSqZeroExt (ZMod 8) (ZMod 4)))

instance : Fintype R_164 := inferInstanceAs (Fintype (ZMod 8 × ZMod 4))

instance : DecidableEq R_164 := inferInstanceAs (DecidableEq (ZMod 8 × ZMod 4))

instance : Nontrivial R_164 := ⟨⟨0, 1, by decide⟩⟩

/-! ### Cardinality `32` -/

/-! ### `R_164` is local -/

theorem R_164_isUnit_iff (a : R_164) : IsUnit a ↔ IsUnit (TrivSqZeroExt.fst a) :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst

instance R_164_isLocalRing : IsLocalRing R_164 := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  rcases DartLean.ZMod8_sq_eq_one_or (TrivSqZeroExt.fst a) with h | h
  · exact Or.inl ((R_164_isUnit_iff a).mpr (IsUnit.of_mul_eq_one _ h))
  · refine Or.inr ((R_164_isUnit_iff (1 - a)).mpr ?_)
    have hfst : TrivSqZeroExt.fst (1 - a) = 1 - TrivSqZeroExt.fst a := rfl
    rw [hfst]
    exact IsUnit.of_mul_eq_one _ h

/-! ### Krull dimension `0` -/

instance R_164_isArtinianRing : IsArtinianRing R_164 := inferInstance

/-! ### Subsets DART records -/

/-! ### Two distinct minimal ideals

`(2X)` and `(4)` are both two-element ideals, hence minimal, and they are distinct — so the socle
of `R_164` is *not* simple.  (Indeed `soc(R_164) = ann(𝔪) = {a + bX : a ∈ {0,4}, b ∈ {0,2}}` has
four elements.) -/

/-- `2X ∈ R_164`. -/
def u_164 : R_164 := TrivSqZeroExt.inr 2

/-- `4 ∈ R_164`. -/
def v_164 : R_164 := TrivSqZeroExt.inl 4

theorem u_164_ne_zero : u_164 ≠ 0 := by decide

theorem v_164_ne_zero : v_164 ≠ 0 := by decide

theorem mul_u_164 (r : R_164) : r * u_164 = 0 ∨ r * u_164 = u_164 := by revert r; decide

theorem mul_v_164 (r : R_164) : r * v_164 = 0 ∨ r * v_164 = v_164 := by revert r; decide

theorem span_u_164_eq : (Ideal.span {u_164} : Set R_164) = {0, u_164} := by
  ext a
  constructor
  · intro ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rcases mul_u_164 r with h | h <;> simp [h]
  · rintro (rfl | rfl)
    · exact Submodule.zero_mem _
    · exact Ideal.mem_span_singleton_self _

theorem span_v_164_eq : (Ideal.span {v_164} : Set R_164) = {0, v_164} := by
  ext a
  constructor
  · intro ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rcases mul_v_164 r with h | h <;> simp [h]
  · rintro (rfl | rfl)
    · exact Submodule.zero_mem _
    · exact Ideal.mem_span_singleton_self _

theorem span_u_164_ne_bot : Ideal.span {u_164} ≠ ⊥ := by
  intro h
  have hmem : u_164 ∈ (⊥ : Ideal R_164) := h ▸ Ideal.mem_span_singleton_self u_164
  exact u_164_ne_zero (by simpa using hmem)

theorem span_v_164_ne_bot : Ideal.span {v_164} ≠ ⊥ := by
  intro h
  have hmem : v_164 ∈ (⊥ : Ideal R_164) := h ▸ Ideal.mem_span_singleton_self v_164
  exact v_164_ne_zero (by simpa using hmem)

theorem isAtom_span_u_164 : IsAtom (Ideal.span {u_164}) := by
  refine ⟨span_u_164_ne_bot, fun J hJ ↦ le_bot_iff.mp fun a ha ↦ ?_⟩
  have hmem : a ∈ (Ideal.span {u_164} : Set R_164) := hJ.le ha
  rw [span_u_164_eq] at hmem
  rcases hmem with rfl | rfl
  · exact Submodule.mem_bot _ |>.mpr rfl
  · exact absurd (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)) hJ.not_ge

theorem isAtom_span_v_164 : IsAtom (Ideal.span {v_164}) := by
  refine ⟨span_v_164_ne_bot, fun J hJ ↦ le_bot_iff.mp fun a ha ↦ ?_⟩
  have hmem : a ∈ (Ideal.span {v_164} : Set R_164) := hJ.le ha
  rw [span_v_164_eq] at hmem
  rcases hmem with rfl | rfl
  · exact Submodule.mem_bot _ |>.mpr rfl
  · exact absurd (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)) hJ.not_ge

theorem span_u_ne_span_v : Ideal.span {u_164} ≠ Ideal.span {v_164} := by
  intro h
  have hmem : v_164 ∈ (Ideal.span {u_164} : Set R_164) := by
    rw [h]; exact Ideal.mem_span_singleton_self v_164
  rw [span_u_164_eq] at hmem
  rcases hmem with h0 | h0
  · exact v_164_ne_zero h0
  · exact absurd h0 (by decide)

/-- **The socle of `ℤ[X]/(X², 4X, 8)` is not simple**: it contains the two distinct minimal
ideals `(2X)` and `(4)`. -/
theorem R_164_socle_not_isAtom : ¬ IsAtom (Ring.socle R_164) := by
  intro hsocle
  have hu : Ideal.span {u_164} ≤ Ring.socle R_164 := by
    rw [socle_eq_sSup_atoms]; exact le_sSup isAtom_span_u_164
  have hv : Ideal.span {v_164} ≤ Ring.socle R_164 := by
    rw [socle_eq_sSup_atoms]; exact le_sSup isAtom_span_v_164
  have hu' : Ideal.span {u_164} = Ring.socle R_164 :=
    ((hsocle.le_iff).mp hu).resolve_left span_u_164_ne_bot
  have hv' : Ideal.span {v_164} = Ring.socle R_164 :=
    ((hsocle.le_iff).mp hv).resolve_left span_v_164_ne_bot
  exact span_u_ne_span_v (hu'.trans hv'.symm)

attribute [dart_ring] R_164

end DartLean
