module

public import DartLean.Slop.Rings.R_58.Def
public import DartLean.Slop.Modules.FredholmIndex

@[expose] public section

namespace DartLean

/-! # The Fredholm index on the units of `R_58`

A lift `X ∈ End_ℚ(ℚ^(ℕ))` of a unit of `R_58 = End/F` is Fredholm: with `Y` a lift of the inverse,
`ker X ⊆ ker (Y X)` and `range X ⊇ range (X Y)`, and `Y X`, `X Y` are finite-rank perturbations of
the identity.  The index of a lift does not depend on the lift (finite-rank perturbation
invariance, `FredholmIndex.index_eq_of_hasFiniteRange_sub`), and is additive (`index_comp`).  This
gives `R_58.indQ : R_58ˣ → ℤ` with `indQ (u * v) = indQ u + indQ v`.

Also: a Fredholm map that is injective with index `0` is surjective. -/

namespace R_58

open LinearMap Submodule Module

section General

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- `f` has finite-dimensional kernel and cokernel. -/
structure IsFred (f : V →ₗ[k] V) : Prop where
  ker : FiniteDimensional k (LinearMap.ker f)
  coker : FiniteDimensional k (V ⧸ LinearMap.range f)

theorem IsFred.of_sub {u v : V →ₗ[k] V} (hu : IsFred u) (h : (u - v).HasFiniteRange) :
    IsFred v ∧ v.index = u.index := by
  have := hu.ker
  have := hu.coker
  obtain ⟨h1, h2, h3⟩ := FredholmIndex.index_eq_of_hasFiniteRange_sub u v h
  exact ⟨⟨h1, h2⟩, h3⟩

theorem isFred_id : IsFred (LinearMap.id : V →ₗ[k] V) := by
  refine ⟨?_, ?_⟩
  · rw [ker_id]; infer_instance
  · rw [range_id]; infer_instance

theorem IsFred.comp {f g : V →ₗ[k] V} (hf : IsFred f) (hg : IsFred g) :
    IsFred (g ∘ₗ f) ∧ (g ∘ₗ f).index = g.index + f.index := by
  have := hf.ker
  have := hf.coker
  have := hg.ker
  have := hg.coker
  refine ⟨⟨?_, ?_⟩, index_comp g f⟩
  · rw [ker_comp]; infer_instance
  · rw [range_comp]; infer_instance

/-- **Lifts of units are Fredholm**: `X` with `Y ∘ X ≈ 1` and `X ∘ Y ≈ 1` modulo finite rank. -/
theorem isFred_of_inv {X Y : V →ₗ[k] V} (h1 : (Y ∘ₗ X - LinearMap.id).HasFiniteRange)
    (h2 : (X ∘ₗ Y - LinearMap.id).HasFiniteRange) : IsFred X := by
  have hYX := (isFred_id.of_sub (u := LinearMap.id) (v := Y ∘ₗ X)
    (by rw [← neg_sub]; exact h1.neg)).1
  have hXY := (isFred_id.of_sub (u := LinearMap.id) (v := X ∘ₗ Y)
    (by rw [← neg_sub]; exact h2.neg)).1
  have := hYX.ker
  have := hXY.coker
  refine ⟨?_, ?_⟩
  · exact Submodule.finiteDimensional_of_le (ker_le_ker_comp X Y)
  · exact Module.Finite.of_surjective (factor (range_comp_le_range Y X)) (factor_surjective _)

/-- An injective Fredholm map of index `0` is surjective. -/
theorem IsFred.surjective_of_injective {f : V →ₗ[k] V} (hf : IsFred f)
    (hinj : Function.Injective f) (h0 : f.index = 0) : Function.Surjective f := by
  have := hf.coker
  rw [index_of_injective hinj] at h0
  have hq : finrank k (V ⧸ range f) = 0 := by omega
  rw [← range_eq_top]
  have : Subsingleton (V ⧸ range f) := Module.finrank_zero_iff.mp hq
  exact Submodule.Quotient.subsingleton_iff.mp this

end General

/-! ### The index on `R_58ˣ` -/

local notation "V" => (ℕ →₀ ℚ)

theorem mk_eq_mk_iff {X Y : Module.End ℚ V} :
    R_58.mk X = R_58.mk Y ↔ (X - Y).HasFiniteRange := by
  rw [← sub_eq_zero, ← map_sub, R_58.mk_eq_zero_iff, mem_R_58S, hasFiniteRange_iff_range]

theorem mk_eq_one_iff {X : Module.End ℚ V} :
    R_58.mk X = 1 ↔ (X - LinearMap.id).HasFiniteRange := by
  rw [← map_one R_58.mk, mk_eq_mk_iff]
  rfl

/-- A chosen lift. -/
noncomputable def lift (x : R_58) : R_15 := (R_58.mk_surjective x).choose

@[simp] theorem mk_lift (x : R_58) : R_58.mk (lift x) = x :=
  (R_58.mk_surjective x).choose_spec

/-- Any lift of a unit is Fredholm. -/
theorem isFred_of_isUnit {X : R_15} (h : IsUnit (R_58.mk X)) :
    IsFred (X : Module.End ℚ V) := by
  obtain ⟨u, hu⟩ := h
  set Y := lift (↑u⁻¹ : R_58)
  refine isFred_of_inv (Y := (Y : Module.End ℚ V)) ?_ ?_
  · have : R_58.mk (Y * X) = 1 := by rw [map_mul, mk_lift, ← hu, Units.inv_mul]
    exact mk_eq_one_iff.mp this
  · have : R_58.mk (X * Y) = 1 := by rw [map_mul, mk_lift, ← hu, Units.mul_inv]
    exact mk_eq_one_iff.mp this

/-- **The index of a unit of `R_58`**, via any lift. -/
noncomputable def indQ (u : R_58ˣ) : ℤ := LinearMap.index (lift (u : R_58) : Module.End ℚ V)

theorem indQ_eq (u : R_58ˣ) {X : R_15} (hX : R_58.mk X = u) :
    indQ u = LinearMap.index (X : Module.End ℚ V) := by
  have hF := isFred_of_isUnit (X := lift (u : R_58)) (by rw [mk_lift]; exact u.isUnit)
  have h : R_58.mk (lift (u : R_58)) = R_58.mk X := by rw [mk_lift, hX]
  exact ((hF.of_sub (mk_eq_mk_iff.mp h)).2).symm

theorem indQ_mul (u v : R_58ˣ) : indQ (u * v) = indQ u + indQ v := by
  have hu := isFred_of_isUnit (X := lift (u : R_58)) (by rw [mk_lift]; exact u.isUnit)
  have hv := isFred_of_isUnit (X := lift (v : R_58)) (by rw [mk_lift]; exact v.isUnit)
  rw [indQ_eq (u * v) (X := lift (u : R_58) * lift (v : R_58))
    (by rw [map_mul, mk_lift, mk_lift, Units.val_mul])]
  exact (hv.comp hu).2

@[simp] theorem indQ_one : indQ 1 = 0 := by
  rw [indQ_eq 1 (X := 1) (by rw [map_one, Units.val_one])]
  exact index_id

/-- The index as a group homomorphism `R_58ˣ →* Multiplicative ℤ`. -/
noncomputable def indHom : R_58ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (indQ u)
  map_one' := by simp
  map_mul' u v := by rw [indQ_mul, ofAdd_add]

end R_58

end DartLean
