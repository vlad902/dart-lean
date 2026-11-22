module

public import DartLean.Slop.Dimension.GlobalDimensionSymmetric

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

/-! # Infinite flat dimension from a chain of "bad" short exact sequences

A **bad relation** in a module `M` over a commutative ring `R` is a pair `(a, m)` with `a • m = 0`
but `m ∉ (0 : a) M`.  A flat module has none (this is the one-relation case of Lazard's equational
criterion); here we only need the dual form, `not_injective_rightDual`: *if `M` has a bad relation
then its character module `M⁺` (`RightDual R M`) is not injective.*

`weakGlobalDim_eq_top_of_chain` turns this into a lower bound on the weak global dimension.
Suppose a class `P` of modules over an `R`-algebra `Q` (flat over `R`, every element a fraction
`r / s`) is such that every member `M` has a bad relation and sits in a short exact sequence
`0 → K → F → M → 0` with `F` flat over `Q` and `K` again in `P`.  Dualizing these sequences gives
`0 → M⁺ → F⁺ → K⁺ → 0` with `F⁺` injective (Lambek), so `id M⁺ < n + 2` forces `id K⁺ < n + 1`;
since no `M⁺` is injective, every `M⁺` has infinite injective dimension, hence (restricted to `R`)
every `M ∈ P` has infinite flat dimension and `weakGlobalDim R = ⊤`.  The algebra `Q` is there so
that the construction can be run over a localization `Q = S⁻¹R` (Osofsky localizes at the
regular elements) while the conclusion is about `R`; take `Q = R` otherwise.

This argument does not use any form of Kaplansky's theorem (projective modules over local rings
are free), nor `Tor`: injective-dimension shifting is Mathlib's (via `Ext`). -/

namespace BadRelation

section CommRing

variable {R : Type u} [CommRing R]

/-- The annihilator `(0 : a)` of an element `a` of a commutative ring. -/
def ann (a : R) : Ideal R := Submodule.annihilator (R ∙ a)

theorem mem_ann {a s : R} : s ∈ ann a ↔ s * a = 0 := by
  simp [ann]

/-- `M` has a **bad relation**: `a • m = 0` with `m ∉ (0 : a) M`.  Flat modules have none. -/
def HasBadRelation (R : Type u) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∃ (a : R) (m : M), a • m = 0 ∧ m ∉ ann a • (⊤ : Submodule R M)

theorem HasBadRelation.of_linearEquiv {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (h : HasBadRelation R M) (e : M ≃ₗ[R] N) :
    HasBadRelation R N := by
  obtain ⟨a, m, ham, hm⟩ := h
  refine ⟨a, e m, by rw [← map_smul, ham, map_zero], fun hmem ↦ hm ?_⟩
  have key : ∀ n ∈ ann a • (⊤ : Submodule R N), e.symm n ∈ ann a • (⊤ : Submodule R M) :=
    fun n hn ↦ Submodule.smul_induction_on hn
      (fun p hp n _ ↦ by rw [map_smul]; exact Submodule.smul_mem_smul hp Submodule.mem_top)
      (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
  simpa using key _ hmem

/-- **A module with a bad relation has a non-injective character module.**  If `a • m = 0` and
`m ∉ N := (0 : a) M`, pick a character `χ` of `M` vanishing on `N` with `χ m ≠ 0`.  The map
`z ↦ z • χ` on `Rᵐᵒᵖ` kills the kernel of `z ↦ z · a`, so it induces a map on the right ideal
`a R`; an extension `G : Rᵐᵒᵖ → M⁺` would give `χ = a · G 1`, whence `χ m = G 1 (a • m) = 0`. -/
theorem not_injective_rightDual {M : Type u} [AddCommGroup M] [Module R M]
    (h : HasBadRelation R M) : ¬ Module.Injective Rᵐᵒᵖ (RightDual R M) := by
  intro hinj
  obtain ⟨a, m, ham, hm⟩ := h
  set N := ann a • (⊤ : Submodule R M)
  have hne : (Submodule.Quotient.mk m : M ⧸ N) ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
  let c' : (M ⧸ N) →+ AddCircle (1 : ℚ) := c
  let χ : RightDual R M := RightDual.ofHom (c'.comp N.mkQ.toAddMonoidHom)
  have hχN : ∀ n ∈ N, χ n = 0 := fun n hn ↦ by
    change c' (Submodule.Quotient.mk n) = 0
    rw [(Submodule.Quotient.mk_eq_zero N).mpr hn, map_zero]
  let ψ : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (MulOpposite.op a)
  let φ : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] RightDual R M := LinearMap.toSpanSingleton Rᵐᵒᵖ (RightDual R M) χ
  have hker : LinearMap.ker ψ ≤ LinearMap.ker φ := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    have hz' : z.unop * a = 0 := by
      have := congrArg MulOpposite.unop hz
      simpa [ψ, mul_comm] using this
    refine RightDual.ext fun m' ↦ ?_
    change χ (z.unop • m') = 0
    exact hχN _ (Submodule.smul_mem_smul (mem_ann.mpr hz') Submodule.mem_top)
  let f := (LinearMap.ker ψ).liftQ ψ le_rfl
  have hf : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  obtain ⟨G, hG⟩ := hinj.out f hf ((LinearMap.ker ψ).liftQ φ hker)
  have h1 : G (MulOpposite.op a) = χ := by
    have := hG (Submodule.Quotient.mk 1)
    simp only [f, Submodule.liftQ_apply] at this; simpa [ψ, φ] using this
  have h2 : χ m = 0 := by
    rw [← h1]
    have : G (MulOpposite.op a) = MulOpposite.op a • G 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [this, RightDual.smul_apply, MulOpposite.unop_op, ham, map_zero]
  exact hc h2

end CommRing

/-! ## Restriction of scalars along `R → Q` -/

section Restrict

variable {R : Type u} [CommRing R] {Q : Type u} [CommRing Q] [Algebra R Q]

/-- A `Q`-module viewed as an `R`-module. -/
noncomputable abbrev res (M : ModuleCat.{u} Q) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (algebraMap R Q)).obj M

/-- A `Q`-linear map viewed as an `R`-linear map. -/
noncomputable def resMap {M N : ModuleCat.{u} Q} (f : M →ₗ[Q] N) :
    res (R := R) M →ₗ[R] res (R := R) N :=
  ((ModuleCat.restrictScalars (algebraMap R Q)).map (ModuleCat.ofHom f)).hom

@[simp] theorem resMap_apply {M N : ModuleCat.{u} Q} (f : M →ₗ[Q] N) (x : M) :
    resMap (R := R) f x = f x := rfl

instance (M : ModuleCat.{u} Q) : IsScalarTower R Q (res (R := R) M) :=
  ⟨fun r q m ↦ by
    change (r • q) • m = algebraMap R Q r • q • m
    rw [Algebra.smul_def, mul_smul]⟩

theorem isFlat_res [Module.Flat R Q] (F : ModuleCat.{u} Q) [Module.Flat Q F] :
    IsFlat R (res (R := R) F) := by
  rw [isFlat_iff_flat]
  have : Module.Flat Q (res (R := R) F) := ‹Module.Flat Q F›
  exact Module.Flat.trans R Q _

/-- A bad relation over `Q` restricts to one over `R`, when every element of `Q` is a fraction. -/
theorem hasBadRelation_res
    (hfrac : ∀ a : Q, ∃ r s : R, IsUnit (algebraMap R Q s) ∧ a * algebraMap R Q s = algebraMap R Q r)
    {M : ModuleCat.{u} Q} (h : HasBadRelation Q M) : HasBadRelation R (res (R := R) M) := by
  obtain ⟨a, m, ham, hm⟩ := h
  obtain ⟨r, s, hs, hrs⟩ := hfrac a
  refine ⟨r, m, ?_, fun hmem ↦ hm ?_⟩
  · change algebraMap R Q r • m = 0
    rw [← hrs, mul_comm, mul_smul, ham, smul_zero]
  · refine Submodule.smul_induction_on hmem (fun p hp n _ ↦ ?_) (fun x y hx hy ↦ add_mem hx hy)
    change algebraMap R Q p • (show M from n) ∈ _
    refine Submodule.smul_mem_smul (mem_ann.mpr ?_) Submodule.mem_top
    have hp' : algebraMap R Q p * algebraMap R Q r = 0 := by
      rw [← map_mul, mem_ann.mp hp, map_zero]
    have : algebraMap R Q p * a * algebraMap R Q s = 0 := by rw [mul_assoc, hrs, hp']
    exact hs.mul_left_eq_zero.mp this

end Restrict

/-! ## The dimension-shifting argument -/

section Shift

variable {R : Type u} [CommRing R] {Q : Type u} [CommRing Q] [Algebra R Q] [Module.Flat R Q]

/-- The hypotheses of `weakGlobalDim_eq_top_of_chain`: every member of `P` has a bad relation and
is the quotient of a flat module by a member of `P`. -/
structure BadChain (R : Type u) [CommRing R] (Q : Type u) [CommRing Q] [Algebra R Q]
    (P : ModuleCat.{u} Q → Prop) : Prop where
  frac : ∀ a : Q, ∃ r s : R, IsUnit (algebraMap R Q s) ∧ a * algebraMap R Q s = algebraMap R Q r
  bad : ∀ M, P M → HasBadRelation Q M
  step : ∀ M, P M → ∃ (K F : ModuleCat.{u} Q) (_ : Module.Flat Q F) (i : K →ₗ[Q] F)
    (p : F →ₗ[Q] M), Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p ∧ P K

theorem BadChain.not_hasInjectiveDimensionLT {P : ModuleCat.{u} Q → Prop}
    (hP : BadChain R Q P) (n : ℕ) :
    ∀ M, P M → ¬ HasInjectiveDimensionLT
      (ModuleCat.of Rᵐᵒᵖ (RightDual R (res (R := R) M))) (n + 1) := by
  induction n with
  | zero =>
    intro M hM h
    have : Injective (ModuleCat.of Rᵐᵒᵖ (RightDual R (res (R := R) M))) :=
      injective_iff_hasInjectiveDimensionLT_one.mpr h
    exact not_injective_rightDual (hasBadRelation_res hP.frac (hP.bad M hM))
      (Module.injective_module_of_injective_object _ _)
  | succ n ih =>
    intro M hM h
    obtain ⟨K, F, _, i, p, hi, hex, hp, hK⟩ := hP.step M hM
    have hexR : Function.Exact (resMap (R := R) i) (resMap (R := R) p) := hex
    have hS := dualShortComplex_shortExact (resMap (R := R) i) (resMap (R := R) p)
      (fun k ↦ hexR.apply_apply_eq_zero k) hi hexR hp
    have hFinj : HasInjectiveDimensionLT
        (ModuleCat.of Rᵐᵒᵖ (RightDual R (res (R := R) F))) (n + 1) := by
      have : Module.Injective Rᵐᵒᵖ (RightDual R (res (R := R) F)) :=
        (baer_rightDual_of_isFlat (isFlat_res F)).injective
      have := Module.injective_object_of_injective_module Rᵐᵒᵖ (RightDual R (res (R := R) F))
      have := injective_iff_hasInjectiveDimensionLT_one.mp this
      exact hasInjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
    exact ih K hK (hS.hasInjectiveDimensionLT_X₃ (n + 1) hFinj h)

theorem BadChain.not_hasFlatDimensionLT {P : ModuleCat.{u} Q → Prop}
    (hP : BadChain R Q P) {M : ModuleCat.{u} Q} (hM : P M) (n : ℕ) :
    ¬ HasFlatDimensionLT n (res (R := R) M) := fun h ↦
  hP.not_hasInjectiveDimensionLT n M hM
    (hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT (n + 1) _
      (hasFlatDimensionLT_succ n _ h))

theorem BadChain.flatDimension_eq_top {P : ModuleCat.{u} Q → Prop}
    (hP : BadChain R Q P) {M : ModuleCat.{u} Q} (hM : P M) :
    flatDimension (res (R := R) M) = ⊤ := by
  have h : ∀ n : ℕ, ¬ flatDimension (res (R := R) M) < n := fun n hlt ↦
    hP.not_hasFlatDimensionLT hM n (flatDimension_lt_iff.mp hlt)
  rcases hfd : flatDimension (res (R := R) M) with _ | k
  · exact absurd (by rw [hfd]; exact WithBot.bot_lt_coe _) (h 0)
  · induction k with
    | top => rfl
    | coe k =>
      refine absurd ?_ (h (k + 1))
      rw [hfd]
      exact WithBot.coe_lt_coe.mpr (by exact_mod_cast Nat.lt_succ_self k)

/-- **A bad chain forces infinite weak global dimension.** -/
theorem BadChain.weakGlobalDim_eq_top {P : ModuleCat.{u} Q → Prop}
    (hP : BadChain R Q P) {M : ModuleCat.{u} Q} (hM : P M) : weakGlobalDim R = ⊤ :=
  top_le_iff.mp ((hP.flatDimension_eq_top hM).symm.le.trans
    (le_iSup (fun N : ModuleCat.{u} R ↦ flatDimension N) _))

end Shift

end BadRelation

end DartLean
