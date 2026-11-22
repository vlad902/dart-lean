module

public import DartLean.Slop.Dimension.GlobalDimNonReduced

@[expose] public section

/-!
# A left "loop" also forces infinite *right* global dimension

`GlobalDimNonReduced.weakGlobalDim_eq_top_of_retract` proves `weakGlobalDim R = ⊤` from a
self-reproducing cyclic left module `R ⧸ I` (a retract of its syzygy `I`) that is not flat.  Its
proof shows that the character module `(R ⧸ I)⁺`, a **right** module, has infinite injective
dimension.  Since a ring of right global dimension `≤ n` has every right module of injective
dimension `≤ n` (all `Ext^{>n}` vanish), the same data gives `globalDimension Rᵐᵒᵖ = ⊤`.

This is the formal shadow of `wgd R ≤ r.gl.dim R` (weak global dimension is left/right
symmetric), in the special case of a loop.
-/

universe u

open CategoryTheory

namespace DartLean

namespace GlobalDimNonReduced

variable {R : Type u} [Ring R]

/-- If every module has projective dimension `< n`, then every module has injective dimension
`< n` (both say that all `Ext^{≥ n}` vanish). -/
theorem hasInjectiveDimensionLT_of_forall_hasProjectiveDimensionLT {S : Type u} [Ring S] {n : ℕ}
    (h : ∀ M : ModuleCat.{u} S, HasProjectiveDimensionLT M n) (X : ModuleCat.{u} S) :
    HasInjectiveDimensionLT X n :=
  HasInjectiveDimensionLT.mk fun i hi Y e => by
    have := h Y
    exact e.eq_zero_of_hasProjectiveDimensionLT n hi

/-- **Right global dimension `∞` from a left self-reproducing cyclic module** (the right-hand
companion of `weakGlobalDim_eq_top_of_retract`, same hypotheses). -/
theorem globalDimension_op_eq_top_of_retract (I : Ideal R) (ι : (R ⧸ I) →ₗ[R] I)
    (φ : I →ₗ[R] (R ⧸ I)) (hφι : ∀ x, φ (ι x) = x) {v : R} (hvI : v ∈ I)
    (hv : ∀ l ∈ I, v * l ≠ v) :
    globalDimension.{u} Rᵐᵒᵖ = ⊤ := by
  have key : ∀ n : ℕ, ¬ HasInjectiveDimensionLT
      (ModuleCat.of Rᵐᵒᵖ (RightDual R (R ⧸ I))) (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro h
      have : Injective (ModuleCat.of Rᵐᵒᵖ (RightDual R (R ⧸ I))) :=
        injective_iff_hasInjectiveDimensionLT_one.mpr h
      exact not_injective_rightDual_quotient I hvI hv
        (Module.injective_module_of_injective_object _ _)
    | succ n ih =>
      intro h
      have hex : Function.Exact I.subtype I.mkQ := by
        intro x
        simp
      have hS := dualShortComplex_shortExact I.subtype I.mkQ
        (fun k ↦ hex.apply_apply_eq_zero k) Subtype.val_injective hex I.mkQ_surjective
      have hRinj : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R R)) (n + 1) := by
        have : Module.Injective Rᵐᵒᵖ (RightDual R R) :=
          (baer_rightDual_of_isFlat (isFlat_of_projective R)).injective
        have := Module.injective_object_of_injective_module Rᵐᵒᵖ (RightDual R R)
        have := injective_iff_hasInjectiveDimensionLT_one.mp this
        exact hasInjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
      have hI : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R I)) (n + 1) :=
        hS.hasInjectiveDimensionLT_X₃ (n + 1) hRinj h
      let r : Retract (ModuleCat.of Rᵐᵒᵖ (RightDual R (R ⧸ I)))
          (ModuleCat.of Rᵐᵒᵖ (RightDual R I)) :=
        ⟨ModuleCat.ofHom (RightDual.dualMap φ), ModuleCat.ofHom (RightDual.dualMap ι),
          ModuleCat.hom_ext (LinearMap.ext fun χ ↦ RightDual.ext fun x ↦ by
            change χ (φ (ι x)) = χ x
            rw [hφι])⟩
      exact ih (@Retract.hasInjectiveDimensionLT _ _ _ _ _ r (n + 1) hI)
  by_contra hne
  obtain ⟨n, hn⟩ := exists_natCast_ge_of_ne_top hne
  exact key n (hasInjectiveDimensionLT_of_forall_hasProjectiveDimensionLT
    ((globalDimension_le_iff (R := Rᵐᵒᵖ) n).mp hn) _)

/-- **Right global dimension `∞` from a left loop** (right-hand companion of
`weakGlobalDim_eq_top_of_loop_char'`, same hypotheses). -/
theorem globalDimension_op_eq_top_of_loop_char' {K : Type*} [Ring K] (χ : R →+* K)
    (hχ : Function.Surjective χ) {v : R} (hvχ : χ v = 0)
    (hIv : ∀ a, χ a = 0 → a * v = 0) (hbase : ∀ a, χ a = 0 → v * a ≠ v)
    (β : RingHom.ker χ →+ K) (hβ : ∀ (r : R) (x : RingHom.ker χ), β (r • x) = χ r * β x)
    (hβv : β ⟨v, hvχ⟩ = 1) :
    globalDimension.{u} Rᵐᵒᵖ = ⊤ := by
  classical
  let I : Ideal R := RingHom.ker χ
  let σ : K → R := fun k => (hχ k).choose
  have hσ : ∀ k, χ (σ k) = k := fun k => (hχ k).choose_spec
  have hmk : ∀ a b : R, χ a = χ b →
      (Submodule.Quotient.mk a : R ⧸ I) = Submodule.Quotient.mk b := by
    intro a b h
    rw [Submodule.Quotient.eq]
    change χ (a - b) = 0
    rw [map_sub, h, sub_self]
  let φ : I →ₗ[R] (R ⧸ I) :=
    { toFun := fun x => Submodule.Quotient.mk (σ (β x))
      map_add' := fun x y => by
        rw [← Submodule.Quotient.mk_add]
        apply hmk
        rw [map_add, hσ, map_add, hσ, hσ]
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul]
        apply hmk
        rw [hσ, map_mul, hσ]
        exact hβ r x }
  have hφ : φ ⟨v, hvχ⟩ = Submodule.Quotient.mk 1 := by
    apply hmk
    rw [hσ, map_one]
    exact hβv
  let g : R →ₗ[R] I := LinearMap.toSpanSingleton R I ⟨v, hvχ⟩
  have hg : I ≤ LinearMap.ker g := fun a ha => by
    rw [LinearMap.mem_ker]
    exact Subtype.ext (by simpa [g] using hIv a ha)
  let ι : (R ⧸ I) →ₗ[R] I := I.liftQ g hg
  have hφι : ∀ x, φ (ι x) = x := by
    intro x
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I x
    have : ι (Submodule.Quotient.mk r) = r • (⟨v, hvχ⟩ : I) := by
      rw [Submodule.liftQ_apply]; rfl
    rw [this, map_smul, hφ, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  exact globalDimension_op_eq_top_of_retract I ι φ hφι hvχ fun l hl => hbase l hl

end GlobalDimNonReduced

end DartLean
