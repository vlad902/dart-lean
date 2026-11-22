module

public import DartLean.Slop.Dimension.ArtinianLocalGlobalDim

@[expose] public section

/-! # A non-projective module that is its own syzygy has infinite projective dimension

If `0 → M → P → M → 0` is exact with `P` projective and `M` not projective, then
`pd M = ∞` (dimension shifting: `pd M < n + 2` forces `pd M < n + 1`), so `gl.dim R = ∞`. -/

universe u

open CategoryTheory

namespace DartLean

namespace SelfSyzygy

variable {R : Type u} [Ring R]

/-- **`gl.dim R = ∞` from a self-syzygy** `0 → M → P → M → 0`, `P` projective, `M` not. -/
theorem globalDimension_eq_top {M P : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [Module.Projective R P]
    (i : M →ₗ[R] P) (f : P →ₗ[R] M) (hex : Function.Exact i f) (hi : Function.Injective i)
    (hf : Function.Surjective f) (hM : ¬ Module.Projective R M) :
    globalDimension.{u} R = ⊤ := by
  let S : ShortComplex (ModuleCat.{u} R) :=
    { X₁ := ModuleCat.of R M
      X₂ := ModuleCat.of R P
      X₃ := ModuleCat.of R M
      f := ModuleCat.ofHom i
      g := ModuleCat.ofHom f
      zero := by ext x; exact hex.apply_apply_eq_zero x }
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hex hi hf
  have hP1 : HasProjectiveDimensionLT S.X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := R) P).mp inferInstance)
  have key : ∀ n : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R M) n := by
    intro n
    induction n with
    | zero =>
      intro h
      have : CategoryTheory.Projective (ModuleCat.of R M) :=
        (projective_iff_hasProjectiveDimensionLE_zero _).mpr h
      exact hM ((IsProjective.iff_projective (R := R) M).mpr this)
    | succ n ih =>
      intro h
      have hP : HasProjectiveDimensionLT S.X₂ (n + 1) :=
        hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
      exact ih (hS.hasProjectiveDimensionLT_X₁ (n + 1) hP h)
  by_contra hne
  obtain ⟨n, hn⟩ := exists_natCast_ge_of_ne_top hne
  exact key n ((globalDimension_le_iff (R := R) n).mp hn (ModuleCat.of R M))

end SelfSyzygy

end DartLean
