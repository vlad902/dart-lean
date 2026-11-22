module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.QuasiFrobenius.OsofskyPF

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

/-! # `T_100156` — a quasi-Frobenius ring that is not semisimple has infinite global dimension

**Citation** (`T_100156/CITE.yaml`): G. Puninski, *Serial Rings*, Kluwer (2001), Exercise 8.33,
p. 110: a serial QF ring that is not semisimple has infinite (left and right) global dimension.
The general statement (without seriality) is C. Faith, *Algebra II: Ring Theory*, Grundlehren 191
(1976), Exercise 24.24, p. 218: *if `A` is QF then `gl.dim A = 0` or `∞`*.

**Generalization.**  The entry assumes *serial (both sides)*; `T_100156` drops it (Faith's form):
*QF ∧ ¬semisimple ⟹ left and right global dimension `= ∞`*.  The entry's form is
`T_100156_entry`.

Proof (left-handed; `R` left Noetherian and left self-injective, which is `P_19`): by induction on
`n`, a finitely generated module `M` with `pd M ≤ n` is projective.  For `n + 1`, take
`0 → K → Rᵏ → M → 0`; `K` is finitely generated (Noetherian) with `pd K ≤ n`, hence projective,
hence a retract of some `Rᵐ`, hence injective (`Rᵐ` is injective); so the sequence splits and `M`
is a summand of `Rᵏ`.  If `gl.dim R ≤ n` then every `R ⧸ I` is projective and `R` is semisimple. -/

variable {R : Type u} [Ring R]

/-- Over a left Noetherian, left self-injective ring, a finitely generated module of finite
projective dimension is projective. -/
theorem projective_of_hasProjectiveDimensionLE_of_injective [IsNoetherianRing R]
    (hinj : Module.Injective R R) (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLE (ModuleCat.of R M) n → Module.Projective R M := by
  induction n with
  | zero =>
    intro M _ _ _ h
    exact (IsProjective.iff_projective (R := R) M).mpr
      ((projective_iff_hasProjectiveDimensionLE_zero _).mpr h)
  | succ n ih =>
    intro M _ _ _ h
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    let S : ShortComplex (ModuleCat.{u} R) :=
      { X₁ := ModuleCat.of R (LinearMap.ker f)
        X₂ := ModuleCat.of R (Fin k → R)
        X₃ := ModuleCat.of R M
        f := ModuleCat.ofHom (LinearMap.ker f).subtype
        g := ModuleCat.ofHom f
        zero := by ext x; simp }
    have hS : S.ShortExact :=
      ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_ker_map f)
        Subtype.val_injective hf
    have h2 : HasProjectiveDimensionLT S.X₂ (n + 1) := by
      have : HasProjectiveDimensionLT S.X₂ 1 :=
        projective_iff_hasProjectiveDimensionLT_one.mp
          ((IsProjective.iff_projective (R := R) (Fin k → R)).mp inferInstance)
      exact hasProjectiveDimensionLT_of_ge S.X₂ 1 (n + 1) (by omega)
    have hK : Module.Projective R (LinearMap.ker f) :=
      ih _ (hS.hasProjectiveDimensionLT_X₁ (n + 1) h2 h)
    -- `K` is a retract of some `Rᵐ`, hence injective
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' R (LinearMap.ker f)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
    have : Module.Injective R R := hinj
    have hKinj : Module.Injective R (LinearMap.ker f) :=
      injective_of_retract inferInstance s p fun x => LinearMap.congr_fun hs x
    obtain ⟨ρ, hρ⟩ := hKinj.out (LinearMap.ker f).subtype Subtype.val_injective LinearMap.id
    have hsplit := ((LinearMap.exact_subtype_ker_map f).split_tfae Subtype.val_injective
      hf).out 2 1
    obtain ⟨l, hl⟩ := hsplit.mp ⟨ρ, LinearMap.ext hρ⟩
    exact Module.Projective.of_split l f hl

/-- Left-handed core: a left Noetherian, left self-injective, non-semisimple ring has infinite
left global dimension. -/
theorem globalDimension_eq_top_of_P_19 (hqf : P_19 R) (hss : ¬ P_5 R) :
    globalDimension.{u} R = ⊤ := by
  obtain ⟨hnoeth, hinj⟩ := hqf
  have : IsNoetherianRing R := hnoeth
  by_contra htop
  obtain ⟨n, hn⟩ : ∃ n : ℕ, globalDimension.{u} R ≤ n := by
    induction h : globalDimension.{u} R using WithBot.recBotCoe with
    | bot => exact ⟨0, bot_le⟩
    | coe a =>
      induction a using ENat.recTopCoe with
      | top => exact absurd h htop
      | coe a => exact ⟨a, le_rfl⟩
  have hproj : ∀ I : Ideal R, Module.Projective R (R ⧸ I) := fun I =>
    projective_of_hasProjectiveDimensionLE_of_injective hinj n _
      ((globalDimension_le_iff (R := R) n).mp hn (ModuleCat.of R (R ⧸ I)))
  exact hss ((isSemisimpleModule_iff R R).mpr
    ⟨fun I => exists_isCompl_of_projective_quotient I (hproj I)⟩)

/-- **T_100156**, generalized (DaRT `0 ∧ ¬0 ⟹ DIM_000004 = ∞ on both sides`):
*quasi-Frobenius ∧ not semisimple ⟹ left and right global dimension are infinite*. -/
@[dart_ring_theorem]
theorem T_100156 : P_19 R ∧ ¬ P_5 R → globalDimension.{u} R = ⊤ ∧ globalDimension.{u} Rᵐᵒᵖ = ⊤ :=
  fun ⟨hqf, hss⟩ => ⟨globalDimension_eq_top_of_P_19 hqf hss,
    globalDimension_eq_top_of_P_19 (P_19.symmetric hqf)
      fun h => hss ((SymmetricRingProperty.symmetric_iff R P_5).mpr h)⟩

/-- **T_100156** as stated (Puninski Ex. 8.33): *serial (both sides) ∧ QF ∧ ¬semisimple ⟹
gl.dim = ∞ on both sides*. -/
theorem T_100156_entry :
    P_77.left R ∧ P_77.right R ∧ P_19 R ∧ ¬ P_5 R →
      globalDimension.{u} R = ⊤ ∧ globalDimension.{u} Rᵐᵒᵖ = ⊤ :=
  fun ⟨_, _, hqf, hss⟩ => T_100156 ⟨hqf, hss⟩

end DartLean
