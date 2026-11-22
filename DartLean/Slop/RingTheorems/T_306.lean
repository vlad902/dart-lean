module

public import DartLean.Slop.RingProperties.P_18.Def
public import DartLean.Slop.RingProperties.P_121.Def
public import Mathlib.RingTheory.LocalProperties.InjectiveDimension

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

namespace T_306

variable (R : Type u) [CommRing R]

/-- A self-injective ring has injective dimension `0` over itself, in particular `≠ ⊤`. -/
theorem injectiveDimension_ne_top_of_injective (h : Module.Injective R R) :
    injectiveDimension (ModuleCat.of R R) ≠ ⊤ := by
  refine (injectiveDimension_ne_top_iff _).mpr ⟨0, ?_⟩
  change HasInjectiveDimensionLT (ModuleCat.of R R) 1
  exact injective_iff_hasInjectiveDimensionLT_one.mp
    (Module.injective_object_of_injective_module (inj := h))

/-- **A Noetherian ring of finite self-injective dimension is Gorenstein.**

`IsGorensteinRing R` asks for `IsGorensteinLocalRing (Localization.AtPrime p)` at every prime `p`,
i.e. `injectiveDimension (ModuleCat.of Rₚ Rₚ) ≠ ⊤`. Since `Rₚ` is the localization of the
`R`-module `R` at `p.primeCompl`, Mathlib's
`ModuleCat.injectiveDimension_le_injectiveDimension_of_isLocalizedModule` (which needs
`IsNoetherianRing R`) bounds that dimension by `injectiveDimension (ModuleCat.of R R)`.

This is exactly the argument of PR #32035's `isGoresteinLocalRing_localization`, with the
hypothesis `IsGorensteinLocalRing R` — which additionally demands `IsLocalRing R`, and is only
ever used there through `(isGorensteinLocalRing_def R).mp` — replaced by the injective-dimension
bound it supplies. `R` itself need not be local. -/
theorem isGorensteinRing_of_injectiveDimension_ne_top [IsNoetherianRing R]
    (h : injectiveDimension (ModuleCat.of R R) ≠ ⊤) : IsGorensteinRing R := by
  refine (isGorensteinRing_def R).mpr fun p hp ↦ ?_
  rw [isGorensteinLocalRing_def]
  have le := (ModuleCat.of R R).injectiveDimension_le_injectiveDimension_of_isLocalizedModule
    p.primeCompl
  have hne : injectiveDimension ((ModuleCat.of R R).localizedModule p.primeCompl) ≠ ⊤ :=
    ne_top_of_le_ne_top h le
  let e' : LocalizedModule p.primeCompl R ≃ₗ[R] Localization.AtPrime p :=
    IsLocalizedModule.linearEquiv p.primeCompl
      (LocalizedModule.mkLinearMap p.primeCompl R) (Algebra.linearMap R (Localization.AtPrime p))
  let e : ((ModuleCat.of R R).localizedModule p.primeCompl) ≅
      (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) :=
    ((Shrink.linearEquiv.{u} (Localization.AtPrime p) _).trans
      (e'.extendScalarsOfIsLocalization p.primeCompl (Localization.AtPrime p))).toModuleIso
  simpa [← injectiveDimension_eq_of_iso e] using hne

end T_306

variable {R : Type u} [Ring R]

/-- DART `LOG_000306` (`app = "ring"`, `active = true`, `variety = 0`, all side codes `0`):
*"ring is Frobenius AND ring is commutative `===>` ring is Gorenstein."*

`P_18` ("Frobenius") is `P_19 R ∧ Nonempty (↥(socle R) ≃ₗ[R] R ⧸ J(R))`, and `P_19`
("quasi-Frobenius") is `IsNoetherianRing R ∧ Module.Injective R R`. `P_121` ("Gorenstein") is
`IsNoetherianRing R ∧ IsGorensteinRing R` for the `CommRing` structure supplied by `P_1`.

So the Noetherian conjunct of the conclusion is a projection out of the hypothesis, and the whole
content is `IsGorensteinRing R` for a commutative, Noetherian, self-injective `R`. Because
`IsGorensteinLocalRing` is *defined* as finiteness of the self-injective dimension (PR #31884),
this needs no Artinian-ness, no structure theory, and no socle computation: `R` self-injective
gives `injectiveDimension (ModuleCat.of R R) = 0`
(`T_306.injectiveDimension_ne_top_of_injective`), and injective dimension does not grow under
localization over a Noetherian ring (Mathlib's
`ModuleCat.injectiveDimension_le_injectiveDimension_of_isLocalizedModule`), so every
`Localization.AtPrime p` has finite self-injective dimension
(`T_306.isGorensteinRing_of_injectiveDimension_ne_top`).

**The socle conjunct of `P_18` is not used.** What is actually proved is the stronger
`P_19 R ∧ P_1 R → P_121 R` (commutative quasi-Frobenius ⟹ Gorenstein). This is not a gap in DART:
`LOG_000184` ("ring is commutative AND ring is quasi-Frobenius `===>` ring is Frobenius") already
lets DART's engine derive the stronger form from this rule, so nothing is missing upstream.

**Citation.** DART records `citation: []` for `LOG_000306` — it asserts the rule with no
reference at all, so there is no source to check the statement against. The standard textbook
statement is Bruns–Herzog, *Cohen–Macaulay Rings*, Thm. 3.2.10 together with Def. 3.1.18: a
Noetherian ring is Gorenstein iff its localizations have finite self-injective dimension, and a
commutative quasi-Frobenius (= zero-dimensional self-injective) ring is Artinian Gorenstein. The
formalization above does not depend on that attribution — it is a direct unfolding of PR #31884's
definition. -/
@[dart_ring_theorem]
theorem T_306 : P_18 R ∧ P_1 R → P_121 R := by
  dsimp only [P_18, P_19, P_1, P_121, P_64, P_80, RingProperty.left, SymmetricRingProperty.coe_apply,
    SymmetricRingProperty.ofCommRingProperty]
  rintro ⟨⟨⟨hnoeth, hinj⟩, -⟩, hcomm⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hn : IsNoetherianRing R := hnoeth
  exact ⟨hcomm, hn, T_306.isGorensteinRing_of_injectiveDimension_ne_top R
    (T_306.injectiveDimension_ne_top_of_injective R hinj)⟩

end DartLean
