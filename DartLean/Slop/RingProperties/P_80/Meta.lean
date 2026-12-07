module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Products.PiInjective
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_80` (self-injective)

DART records `MP_1` (Morita invariance), `MP_2` (matrix rings), `MP_5` (finite products, via the
generic `MP_5_of_MP_6` bridge), `MP_6` (**arbitrary** products, proved directly,
`DartLean/Slop/Products/PiInjective.lean`), and `MP_8` (full-idempotent corner).  All five are now proved;
`MP_2` and `MP_8` both come from `DartLean/Slop/Matrix/CornerMorita.lean`, and `MP_1` is then the generic
`MP_1_of_MP_2_and_MP_8` bridge.

* `MP_6_P_80` is `DartLean.injective_pi`: unlike Noetherian/Artinian-ness, self-injectivity of a
  product does *not* need finiteness of the index — the coordinatewise Baer's-criterion extension
  in `PiInjective.lean` works for an arbitrary index type. `MP_5_P_80` then comes for free via the
  generic `MP_5_of_MP_6` bridge.
* `MP_8_P_80` is now proved, via `DartLean/Slop/Matrix/CornerMorita.lean`: for a **full** idempotent `e`
  the functor `M ↦ e • M` really is an equivalence `ModuleCat R ≌ ModuleCat eRe`
  (`Corner.equivalence`), so it preserves injective objects
  (`Functor.preservesInjectiveObjects_of_isEquivalence`); `R ∙ e` is a summand of the injective
  module `_R R`, and `Corner.spanIdealEquiv` identifies `e • (R ∙ e)` with `_eRe eRe`.
-/

/-- **Matrix rings.**  `Corner.injective_matrix` (`DartLean/Slop/Matrix/CornerMorita.lean`): `E₀₀` is a
full idempotent of `Mₙ(R)` whose corner is `R`, so the corner equivalence run backwards makes the
column module `Mₙ(R)·E₀₀` injective, and `Mₙ(R) ≅ (Mₙ(R)·E₀₀)ⁿ`. -/
@[dart_metaproperty]
theorem MP_2_P_80 : MP_2 P_80 := by
  dsimp [MP_2, P_80, RingProperty.left]
  intro R _ n hn hR
  exact Corner.injective_matrix_of_index ⟨0, hn⟩ hR

/-- **Arbitrary products.** `injective_pi`, `DartLean/Slop/Products/PiInjective.lean` — self-injectivity of
a product does not need finiteness of the index. -/
@[dart_metaproperty]
theorem MP_6_P_80 : MP_6 P_80 := by
  dsimp [MP_6, P_80, RingProperty.left]
  intro ι _ R _ hR
  exact injective_pi R hR

/-- **Finite products.** A free specialization of `MP_6_P_80` via the generic `MP_5_of_MP_6`
bridge. -/
@[dart_metaproperty]
theorem MP_5_P_80 : MP_5 P_80 := MP_5_of_MP_6 MP_6_P_80

/-- **The full-idempotent corner.**  `Corner.injective_corner`
(`DartLean/Slop/Matrix/CornerMorita.lean`): for a full idempotent `e` the functor `M ↦ e • M` is an
equivalence `ModuleCat R ≌ ModuleCat eRe` (`Corner.equivalence`), equivalences preserve injective
objects, and `Corner.spanIdealEquiv` identifies `e • (R ∙ e)` with the regular `eRe`-module.  Lam,
*Lectures on Modules and Rings*, GTM 189, (18.24)/(18.33). -/
@[dart_metaproperty]
theorem MP_8_P_80 : MP_8 P_80 := by
  dsimp [MP_8, P_80, RingProperty.left]
  intro R _ e idem hfull hR
  exact Corner.injective_corner idem hfull hR

/-- **Morita invariance.**  Now a formal consequence of `MP_2_P_80` and `MP_8_P_80` via the
generic bridge `MP_1_of_MP_2_and_MP_8` (`DartLean/Slop/Matrix/Morita.lean`), whose input — every ring
Morita equivalent to `R` is a full idempotent corner of some `Mₙ(R)` — is
`Morita.exists_fullIdempotent_corner_equiv`. -/
@[dart_metaproperty]
theorem MP_1_P_80 : MP_1 P_80 := MP_1_of_MP_2_and_MP_8 MP_2_P_80 MP_8_P_80

end DartLean
