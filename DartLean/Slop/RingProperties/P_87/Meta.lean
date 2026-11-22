module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Matrix.MatrixCoherent
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Products.PiModuleProjective

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_87` (coherent: every finitely generated left ideal is finitely
presented)

DART records `PROP_000087` as having `MP_1` (Morita), `MP_2` (matrix rings), `MP_5` (finite
products), `MP_8` (full-idempotent corner), and `MP_9` (localization, commutative rings only).
Same overall shape as `P_70`/`P_71` (hereditary / semihereditary), one step further down the same
implication chain (hereditary ⟹ semihereditary ⟹ coherent), and **all five are proved here**, by the same route: `MP_8` and `MP_2` from the corner equivalence of
`DartLean/Slop/Matrix/CornerMorita.lean` run forwards resp. backwards, `MP_1` from those two through
`MP_1_of_MP_2_and_MP_8`, `MP_5` from `finitePresentation_pi_finite`
(`DartLean/Slop/Products/PiModuleProjective.lean`), and `MP_9` from TauCeti's `IsCoherentRing.localization`. -/

/-- **Matrix rings.**  `Mₙ(R)` is left coherent whenever `R` is.  Same shape as `P_70`/`P_71`'s
`MP_2`: run the corner equivalence of `DartLean/Slop/Matrix/CornerMorita.lean` backwards at the full
idempotent `E_{i₀i₀}` of `Mₙ(R)`, whose corner is `R`.  See
`Corner.finitePresentation_matrix_ideal` (`DartLean/Slop/Matrix/MatrixCoherent.lean`). -/
@[dart_metaproperty]
theorem MP_2_P_87 : MP_2 P_87 := by
  dsimp [MP_2, P_87, RingProperty.left]
  intro R _ n hn h I hI
  exact Corner.finitePresentation_matrix_ideal ⟨0, hn⟩ h I hI

/-- **Finite products.** Exactly the `P_70`/`P_71` pattern: an ideal `I` of `∀ i, R i`
(`Finite ι`) is `Ideal.pi J` for `J i := I.map (Pi.evalRingHom R i)` its `i`-th projection
(`Ideal.piOrderIso`), `I.FG` gives `(J i).FG` (`Ideal.FG.map`), and `Ideal.pi J` is
`(∀ i, R i)`-linearly equivalent to `∀ i, ↥(J i)`.

The finite-presentation analogue of `projective_pi_finite` is `finitePresentation_pi_finite`
(`DartLean/Slop/Products/PiModuleProjective.lean`), new here: each `↥(J i)` is pulled back along the
*surjective* evaluation ring hom by `Module.FinitePresentation.of_pullback`, and
`Module.FinitePresentation.pi` assembles the finite family.  Rebuilding the quotient `(Fin n → R i) ⧸ K` over
the product ring is unnecessary: the pullback only needs a *surjection* `(R i)ⁿ ↠ ↥(J i)`
with finitely generated kernel, and `mem_span_pullback_iff` shows a generating set of the kernel
over `R i` is one over `∀ j, R j` as well, because evaluation is surjective. -/
@[dart_metaproperty]
theorem MP_5_P_87 : MP_5 P_87 := by
  dsimp [MP_5, P_87]
  intro ι _ _ R _ hR I hIFG
  set J : ∀ i, Ideal (R i) := Ideal.piOrderIso I with hJdef
  have hI : I = Ideal.pi J := (Ideal.piOrderIso.symm_apply_apply I).symm
  have hJFG : ∀ i, (J i : Ideal (R i)).FG := fun i =>
    have hJi : J i = I.map (Pi.evalRingHom R i) := rfl
    hJi ▸ Ideal.FG.map hIFG (Pi.evalRingHom R i)
  have hfp : Module.FinitePresentation (∀ i, R i) (∀ i, (J i : Ideal (R i))) :=
    finitePresentation_pi_finite R (fun i => (J i : Ideal (R i))) (fun i => hR i (J i) (hJFG i))
  rw [hI]
  refine Module.FinitePresentation.of_equiv
    ({ toFun := fun x => ⟨fun i => (x i : R i), (Ideal.mem_pi J _).mpr (fun i => (x i).property)⟩
       invFun := fun y i => ⟨(y : ∀ i, R i) i, (Ideal.mem_pi J _).mp y.property i⟩
       left_inv := fun x => by funext i; rfl
       right_inv := fun y => by ext i; rfl
       map_add' := fun x y => by ext i; rfl
       map_smul' := fun c x => by ext i; rfl } :
      (∀ i, (J i : Ideal (R i))) ≃ₗ[∀ i, R i] (Ideal.pi J : Ideal (∀ i, R i)))

/-- **The full-idempotent corner.**  A finitely generated left ideal `K` of `eRe` is finitely
presented: `R·K` (`Corner.spanIdeal`) is a finitely generated (`Corner.spanIdeal_fg`) left ideal of
`R`, hence finitely presented by hypothesis; `Corner.sub_finitePresentation_of_finitePresentation`
(`DartLean/Slop/Matrix/CornerMorita.lean`) transfers finite presentation along `M ↦ eM` for a full
idempotent, and `Corner.spanIdealEquiv` identifies `e • (R·K)` with `K`. -/
@[dart_metaproperty]
theorem MP_8_P_87 : MP_8 P_87 := by
  dsimp [MP_8, P_87]
  intro R _ e idem hfull h K hKFG
  have h1 : Module.FinitePresentation R ↥(Corner.spanIdeal idem K) :=
    h _ (Corner.spanIdeal_fg idem K hKFG)
  have h2 : Module.FinitePresentation idem.Corner ↥(Corner.sub idem ↥(Corner.spanIdeal idem K)) :=
    Corner.sub_finitePresentation_of_finitePresentation idem hfull
  exact Module.FinitePresentation.of_equiv (Corner.spanIdealEquiv idem K)

/-- **Localization.** A localization of a commutative coherent ring is coherent, by TauCeti's
`TauCeti.IsCoherentRing.localization` (the bridge `P_87_iff` converts between the two
formulations). -/
@[dart_metaproperty]
theorem MP_9_P_87 : MP_9 P_87 := by
  dsimp [MP_9, P_87]
  intro R _ S _ h
  have : TauCeti.IsCoherentRing R := (P_87_iff R).mpr h
  exact (P_87_iff _).mp (TauCeti.IsCoherentRing.localization S)

/-- **Morita invariance.**  `MP_1_of_MP_2_and_MP_8` (`DartLean/Slop/Matrix/Morita.lean`) reduces this to
`MP_2_P_87` (matrix rings) plus `MP_8_P_87` (full-idempotent corners) — Lam's Corollary (18.35)
route, the same one used for `P_70`/`P_71`/`P_80`. -/
@[dart_metaproperty]
theorem MP_1_P_87 : MP_1 P_87 := MP_1_of_MP_2_and_MP_8 MP_2_P_87 MP_8_P_87

end DartLean
