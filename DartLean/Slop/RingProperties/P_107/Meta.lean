module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_95.Meta
public import DartLean.Slop.Products.PiIdealExtension
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesSocle

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_107` (simple-injective)

DART's `PROP_000107/metaproperties.yaml` records only `METAPROP_000003` (subrings) and
`METAPROP_000004` (quotients), both *false*.  `MP_8` (the full-idempotent corner) is
**unrecorded there and true**, and is proved here.

Classical background: simple-injective rings are Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP
Tracts **158**, §5 (and Nicholson–Yousif, *Mininjective rings*, J. Algebra **187** (1997)
548–578).  The `MP_8` argument here is the same three-step engine that gives `MP_8_P_95`
(principally injective) and `MP_8_P_108` (FI-injective):

1. `Corner.exists_spanIdealLift` lifts `φ : K →ₗ[eRe] eRe` to `ψ : R·K →ₗ[R] R` with
   `range ψ = R·(range φ)` — this is fullness of the Morita functor `M ↦ e • M`.
2. The class condition is checked on the `R` side.  Here that is
   `Corner.isAtom_spanIdeal`: `K ↦ R·K` is (half of) a lattice isomorphism between `Ideal (eRe)`
   and the interval `[⊥, Re] ⊆ Ideal R`, so it carries atoms to atoms, i.e. a *simple* left ideal
   of `eRe` spans a *simple* left ideal of `R` (`isSimpleModule_iff_isAtom`).
3. `IdealHomExtension.extends_corner_of_mul` truncates the resulting extension `x ↦ x * c` of `ψ`
   back to `eRe` as `x ↦ x * (e * c * e)`.

Note this is genuinely the *corner* half only; nothing is claimed here about `MP_2`
(matrix rings) for simple-injectivity. -/

/-- **`MP_8` for `P_107` (simple-injective)**: a full-idempotent corner `eRe` of a left
simple-injective ring `R` is left simple-injective. -/
@[dart_metaproperty]
theorem MP_8_P_107 : MP_8 P_107 := by
  dsimp [MP_8, P_107, RingProperty.left]
  intro R _ e he hfull hR K φ hsimple
  obtain ⟨ψ, hψ, hrange⟩ := Corner.exists_spanIdealLift he hfull K φ
  have hsimple' : IsSimpleModule R ↥(LinearMap.range ψ) := by
    rw [isSimpleModule_iff_isAtom] at hsimple ⊢
    rw [hrange]
    exact Corner.isAtom_spanIdeal he hfull hsimple
  obtain ⟨g, hg⟩ := hR _ ψ hsimple'
  refine IdealHomExtension.extends_corner_of_mul he (g 1) fun p hp => ?_
  rw [← hψ p hp, ← hg p.val (Corner.val_mem_spanIdeal he K hp),
    IdealHomExtension.apply_eq_mul g p.val]

/-! ## Products (`MP_5` / `MP_6`)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000107`).  **True for arbitrary products.**

Two facts combine, neither needing `Finite ι`:

* `PiExt.descend`/`PiExt.extends_of_descend` (`DartLean/Slop/Products/PiIdealExtension.lean`) — the
  relative form of the `P_80` argument: `(f x) i` depends only on `x i`, so `f` descends to a map
  `descend f i` on the coordinate ideal `proj T i`, and if every descended map extends then so
  does `f`.  This is Baer's criterion done one coordinate at a time.
* `PiSocle.exists_eq_singleI_of_isAtom` — a **simple** submodule of `∏ⱼRⱼ` is concentrated at a
  single coordinate `i₀`.  Since `range (descend f i) = proj (range f) i`
  (`PiExt.range_descend`), every coordinate `i ≠ i₀` has `range (descend f i) = ⊥`, so
  `descend f i = 0` and extends by the zero map; at `i₀` the range is the atom `a`, i.e. a simple
  `R i₀`-module, and the factor's own simple-injectivity applies.

So the smallness hypothesis on the range is what makes the infinite case work: it forces the
range to live in one coordinate, and a *general* ideal never has to decompose. -/

/-- **`MP_6` is TRUE for `P_107`**: an arbitrary product of left simple-injective rings is left
simple-injective. -/
@[dart_metaproperty]
theorem MP_6_P_107 : MP_6.{u} P_107 := by
  dsimp [MP_6, P_107, RingProperty.left]
  intro ι _ R _ hR T f hsimple
  refine PiExt.extends_of_descend R f fun i => ?_
  rcases eq_or_ne (PiIdeal.proj (LinearMap.range f) i) ⊥ with hb | hb
  · -- Away from the range's coordinate the descended map is zero, and `0` extends `0`.
    refine ⟨0, fun x hx => ?_⟩
    have hmem : PiExt.descend R f i ⟨x, hx⟩ ∈ LinearMap.range (PiExt.descend R f i) :=
      ⟨⟨x, hx⟩, rfl⟩
    rw [PiExt.range_descend, hb, Ideal.mem_bot] at hmem
    simp [hmem]
  · -- At the range's own coordinate the descended range is the atom `a`.
    have hatom : IsAtom (LinearMap.range f) := isSimpleModule_iff_isAtom.mp hsimple
    obtain ⟨i₀, a, ha, heq⟩ := PiSocle.exists_eq_singleI_of_isAtom hatom
    have hi : i = i₀ := by
      by_contra hne
      exact hb (by rw [heq]; exact PiExt.proj_singleI_of_ne R hne a)
    subst hi
    refine hR i _ _ (isSimpleModule_iff_isAtom.mpr ?_)
    rw [PiExt.range_descend, heq, PiSocle.proj_singleI]
    exact ha

/-- **`MP_5` is TRUE for `P_107`**, a free specialization of `MP_6_P_107`. -/
@[dart_metaproperty]
theorem MP_5_P_107 : MP_5.{u} P_107 := MP_5_of_MP_6 MP_6_P_107

/-! ## Polynomial and power series rings

**DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` has no record for `PROP_000107`).**

Both true, and *vacuously* so — no hypothesis on `R` is used.  `P_107` only constrains those
`f : T →ₗ R` whose **range is simple**, and `R[X]`/`R⟦X⟧` have no simple left ideal whatsoever
(`DartLean/Slop/Polynomial/PolynomialPowerSeriesSocle.lean`: a minimal left ideal `I` with `0 ≠ f ∈ I`
would satisfy `I = R[X](Xf)`, forcing `f = g·X·f` and `ord f ≥ ord f + 1`).  So *every*
polynomial ring and *every* power series ring is left simple-injective, for trivial reasons —
the same degeneracy that makes `MP_12_P_99`/`MP_14_P_99` free. -/

/-- **Polynomial rings.**  DART-unrecorded.  Vacuous: `R[X]` has
no simple left ideal, so the hypothesis `IsSimpleModule R[X] (range f)` is never satisfiable. -/
@[dart_metaproperty]
theorem MP_12_P_107 : MP_12 P_107 := by
  dsimp [MP_12, P_107, RingProperty.left]
  intro R _ _ T f hsimple
  exact absurd hsimple (not_isSimpleModule_ideal_polynomial _)

/-- **Power series rings.**  DART-unrecorded.  Vacuous: `R⟦X⟧` has
no simple left ideal. -/
@[dart_metaproperty]
theorem MP_14_P_107 : MP_14 P_107 := by
  dsimp [MP_14, P_107, RingProperty.left]
  intro R _ _ T f hsimple
  exact absurd hsimple (not_isSimpleModule_ideal_powerSeries _)

end DartLean
