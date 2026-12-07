module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Products.PiContinuous
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

open CategoryTheory

/-! # Metaproperties of `P_92` (left continuous: C1 + C2)

DART records four metaproperties for `PROP_000092`, all *false*: `MP_1` (Morita) and `MP_2`
(matrix rings), both witnessed by `RING_000054`, and `MP_3`/`MP_4` (subrings, quotients).
`MP_8` — the **full-idempotent corner** — is unrecorded there, and is **true**; it is proved
below.

This is not in tension with `MP_1`/`MP_2` being false.  The repo's bridges say
`MP_1 ↔ MP_2 ∧ MP_8` (`MP_8_of_MP_1` in `DartLean/Slop/Matrix/CornerMorita.lean`,
`MP_1_of_MP_2_and_MP_8` in `DartLean/Slop/Matrix/Morita.lean`), so with `MP_2` false the Morita failure
is fully accounted for by the matrix leg; the corner leg is free to hold, and it does.  The
same pattern already occurred for `P_7` (Baer), with the sides reversed.

Mathematically the statement is Mohamed–Müller, *Continuous and Discrete Modules*, LMS Lecture
Notes 147, **Proposition 2.7** ("a direct summand of a continuous module is continuous"),
transported along the correspondence of `DartLean/Slop/Matrix/CornerMorita.lean` between `Ideal (eRe)`
and the interval `[⊥, Re]` of `Ideal R`.

The C1 (CS) half is `MP_8_P_110`/`Corner.isCSRing`.  For the C2 half the only genuinely
categorical step is transporting the isomorphism: `I ≃ₗ[eRe] D` has to become
`R·I ≃ₗ[R] R·D`, which is where `Corner.equivalence` (rather than the mere lattice
correspondence) is used — `Corner.spanIdealEquiv` identifies `e • (R·K)` with `K`, and a fully
faithful functor reflects isomorphisms (`Functor.preimageIso`).  After that, `R`'s own C2 makes
`R·I` a summand of `R`, and since `R·I ≤ Re` the modular law makes it a summand of `Re`, i.e.
`I` a summand of `eRe`. -/

/-- **`MP_8` for `P_92` (continuous)**: a full-idempotent corner `eRe` of a left continuous ring
is left continuous. -/
@[dart_metaproperty]
theorem MP_8_P_92 : MP_8 P_92 := by
  dsimp [MP_8, P_92]
  intro R _ e he hfull hR
  refine ⟨Corner.isCSRing he hfull hR.1, ?_⟩
  rintro I D ⟨D', hD⟩ ⟨φ⟩
  have hequiv := Corner.functor_isEquivalence he hfull
  -- `e • (R·I) ≅ I ≅ D ≅ e • (R·D)`, and `M ↦ e • M` is fully faithful, so `R·I ≅ R·D`.
  have hiso : Nonempty (↥(Corner.spanIdeal he I) ≃ₗ[R] ↥(Corner.spanIdeal he D)) := by
    have e1 : (Corner.functor he).obj (ModuleCat.of R ↥(Corner.spanIdeal he I)) ≅
        (Corner.functor he).obj (ModuleCat.of R ↥(Corner.spanIdeal he D)) :=
      (Corner.spanIdealEquiv he I).toModuleIso ≪≫ φ.toModuleIso ≪≫
        (Corner.spanIdealEquiv he D).toModuleIso.symm
    exact ⟨((Corner.functor he).preimageIso e1).toLinearEquiv⟩
  -- `R·D` is a direct summand of `R`, so C2 for `R` makes `R·I` one too.
  obtain ⟨X, hX⟩ := hR.2 (Corner.spanIdeal he I) (Corner.spanIdeal he D)
    ⟨_, Corner.isCompl_spanIdeal he hfull hD⟩ hiso
  -- and `R·I ≤ Re`, so it is a direct summand of `Re`, i.e. `I` is one of `eRe`.
  have hcompl := Corner.isCompl_cornerIdeal_of_isCompl he hfull
    (Corner.spanIdeal_le_span_self he I) hX
  rw [Corner.cornerIdeal_spanIdeal] at hcompl
  exact ⟨_, hcompl⟩

/-! ## Products (`MP_5` / `MP_6`): TRUE, even for arbitrary products

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000092`).

`P_92` is a **positive outlier**: it is stable under *arbitrary* products, so `MP_5`
comes for free from `MP_6` via the generic bridge.  This is worth contrasting with `P_87`
(coherence), which resisted the `MP_7`/`MP_11` columns for exactly the reasons one might expect
here — being CS is famously *not* inherited by direct summands or by subrings.  Products,
however, are the one construction that continuity handles cleanly, because everything `P_92`
quantifies over decomposes coordinatewise with no finiteness (all details in
`DartLean/Slop/Products/PiContinuous.lean`):

* **C1 (CS).**  Take the coordinate closures `proj N i ≤ₑ Dᵢ` supplied by each factor.  Then
  `∏ᵢ Dᵢ` is a direct summand (`PiCont.isCompl_pi`, whose codisjointness half splits each
  coordinate of `x` on its own, never summing `Pi.single i (x i)` over `ι`), and `N` is essential
  in it (`PiCont.isEssentialIn_pi`: a nonzero ideal below `∏ᵢ Dᵢ` has a nonzero coordinate `xⱼ`,
  and `Pi.single j rⱼ · x` lands in `N` for a suitable `rⱼ`).
* **C2.**  A direct summand of a ring is `A d` for an idempotent `d`
  (`PiCont.exists_idempotent_of_isCompl`), and an ideal isomorphic to it is `A u` with the *same*
  left annihilator.  Both are **principal**, so `PiIdeal.span_singleton_eq_pi` decomposes them
  coordinatewise for any index type, and `l.ann` is coordinatewise because `Pi.single i` isolates
  a coordinate (`PiCont.coord_ann_eq`).  Applying C2 in each factor to
  `Rᵢuᵢ ≅ Rᵢdᵢ` and reassembling with `PiCont.isCompl_pi` finishes.

Note where the usual obstruction is dodged: at no point is a *general* ideal of `∏ᵢ Rᵢ` claimed to
be a product of its coordinate ideals (which is false for infinite `ι`); only principal ideals and
direct summands are decomposed, and those do decompose. -/

/-- **`MP_6` is TRUE for `P_92`**: an arbitrary product of left continuous rings is left
continuous. -/
@[dart_metaproperty]
theorem MP_6_P_92 : MP_6.{u} P_92 := by
  classical
  dsimp [MP_6, P_92, RingProperty.left]
  intro ι _ R _ hR
  refine ⟨?_, ?_⟩
  · -- C1: the CS condition
    intro N
    choose D hD using fun i => (hR i).1 (PiIdeal.proj N i)
    choose D' hD' using fun i => (hD i).1
    exact ⟨Ideal.pi D, ⟨Ideal.pi D', PiCont.isCompl_pi hD'⟩,
      PiCont.isEssentialIn_pi fun i => (hD i).2⟩
  · -- C2: an ideal isomorphic to a direct summand is a direct summand
    rintro I D ⟨D', hD'⟩ ⟨f⟩
    obtain ⟨d, hdidem, hDeq, -⟩ := PiCont.exists_idempotent_of_isCompl hD'
    have hdmem : d ∈ D := hDeq ▸ Ideal.mem_span_singleton_self d
    set u : ∀ i, R i := ((f.symm ⟨d, hdmem⟩ : ↥I) : ∀ i, R i) with hu
    have hann : ∀ a : ∀ i, R i, a * u = 0 ↔ a * d = 0 := by
      intro a
      constructor
      · intro ha
        have h1 : a • (f.symm ⟨d, hdmem⟩) = 0 := Subtype.ext (by simpa [hu] using ha)
        have h2 : a • (⟨d, hdmem⟩ : ↥D) = 0 := by
          have hc := congrArg f h1
          rwa [map_smul, LinearEquiv.apply_symm_apply, map_zero] at hc
        simpa using congrArg Subtype.val h2
      · intro ha
        have h2 : a • (⟨d, hdmem⟩ : ↥D) = 0 := Subtype.ext (by simpa using ha)
        have h1 : a • (f.symm ⟨d, hdmem⟩) = 0 := by
          have hc := congrArg f.symm h2
          rwa [map_smul, map_zero] at hc
        simpa [hu] using congrArg Subtype.val h1
    have hIeq : I = Ideal.span ({u} : Set (∀ i, R i)) := by
      refine le_antisymm (fun z hz => ?_) ?_
      · have hmemD : ((f ⟨z, hz⟩ : ↥D) : ∀ i, R i) ∈ Ideal.span ({d} : Set (∀ i, R i)) := by
          rw [← hDeq]; exact (f ⟨z, hz⟩).property
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmemD
        have h2 : f ⟨z, hz⟩ = a • (⟨d, hdmem⟩ : ↥D) := Subtype.ext (by simpa using ha.symm)
        have h3 : (⟨z, hz⟩ : ↥I) = a • f.symm ⟨d, hdmem⟩ := by
          have hc := congrArg f.symm h2
          rwa [LinearEquiv.symm_apply_apply, map_smul] at hc
        exact Ideal.mem_span_singleton'.mpr
          ⟨a, by simpa [hu] using (congrArg Subtype.val h3).symm⟩
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact (f.symm ⟨d, hdmem⟩).property
    have hcoord : ∀ i, ∀ c : R i, c * u i = 0 ↔ c * d i = 0 := PiCont.coord_ann_eq hann
    have hidem : ∀ i, IsIdempotentElem (d i) := fun i => congrFun hdidem i
    have hex : ∀ i, ∃ C : Ideal (R i), IsCompl (Ideal.span ({u i} : Set (R i))) C := fun i =>
      (hR i).2 (Ideal.span {u i}) (Ideal.span {d i})
        ⟨Ideal.span {1 - d i}, IsIdempotentElem.isCompl_span_singleton_one_sub (hidem i)⟩
        (PiCont.spanEquiv_of_ann_eq (hcoord i))
    choose C hC using hex
    refine ⟨Ideal.pi C, ?_⟩
    rw [hIeq, PiIdeal.span_singleton_eq_pi]
    exact PiCont.isCompl_pi hC

/-- **`MP_5` is TRUE for `P_92`**, a free specialization of `MP_6_P_92`. -/
@[dart_metaproperty]
theorem MP_5_P_92 : MP_5.{u} P_92 := MP_5_of_MP_6 MP_6_P_92

end DartLean
