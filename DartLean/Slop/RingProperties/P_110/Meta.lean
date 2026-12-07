module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Products.PiContinuous
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_110` (left CS: every left ideal is essential in a direct summand)

DART's `metaproperties.yaml` for `PROP_000110` records only `METAPROP_000003` (subrings) and
`METAPROP_000004` (quotients), both *false*.  `MP_8` (the full-idempotent corner) is **unrecorded
there and true**, and is proved here.

The mathematical content is the classical *"a direct summand of an extending (CS) module is
extending"* — Dung–Huynh–Smith–Wisbauer, *Extending Modules*, Pitman RN Math. 313, **Proposition
7.5**; Mohamed–Müller, *Continuous and Discrete Modules*, LMS Lecture Notes 147, **Proposition
2.7**.  Its two inputs are supplied in `DartLean/Slop/Matrix/CornerMorita.lean`:

* `exists_isEssentialIn_inf_sup_of_isCS` — the module-theoretic descent itself, run through
  *closed* submodules: the essential closure of `N` inside the summand `K` is closed in the whole
  module (`eq_of_isEssentialIn_of_closed`), hence *equals* the summand in which the CS condition
  places it, and a summand of `M` inside `K` is a summand of `K` (modular law).
* `Corner.cornerIdeal` and the lattice correspondence around it — for a **full** idempotent `e`,
  `K ↦ R·K` and `N ↦ N ∩ eRe` are mutually inverse monotone maps between `Ideal (eRe)` and the
  interval `[⊥, Re]` of `Ideal R`, and `Re` is a direct summand of `R`
  (`IsIdempotentElem.isCompl_span_singleton_one_sub`).

Note that this is a genuinely *corner*-only statement: DART itself records `MP_1` (Morita) and
`MP_2` (matrix rings) as **false** for the closely related `PROP_000092` (continuous), witnessed
by `RING_000054`.  Since `MP_1 ↔ MP_2 ∧ MP_8` (`MP_8_of_MP_1` / `MP_1_of_MP_2_and_MP_8`), the
failure there is entirely on the `MP_2` side — exactly as it must be for `MP_8` to hold. -/

/-- **`MP_8` for `P_110` (CS)**: a full-idempotent corner `eRe` of a left CS ring `R` is left CS.

`Corner.isCSRing` does the work; the only extra step is that `P_110` is stated for *nonzero*
left ideals while `IsCSRing` is unrestricted — the two agree, since `⊥` is essential in the
summand `⊥`. -/
@[dart_metaproperty]
theorem MP_8_P_110 : MP_8 P_110 := by
  dsimp [MP_8, P_110]
  intro R _ e he hfull hR
  have hcs : IsCSRing R := by
    intro N
    rcases eq_or_ne N ⊥ with rfl | hN
    · exact ⟨⊥, ⟨⊤, isCompl_bot_top⟩, le_rfl, fun K hK hK0 _ => hK0 (le_bot_iff.mp hK)⟩
    · exact hR N hN
  exact fun I _ => Corner.isCSRing he hfull hcs I

/-! ## Products (`MP_5` / `MP_6`)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000110`).  **True for arbitrary products**, immediate from
`DartLean/Slop/Products/PiContinuous.lean`.

The CS condition is the one place in this whole injective/socle family where nothing has to
decompose: a summand for `N ≤ ∏ᵢRᵢ` is assembled from summands for the *projections*
`proj N i`, and `PiCont.isCompl_pi`/`PiCont.isEssentialIn_pi` reassemble them with **no**
finiteness on `ι` (a general ideal of an infinite product does *not* decompose, and this argument
never asks it to).  This is exactly the C1 half of `MP_6_P_92`, now factored out as
`PiCont.isCSRing_pi`. -/

/-- `P_110`'s predicate — stated for *nonzero* left ideals — is the unrestricted `IsCSRing`:
`⊥` is essential in the summand `⊥`.  (The other direction is `isCSRing_of_P_110`.) -/
theorem P_110_of_isCSRing {R : Type u} [Ring R] (h : IsCSRing R) : P_110.left R :=
  fun I _ => h I

/-- **`MP_6` is TRUE for `P_110`**: an arbitrary product of left CS rings is left CS. -/
@[dart_metaproperty]
theorem MP_6_P_110 : MP_6.{u} P_110 := by
  dsimp [MP_6, P_110, RingProperty.left]
  intro ι _ R _ hR
  exact fun I _ => PiCont.isCSRing_pi (fun i => isCSRing_of_P_110 (hR i)) I

/-- **`MP_5` is TRUE for `P_110`**, a free specialization of `MP_6_P_110`. -/
@[dart_metaproperty]
theorem MP_5_P_110 : MP_5.{u} P_110 := MP_5_of_MP_6 MP_6_P_110

end DartLean
