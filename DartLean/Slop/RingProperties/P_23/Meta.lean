module

public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.Corner
public import DartLean.Slop.PowerSeries.PowerSeriesRegular
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_23` (local rings)

DART records `MP_4` (quotient rings) and `MP_8` (full-idempotent corners), `P_23 ==> P_47` (local
rings are clean, hence exchange, DART logic). Neither fact is proved by factoring through `P_47`'s
matching metaproperty:

* `MP_4_P_23` is a direct one-liner from the unit-sum characterization of local rings — no fullness
  or even properness of the ideal is used, so `P_47`'s `MP_4` (quotients of exchange rings are
  exchange) offers nothing a direct argument doesn't already give for free.
* `MP_8_P_23` uses a fact special to local rings that has no analogue for exchange rings at all: a
  local ring has *only the trivial idempotents* `0`/`1` (an idempotent unit is `1`; one of `e`,
  `1 - e` must be a unit by locality, so a nonzero idempotent is `1`). Fullness of `e` then rules
  out `e = 0`, forcing `e = 1`, so the corner `eRe` is literally `R` again via `Corner.oneEquiv`.
  This is much more specific, and much shorter, than anything `P_47`'s `MP_8` (unconditionally
  `MP_7`, corners of exchange rings) could have supplied. -/

/-- **Quotients of local rings are local.** Given `ā + b̄ = 1` in the quotient, lift `ā` to `a` and
take the *exact* preimage `b := 1 - a` of `b̄` (rather than an arbitrary preimage), so `a + b = 1`
holds on the nose in `R`; apply locality there and push the resulting unit forward. `MP_4`'s
hypothesis `I ≠ ⊤` is never used. -/
@[dart_metaproperty]
theorem MP_4_P_23 : MP_4 P_23 := by
  dsimp [MP_4, P_23, RingProperty.left]
  intro R _ I hI hR
  have hlocal : IsLocalRing R := hR
  have hnt : Nontrivial I.ringCon.Quotient := by
    refine ⟨I.ringCon.mk' 1, I.ringCon.mk' 0, fun h => hI ?_⟩
    have hrel : I.ringCon 1 0 := (RingCon.eq I.ringCon).mp h
    rw [TwoSidedIdeal.rel_iff, sub_zero] at hrel
    exact (TwoSidedIdeal.one_mem_iff I).mp hrel
  refine { __ := hnt, isUnit_or_isUnit_of_add_one := fun {x y} hxy => ?_ }
  obtain ⟨a, rfl⟩ := I.ringCon.mk'_surjective x
  set b := (1 : R) - a with hbdef
  have hab' : a + b = 1 := by rw [hbdef]; abel
  have hbb : I.ringCon.mk' b = y := by
    rw [hbdef, map_sub, map_one]
    exact (eq_sub_of_add_eq' hxy).symm
  rw [← hbb]
  rcases hlocal.isUnit_or_isUnit_of_add_one hab' with hu | hu
  · exact Or.inl (hu.map I.ringCon.mk')
  · exact Or.inr (hu.map I.ringCon.mk')

/-- **The full-idempotent corner of a local ring is local.** A nonzero idempotent of a local ring
is `1` (`IsIdempotentElem.iff_eq_one_of_isUnit`, applied to whichever of `e`/`1-e` locality makes a
unit), and fullness of `e` (via `TwoSidedIdeal.span_le`/`TwoSidedIdeal.one_mem_iff`) rules out
`e = 0`. So `e = 1`, and `eRe ≅ R` via `Corner.oneEquiv`. -/
@[dart_metaproperty]
theorem MP_8_P_23 : MP_8 P_23 := by
  dsimp [MP_8, P_23, RingProperty.left]
  intro R _ e idem hfull hR
  have hlocal : IsLocalRing R := hR
  have he1 : e = 1 := by
    rcases hlocal.isUnit_or_isUnit_of_add_one (a := e) (b := 1 - e) (by abel) with hu | hu
    · exact (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp idem
    · exfalso
      have h1e : (1 : R) - e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp idem.one_sub
      have he0 : e = 0 := by
        have h4 : (1 : R) - e - 1 = 1 - 1 := by rw [h1e]
        simpa using h4
      rw [he0] at hfull
      have hle : TwoSidedIdeal.span ({0} : Set R) ≤ ⊥ :=
        TwoSidedIdeal.span_le.mpr (by simp [TwoSidedIdeal.coe_bot])
      rw [hfull] at hle
      have h1mem : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := hle (TwoSidedIdeal.one_mem _ rfl)
      rw [TwoSidedIdeal.mem_bot] at h1mem
      exact one_ne_zero h1mem
  subst he1
  exact P_23.well_defined Corner.oneEquiv.symm hR

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000023`).

**The center of a local ring is local.**  The key point is that a *central* unit of `R` is already
a unit of `Z(R)`: if `u` is a unit of `R` whose value is central, then `u⁻¹` is central too
(conjugate the relation `u * g = g * u` by `u⁻¹` on both sides).  Given `a + b = 1` in `Z(R)`, the
same equation holds in `R`, so one of `a`, `b` is a unit of `R` by locality of `R`, and it is
central, hence a unit of `Z(R)`.  (This is the local-ring analogue of the division-ring statement
"the center of a division ring is a field", `MP_10_P_2`.) -/
@[dart_metaproperty]
theorem MP_10_P_23 : MP_10 P_23 := by
  dsimp [MP_10, P_23, RingProperty.left]
  intro R _ h
  exact isLocalRing_center

/-! ### Power series rings (`MP_14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000023`).

**`R⟦X⟧` is local whenever `R` is** — the sharpest contrast in this whole column with the
polynomial case, where `R[X]` is *never* local for a nontrivial `R` (`MP_12 P_23` is DART-recorded
false).  The reason is Mathlib's `PowerSeries.isUnit_iff_constantCoeff` (stated at `[Ring R]`, so
valid noncommutatively): a power series is a unit **iff** its constant coefficient is.  Hence from
`f + g = 1` in `R⟦X⟧` one gets `constantCoeff f + constantCoeff g = 1` in `R`, locality of `R`
makes one of the two constant coefficients a unit, and that lifts straight back to a unit of
`R⟦X⟧`.

Classically: `R` local with maximal ideal `𝔪` gives `R⟦X⟧` local with maximal ideal `(𝔪, X)`
(Bourbaki, *Commutative Algebra* III §2 no. 13; Matsumura, *Commutative Ring Theory* Thm 8.1 for
the commutative complete-local statement).  Equivalently it is the `P_24`/`P_25` mechanism
specialized: `R⟦X⟧ ⧸ J(R⟦X⟧) ≅ R ⧸ J(R)` is a division ring. -/
open PowerSeries in
@[dart_metaproperty]
theorem MP_14_P_23 : MP_14 P_23 := by
  dsimp [MP_14, P_23, RingProperty.left]
  intro R _ hR
  have hnt : Nontrivial R := hR.toNontrivial
  refine { __ := (inferInstance : Nontrivial R⟦X⟧), isUnit_or_isUnit_of_add_one := ?_ }
  intro f g hfg
  have h : constantCoeff f + constantCoeff g = 1 := by
    have := congrArg (constantCoeff (R := R)) hfg
    simpa using this
  rcases hR.isUnit_or_isUnit_of_add_one h with hu | hu
  · exact Or.inl (isUnit_powerSeries_of_constantCoeff hu)
  · exact Or.inr (isUnit_powerSeries_of_constantCoeff hu)

/-! ### `MP_13` (adic completion) is **TRUE** for `P_23` -/

/-- **`MP_13` is TRUE for `P_23` (local).**  DART-unrecorded.  `R ⧸ I` is local (`MP_4_P_23`),
and `R̂ → R ⧸ I` is surjective with kernel inside `J(R̂)`
(`NCAdicCompletion.ker_evalOneRingHom_le_jacobson`, no finiteness of `I` or commutativity
needed), so `R̂` is local (`NCAdicCompletion.isLocalRing`). -/
@[dart_metaproperty]
theorem MP_13_P_23 : MP_13 P_23 := by
  intro R _ I _ hI hR
  have : IsLocalRing (R ⧸ I) := NCAdicCompletion.left_quotient_of_MP_4 MP_4_P_23 I hI hR
  exact NCAdicCompletion.isLocalRing I

end DartLean
