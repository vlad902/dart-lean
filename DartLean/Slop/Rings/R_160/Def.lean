module

public import DartLean.Slop.Completion.AlgebraicPadicInt
public import DartLean.Slop.Rings.R_69.Def
public import Mathlib.FieldTheory.Separable

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000160`: the Henselization of `ℤ_(2)`

DART's own characterization (its `description` field): "The Henselization of `ℤ_(2)` is isomorphic
to the subring of its completion (the `2`-adic integers `ℤ_2`) whose elements are roots of
separable polynomials with coefficients in `ℤ_(2)`."  That is correct, and it is what this file
formalizes — but **"separable polynomial" here has to be read in its classical sense** (no
repeated roots, i.e. separable over the *fraction field* `ℚ`), *not* as Lean's
`Polynomial.Separable` over the coefficient ring `ℤ_(2)`.

Lean's `Polynomial.Separable f` is `IsCoprime f (derivative f)` **in the coefficient ring**; over
the local ring `ℤ_(2)` that says *unramified*, which is strictly stronger. The set of roots of such
polynomials is not even closed under multiplication: `α`, a Hensel root of `X² + X + 2`, belongs to
it, but `2α` (minimal polynomial `X² + 2X + 8`, discriminant `−28`, not a unit) does not, although
`2α` lies in the Henselization.

## The encoding used here

For a DVR `A` with fraction field `K` and completion `Â`, the Henselization is `A^h = Â ∩ K^sep`
(Nagata, *Local Rings*, Ch. VII §44; Raynaud, *Anneaux Locaux Henséliens*, LNM 169; Stacks project
[tag 04GE](https://stacks.math.columbia.edu/tag/04GE) and the surrounding Henselization section).
For `A = ℤ_(2)`, `K = ℚ` — characteristic `0`, so algebraic = separable — this is

`ℤ_(2)^h = ℤ₂ ∩ ℚ̄`, the ring of **algebraic `2`-adic integers**,

which is visibly closed under `+` and `·` (`ℚ̄` is a field, `ℤ₂` a ring).  The general theory is in
`DartLean/Slop/Completion/AlgebraicPadicInt.lean` (any prime `p`), including that it is a **discrete
valuation ring** with uniformizer `p` and that it is **Henselian local**.  `R_160_subring` is that
subring at `p = 2`, and `mem_R_160_carrier_iff_exists_separable` below shows it *is* DART's
description read correctly: `x ∈ R_160` iff `x` is a root of some `f ∈ ℤ_(2)[X]` whose image in
`ℚ[X]` is separable.

This ring is built on `R_69 = ℤ_(2)` (`DartLean/Slop/Rings/R_69/Def.lean`). -/

/-- The embedding `ℤ_(2) ↪ ℤ_2` extending `ℤ ↪ ℤ_2`: every element of `m_69.primeCompl` (i.e.
every integer coprime to `2`) maps to a unit of `ℤ_2` (an odd integer has `2`-adic norm exactly
`1`), so `IsLocalization.lift` extends `Int.castRingHom (PadicInt 2)` along the localization. This
is the "completion map" `ℤ_(2) → ℤ_2` that DART's characterization implicitly uses to view
`ℤ_(2)` as a subring of its completion. -/
noncomputable def R_69_to_PadicInt2 : R_69 →+* PadicInt 2 := by
  apply IsLocalization.lift (M := m_69.primeCompl) (g := Int.castRingHom (PadicInt 2))
  rintro ⟨n, hn⟩
  simp only [m_69, Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
    SetLike.mem_coe, Ideal.mem_span_singleton] at hn
  rw [PadicInt.isUnit_iff]
  have h1 : ‖(Int.castRingHom (PadicInt 2)) n‖ ≤ 1 := by
    simpa using PadicInt.norm_le_one ((n : PadicInt 2))
  have h2 : ¬ ‖(Int.castRingHom (PadicInt 2)) n‖ < 1 := by
    simpa [PadicInt.norm_int_lt_one_iff_dvd] using hn
  exact le_antisymm h1 (not_lt.mp h2)

/-- The embedding `ℤ_(2) ↪ ℚ` (its fraction field): every odd integer is a nonzero rational. -/
noncomputable def R_69_to_Rat : R_69 →+* ℚ := by
  apply IsLocalization.lift (M := m_69.primeCompl) (g := Int.castRingHom ℚ)
  rintro ⟨n, hn⟩
  simp only [m_69, Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
    SetLike.mem_coe, Ideal.mem_span_singleton] at hn
  have hne : (n : ℚ) ≠ 0 := fun h => hn (by simp_all)
  simpa using isUnit_iff_ne_zero.mpr hne

/-- Composing a separable polynomial with `-X` stays separable: if `f` is separable (i.e.
`IsCoprime f (derivative f)`), so is `f.comp (-X)`, since `p ↦ p.comp (-X)` is a ring
automorphism of `R[X]` (its own inverse: `(-X).comp (-X) = X`) and `derivative (f.comp (-X)) =
-((derivative f).comp (-X))` by the chain rule (`derivative (-X) = -1`) — so coprimality of `f`
and `derivative f` transports along this automorphism straight to coprimality of `f.comp (-X)` and
its own derivative. -/
theorem separable_comp_neg_X {R} [CommRing R] {f : Polynomial R} (hf : f.Separable) :
    (f.comp (-X)).Separable := by
  set φ : Polynomial R →+* Polynomial R := eval₂RingHom C (-X) with hφ
  have hφp : ∀ p : Polynomial R, φ p = p.comp (-X) := by
    intro p; simp [hφ, eval₂RingHom, comp]
  have hcop : IsCoprime (φ f) (φ (derivative f)) := IsCoprime.map hf φ
  have hderiv : derivative (φ f) = φ (-derivative f) := by
    rw [hφp, Polynomial.derivative_comp]; simp [hφp]
  have hderiv2 : φ (derivative f) = -derivative (φ f) := by rw [hderiv]; simp
  rw [hderiv2] at hcop
  rw [hφp] at hcop
  exact (IsCoprime.neg_right_iff _ _).mp hcop

/-- The Henselization of `ℤ_(2)` inside its completion: the **algebraic `2`-adic integers**
`ℤ₂ ∩ ℚ̄`.  See `mem_R_160_carrier_iff_exists_separable` for the identification with DART's own
wording ("roots of separable polynomials with coefficients in `ℤ_(2)`", separability read over the
fraction field `ℚ`). -/
def R_160_carrier : Set (PadicInt 2) := {x : PadicInt 2 | IsAlgebraic ℤ x}

/-- The Henselization of `ℤ_(2)`, as a subring of `ℤ₂`: the algebraic `2`-adic integers.
Closure under `+`/`·` is `Subalgebra.algebraicClosure` (see `DartLean/Slop/Completion/AlgebraicPadicInt.lean`),
i.e. it holds because sums and products of algebraic numbers are algebraic. -/
noncomputable def R_160_subring : Subring (PadicInt 2) := AlgebraicPadicInt.algSubring 2

theorem R_160_subring_carrier : (R_160_subring : Set (PadicInt 2)) = R_160_carrier := rfl

@[simp]
theorem mem_R_160_subring_iff {x : PadicInt 2} : x ∈ R_160_subring ↔ IsAlgebraic ℤ x := Iff.rfl

/-- DART's `RING_000160`: the Henselization of `ℤ_(2)`, i.e. `ℤ₂ ∩ ℚ̄`. -/
@[implicit_reducible]
def R_160 : Type := R_160_subring

noncomputable instance : CommRing R_160 := by unfold R_160; infer_instance

noncomputable instance : Nontrivial R_160 := by unfold R_160; infer_instance

/-- `R_160` is a domain: it is a subring of the domain `ℤ_2`. -/
instance : IsDomain R_160 := by unfold R_160; infer_instance

/-! ## The identification with DART's description

`ℤ_(2)` is algebraic over `ℤ` (each `a/s` is a root of `sX - a`), so "algebraic over `ℤ`" and
"algebraic over `ℤ_(2)`" agree; and in characteristic `0` an algebraic element is a root of a
*separable* polynomial over `ℚ`, which can be scaled to have coefficients in `ℤ ⊆ ℤ_(2)`. -/

/-- The Henselization's carrier, described with `ℤ_(2)`-coefficient polynomials: `x ∈ ℤ₂` is
algebraic over `ℤ` iff it is a root of some nonzero `f ∈ ℤ_(2)[X]`.  Denominators are cleared in
both directions by `IsLocalization.integerNormalization` (`ℤ_(2)` is a localization of `ℤ`). -/
theorem mem_R_160_carrier_iff_exists_poly (x : PadicInt 2) :
    x ∈ R_160_carrier ↔ ∃ f : Polynomial R_69, f ≠ 0 ∧ (f.map R_69_to_PadicInt2).IsRoot x := by
  constructor
  · rintro ⟨q, hq0, hq⟩
    refine ⟨q.map (algebraMap ℤ R_69),
      (Polynomial.map_ne_zero_iff R_69_algebraMap_injective).mpr hq0, ?_⟩
    have hmap : (q.map (algebraMap ℤ R_69)).map R_69_to_PadicInt2
        = q.map (algebraMap ℤ (PadicInt 2)) := by
      rw [Polynomial.map_map]; congr 1; exact Subsingleton.elim _ _
    rw [Polynomial.IsRoot, hmap]
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hq
  · rintro ⟨f, hf0, hf⟩
    refine ⟨IsLocalization.integerNormalization m_69.primeCompl f, ?_, ?_⟩
    · rw [Ne, IsLocalization.integerNormalization_eq_zero_iff (M := m_69.primeCompl)
        m_69.primeCompl_le_nonZeroDivisors]
      exact hf0
    · have hx : Polynomial.eval₂ R_69_to_PadicInt2 x f = 0 := by
        simpa [Polynomial.eval_map] using hf.eq_zero
      have h0 := IsLocalization.integerNormalization_eval₂_eq_zero (M := m_69.primeCompl)
        R_69_to_PadicInt2 f hx
      rw [show R_69_to_PadicInt2.comp (algebraMap ℤ R_69) = algebraMap ℤ (PadicInt 2) from
        Subsingleton.elim _ _] at h0
      simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def,
        algebraMap_int_eq] using h0

/-- **DART's description of `RING_000160`, verified.**  An element of `ℤ₂` lies in the
Henselization of `ℤ_(2)` iff it is a root of some `f ∈ ℤ_(2)[X]` that is *separable* — separability
read, as the word classically means, over the fraction field `ℚ` (`f.map R_69_to_Rat` is
separable), not as `IsCoprime f f'` over `ℤ_(2)` (which is unramifiedness). -/
theorem mem_R_160_carrier_iff_exists_separable (x : PadicInt 2) :
    x ∈ R_160_carrier ↔
      ∃ f : Polynomial R_69, (f.map R_69_to_Rat).Separable ∧
        (f.map R_69_to_PadicInt2).IsRoot x := by
  constructor
  · intro hx
    -- `x` is algebraic over `ℚ` inside `ℚ₂`; take its minimal polynomial, which is irreducible
    -- and hence separable (characteristic zero), and clear denominators.
    have hxQ : IsAlgebraic ℚ ((x : ℚ_[2])) := (AlgebraicPadicInt.isAlgebraic_int_iff x).mp hx
    have hxint : IsIntegral ℚ ((x : ℚ_[2])) := isAlgebraic_iff_isIntegral.mp hxQ
    set m : Polynomial ℚ := minpoly ℚ ((x : ℚ_[2])) with hm
    have hmsep : m.Separable := (minpoly.irreducible hxint).separable
    have hmroot : (Polynomial.aeval ((x : ℚ_[2]))) m = 0 := minpoly.aeval ℚ _
    obtain ⟨b, hbmem, hb⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (S := ℚ) m
    set q : Polynomial ℤ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) m with hq
    have hb0 : (b : ℚ) ≠ 0 := by
      simpa using (map_ne_zero_iff (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)).mpr
        (nonZeroDivisors.ne_zero hbmem)
    refine ⟨q.map (algebraMap ℤ R_69), ?_, ?_⟩
    · -- separability of `b • m`, a unit multiple of the separable `m`
      have hmap : (q.map (algebraMap ℤ R_69)).map R_69_to_Rat = q.map (algebraMap ℤ ℚ) := by
        rw [Polynomial.map_map]
        congr 1
        exact Subsingleton.elim _ _
      rw [hmap, hb]
      have hbu : IsUnit (C ((b : ℚ))) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb0)
      rw [← IsScalarTower.algebraMap_smul ℚ b m, Polynomial.smul_eq_C_mul]
      simpa using Polynomial.Separable.unit_mul hbu hmsep
    · -- `q` vanishes at `x`
      have hqQ : (Polynomial.aeval ((x : ℚ_[2]))) q = 0 :=
        IsLocalization.integerNormalization_aeval_eq_zero (M := nonZeroDivisors ℤ) m hmroot
      have hz : (Polynomial.aeval x q : PadicInt 2) = 0 := by
        apply AlgebraicPadicInt.coeAlgHom_injective
        rw [map_zero, ← Polynomial.aeval_algHom_apply]
        exact hqQ
      have hmap2 : (q.map (algebraMap ℤ R_69)).map R_69_to_PadicInt2
          = q.map (algebraMap ℤ (PadicInt 2)) := by
        rw [Polynomial.map_map]
        congr 1
        exact Subsingleton.elim _ _
      rw [Polynomial.IsRoot, hmap2]
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hz
  · rintro ⟨f, hsep, hroot⟩
    have hf0 : f ≠ 0 := by
      intro h
      rw [h] at hsep
      simp at hsep
      exact hsep.ne_zero rfl
    exact (mem_R_160_carrier_iff_exists_poly x).mpr ⟨f, hf0, hroot⟩

attribute [dart_ring] R_160

end DartLean
