module

public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesPrime
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.RingTheory.LocalRing.Module

@[expose] public section

universe u

namespace DartLean

open PowerSeries

/-! # `R⟦X⟧` is never principal / Bézout / hereditary / free-ideal, even over a DVR

`MP_14` infrastructure.  A single ideal does all the work:

> For a commutative domain `S` and a **nonzero nonunit** `a : S`, the finitely generated ideal
> `(C a, X) ⊆ S⟦X⟧` is **not principal** (`not_isPrincipal_span_pair_powerSeries`).

The proof is three coefficient comparisons: if `(C a, X) = (f)` then `f ∣ C a` forces
`constantCoeff f ≠ 0`, `f ∣ X` then forces the cofactor to have zero constant coefficient and
hence (degree-`1` coefficient) `constantCoeff f` to be a unit, so `f` is a unit of `S⟦X⟧`
(`PowerSeries.isUnit_iff_constantCoeff`) and `(f) = ⊤` — but `1 ∈ (C a, X)` would make `a` a unit.

Taking `S` to be a **DVR** (`PSDvrWitness = (ULift ℚ)⟦t⟧`) and `a = t` gives a base ring which is
a PID — hence a principal ideal ring, a Bézout domain, left hereditary, semihereditary and a free
ideal ring — whose power series ring is none of these.  For the projectivity-flavoured properties
(`P_70`, `P_71`) the extra ingredient is that `S⟦X⟧` is **local** whenever `S` is
(`isLocalRing_powerSeries`), so a finitely generated projective ideal there is free
(`Module.free_of_flat_of_isLocalRing`), and a free ideal of a commutative domain is principal
(`isPrincipal_of_free_ideal`).

Contrast with the classical polynomial picture: this is the exact power-series analogue of
"`ℤ[X]` is not a PID because `(2, X)` is not principal", and the reason `MP_14` fails for the
whole principal/Bézout/hereditary/fir family is the same dimension jump
(`dim S⟦X⟧ = dim S + 1` for Noetherian `S`).
-/

section LocalRing

/-- **`R⟦X⟧` is local whenever `R` is.**  Immediate from
`PowerSeries.isUnit_iff_constantCoeff`: a power series is a unit iff its constant coefficient is,
and `constantCoeff (1 - f) = 1 - constantCoeff f`.  Missing from Mathlib, which only has the
`Field`/DVR special case `k⟦X⟧`. -/
theorem isLocalRing_powerSeries (R : Type*) [CommRing R] [IsLocalRing R] :
    IsLocalRing R⟦X⟧ := by
  have : Nontrivial R⟦X⟧ := inferInstance
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (constantCoeff f) with h | h
  · exact Or.inl (isUnit_iff_constantCoeff.mpr h)
  · exact Or.inr (isUnit_iff_constantCoeff.mpr (by simpa using h))

end LocalRing

section FreeIsPrincipal

variable {S : Type*} [CommRing S] [IsDomain S]

/-- **A free ideal of a commutative domain is principal.**  Two distinct basis vectors `b i`,
`b j` of an ideal `I ⊆ S` satisfy the nontrivial relation `(b j) • b i - (b i) • b j = 0`
(commutativity), so linear independence forces the index type to be a subsingleton; the single
basis vector then generates.  Reusable: this is the standard "commutative fir = PID / commutative
semifir = Bézout domain" reduction. -/
theorem isPrincipal_of_free_ideal (I : Ideal S) [Module.Free S I] : Submodule.IsPrincipal I := by
  classical
  set b := Module.Free.chooseBasis S I with hb
  rcases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex S I) with hι | hne
  · have hsub : Subsingleton I := b.repr.toEquiv.subsingleton
    refine ⟨⟨0, ?_⟩⟩
    rw [Submodule.span_zero_singleton]
    exact Submodule.eq_bot_iff _ |>.mpr fun x hx =>
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : I) 0)
  · obtain ⟨i₀⟩ := hne
    have hss : ∀ i j : Module.Free.ChooseBasisIndex S I, i = j := by
      intro i j
      by_contra hne
      have hrel : Finsupp.linearCombination S b
          (Finsupp.single i ((b j : S)) - Finsupp.single j ((b i : S))) = 0 := by
        rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
        apply Subtype.ext
        simp [mul_comm]
      have := (linearIndependent_iff.mp b.linearIndependent) _ hrel
      have hij : ((b j : S)) = 0 := by
        have := congrArg (fun l => l i) this
        simpa [Finsupp.single_apply, hne, Ne.symm hne] using this
      exact b.ne_zero j (Subtype.ext hij)
    have hrange : Set.range b = {b i₀} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact congrArg b (hss i i₀)
      · rintro rfl
        exact ⟨i₀, rfl⟩
    refine ⟨⟨(b i₀ : S), ?_⟩⟩
    have h1 : Submodule.map I.subtype ⊤ = I := Submodule.map_subtype_top I
    calc I = Submodule.map I.subtype ⊤ := h1.symm
      _ = Submodule.map I.subtype (Submodule.span S (Set.range b)) := by rw [b.span_eq]
      _ = Submodule.span S (I.subtype '' (Set.range b)) := Submodule.map_span _ _
      _ = Submodule.span S {((b i₀ : S))} := by rw [hrange]; simp

/-- **Every ideal of a commutative principal ideal domain is free.**  `Ideal.isoBaseOfIsPrincipal`
for the nonzero ideals, `Module.Free.of_subsingleton` for `⊥`. -/
theorem free_ideal_of_isPrincipalIdealRing [IsPrincipalIdealRing S] (I : Ideal S) :
    Module.Free S I := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact Module.Free.of_subsingleton S _
  · exact Module.Free.of_equiv (Ideal.isoBaseOfIsPrincipal hI)

/-- Every ideal of a commutative principal ideal domain is projective. -/
theorem projective_ideal_of_isPrincipalIdealRing [IsPrincipalIdealRing S] (I : Ideal S) :
    Module.Projective S I :=
  have := free_ideal_of_isPrincipalIdealRing I
  Module.Projective.of_free

end FreeIsPrincipal

section NotPrincipal

variable {S : Type*} [CommRing S] [IsDomain S]

/-- **The key ideal: `(C a, X)` is not principal in `S⟦X⟧`**, for any nonzero nonunit `a` of a
commutative domain `S`.  The power-series analogue of `(2, X) ⊆ ℤ[X]`. -/
theorem not_isPrincipal_span_pair_powerSeries {a : S} (ha0 : a ≠ 0) (hau : ¬ IsUnit a) :
    ¬ (Ideal.span {(C a : S⟦X⟧), (X : S⟦X⟧)}).IsPrincipal := by
  rintro ⟨f, hf⟩
  replace hf : Ideal.span {(C a : S⟦X⟧), (X : S⟦X⟧)} = Ideal.span {f} := hf
  have hCa : (C a : S⟦X⟧) ∈ Ideal.span {f} := by
    rw [← hf]; exact Ideal.subset_span (by simp)
  have hXm : (X : S⟦X⟧) ∈ Ideal.span {f} := by
    rw [← hf]; exact Ideal.subset_span (by simp)
  rw [Ideal.mem_span_singleton'] at hCa hXm
  obtain ⟨h, hh⟩ := hCa
  obtain ⟨g, hg⟩ := hXm
  -- `constantCoeff f ≠ 0`, since `constantCoeff h * constantCoeff f = a ≠ 0`.
  have hf0 : constantCoeff f ≠ 0 := by
    intro h0
    refine ha0 ?_
    have := congrArg constantCoeff hh
    simpa [h0] using this.symm
  -- `constantCoeff g = 0`, since `constantCoeff g * constantCoeff f = constantCoeff X = 0`.
  have hg0 : constantCoeff g = 0 := by
    have h2 := congrArg constantCoeff hg
    simp only [map_mul, constantCoeff_X] at h2
    rcases mul_eq_zero.mp h2 with h1 | h1
    · exact h1
    · exact absurd h1 hf0
  -- Degree-one coefficient: `coeff 1 g * constantCoeff f = 1`, so `constantCoeff f` is a unit.
  have hone : coeff 1 g * constantCoeff f = 1 := by
    have h3 := congrArg (coeff (1 + 0)) hg
    rw [powerSeries_coeff_mul_of_lt_eq_zero (n := 1) (m := 0)
      (fun i hi => by
        interval_cases i
        simpa using hg0) (fun j hj => absurd hj (Nat.not_lt_zero j))] at h3
    simpa using h3
  have hfu : IsUnit f :=
    isUnit_iff_constantCoeff.mpr (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hone))
  -- A unit generator makes the ideal everything, but `1 ∉ (C a, X)`.
  have htop : (Ideal.span {(C a : S⟦X⟧), (X : S⟦X⟧)}) = ⊤ := by
    rw [hf, Ideal.span_singleton_eq_top.mpr hfu]
  have h1 : (1 : S⟦X⟧) ∈ Ideal.span {(C a : S⟦X⟧), (X : S⟦X⟧)} := by
    rw [htop]; trivial
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp h1
  refine hau (IsUnit.of_mul_eq_one (constantCoeff c) ?_)
  have h4 := congrArg constantCoeff hcd
  simp only [map_add, map_mul, constantCoeff_C, constantCoeff_X, mul_zero, add_zero,
    map_one] at h4
  rw [mul_comm]
  exact h4

end NotPrincipal

/-! ## The witness: a DVR, whose power series ring is a two-dimensional regular local ring -/

/-- The base witness `k⟦t⟧` for `k = ULift ℚ`: a discrete valuation ring, hence a PID, hence a
principal ideal ring, a Bézout domain, hereditary, semihereditary and a free ideal ring. -/
abbrev PSDvrWitness : Type u := PowerSeries QWitness.{u}

/-- The non-principal finitely generated ideal `(t, X)` of `PSDvrWitness⟦X⟧`. -/
noncomputable def psBadIdeal : Ideal (PowerSeries PSDvrWitness.{u}) :=
  Ideal.span {(C (X : PSDvrWitness.{u}) : PowerSeries PSDvrWitness.{u}),
    (X : PowerSeries PSDvrWitness.{u})}

theorem psBadIdeal_eq : psBadIdeal.{u} =
    Ideal.span {(C (X : PSDvrWitness.{u}) : PowerSeries PSDvrWitness.{u}),
      (X : PowerSeries PSDvrWitness.{u})} := rfl

theorem psBadIdeal_fg : (psBadIdeal.{u}).FG :=
  Submodule.fg_span (Set.toFinite _)

theorem not_isPrincipal_psBadIdeal : ¬ (psBadIdeal.{u}).IsPrincipal := by
  refine not_isPrincipal_span_pair_powerSeries (S := PSDvrWitness.{u}) X_ne_zero ?_
  intro h
  rw [isUnit_iff_constantCoeff, constantCoeff_X] at h
  exact not_isUnit_zero h

theorem not_free_psBadIdeal : ¬ Module.Free (PowerSeries PSDvrWitness.{u}) psBadIdeal.{u} := by
  intro h
  exact not_isPrincipal_psBadIdeal (isPrincipal_of_free_ideal _)

theorem not_projective_psBadIdeal :
    ¬ Module.Projective (PowerSeries PSDvrWitness.{u}) psBadIdeal.{u} := by
  intro h
  have hloc : IsLocalRing (PowerSeries PSDvrWitness.{u}) :=
    isLocalRing_powerSeries PSDvrWitness.{u}
  have hfin : Module.Finite (PowerSeries PSDvrWitness.{u}) psBadIdeal.{u} :=
    Module.Finite.iff_fg.mpr psBadIdeal_fg
  have hflat : Module.Flat (PowerSeries PSDvrWitness.{u}) psBadIdeal.{u} :=
    Module.Flat.of_projective
  exact not_free_psBadIdeal (Module.free_of_flat_of_isLocalRing)

end DartLean
