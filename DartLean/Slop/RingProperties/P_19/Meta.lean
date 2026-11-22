module

public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingProperties.P_64.Meta
public import DartLean.Slop.RingProperties.P_80.Meta
public import DartLean.Slop.Products.PiBooleanProducts
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_19` (quasi-Frobenius)

`P_19` is *literally* `P_64.left ∧ P_80.left` (`DartLean/Slop/RingProperties/P_19/Def.lean`:
Noetherian and self-injective). Every `MP_<k>` in this framework has a hypothesis that is either
`P.left R` pointwise or `∀ i, P.left (R i)`/`∀ᵢ`, so a conjunction `(P ∧ Q).left R` splits into
`P.left R` and `Q.left R`, each metaproperty fact is applied separately, and the two conclusions
recombine into `(P ∧ Q).left _`. This file carries out that generic argument by hand for each of
DART's positive `MP_<k>` facts for `PROP_000019`, reusing `P_64`'s and `P_80`'s own `Meta.lean`
files rather than reproving anything:

* `MP_5_P_19` and `MP_8_P_19` are **entirely free**: both `MP_5_P_64`/`MP_8_P_64` (Noetherian) and
  `MP_5_P_80`/`MP_8_P_80` (self-injective) are already proved, so combining them is a two-line `⟨_, _⟩`.
* `MP_1_P_19` follows from `MP_1_P_80` (Morita invariance of self-injectivity) and
  `MP_1_P_64` (see `P_64/Meta.lean`: Noetherian-ness passes
  to matrix rings directly via Mathlib's `IsNoetherianRing.of_finite` instance, then
  `DartLean.Slop.Matrix.Morita`'s `MP_1_of_MP_2_and_MP_8` bridge); `MP_2_P_19` is the generic
  `MP_2_of_MP_1` bridge from it. -/

/-- **Morita invariance.** Combines `MP_1_P_64` and `MP_1_P_80` pointwise. -/
@[dart_metaproperty]
theorem MP_1_P_19 : MP_1 P_19 := by
  dsimp [MP_1, P_19, RingProperty.left] at *
  intro R S _ _ equiv hR
  exact ⟨MP_1_P_64 equiv hR.1, MP_1_P_80 equiv hR.2⟩

@[dart_metaproperty]
theorem MP_2_P_19 : MP_2 P_19 := MP_2_of_MP_1 MP_1_P_19

/-- **Finite products.** Combines `MP_5_P_64` and `MP_5_P_80` pointwise. -/
@[dart_metaproperty]
theorem MP_5_P_19 : MP_5 P_19 := by
  dsimp [MP_5, P_19, RingProperty.left] at *
  intro ι _ _ R _ hR
  exact ⟨MP_5_P_64 R (fun i => (hR i).1), MP_5_P_80 R (fun i => (hR i).2)⟩

/-- **The full-idempotent corner.** Combines `MP_8_P_64` and `MP_8_P_80` pointwise. -/
@[dart_metaproperty]
theorem MP_8_P_19 : MP_8 P_19 := by
  dsimp [MP_8, P_19, RingProperty.left] at *
  intro R _ e idem hfull hR
  exact ⟨MP_8_P_64 idem hfull hR.1, MP_8_P_80 idem hfull hR.2⟩

/-! ### Localizations (`MP_9`) -/

section Localizations

universe u

variable {R : Type u} [CommRing R]

/-- The annihilator of a single element `s`, as an ideal: Mathlib's `Ideal.torsionOf` at
`M = R`.  (Bridging lemma only — the ideal itself is `Ideal.torsionOf R R s`.) -/
private theorem mem_annIdeal {s a : R} : a ∈ Ideal.torsionOf R R s ↔ s * a = 0 := by
  rw [Ideal.mem_torsionOf_iff, smul_eq_mul, mul_comm]

/-- **A single `s₀ ∈ S` carries the whole kernel of a localization map, when `R` is Noetherian.**
The ideals `ann(s)`, `s ∈ S`, form a directed family (`ann s ⊔ ann t ≤ ann (s t)`), so a Noetherian
`R` has a *maximal* one, `ann s₀`, and maximality forces `ann s ≤ ann s₀` for every `s ∈ S` — i.e.
`ker (R → S⁻¹R) ≤ ann s₀`. -/
private theorem exists_mem_ker_le_annIdeal (hn : IsNoetherianRing R) (S : Submonoid R) :
    ∃ s₀ ∈ S, ∀ a : R, algebraMap R (Localization S) a = 0 → a ∈ Ideal.torsionOf R R s₀ := by
  obtain ⟨I₀, ⟨s₀, hs₀, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr hn {I : Ideal R | ∃ s ∈ S, I = Ideal.torsionOf R R s}
      ⟨Ideal.torsionOf R R 1, 1, S.one_mem, rfl⟩
  refine ⟨s₀, hs₀, fun a ha => ?_⟩
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff (M := S) (Localization S) a).mp ha
  have hle : Ideal.torsionOf R R s₀ ≤ Ideal.torsionOf R R (s₀ * (t : R)) := by
    intro b hb
    rw [mem_annIdeal] at hb ⊢
    rw [mul_comm s₀ (t : R), mul_assoc, hb, mul_zero]
  have heq : Ideal.torsionOf R R s₀ = Ideal.torsionOf R R (s₀ * (t : R)) :=
    eq_of_le_of_not_lt hle (hmax _ ⟨s₀ * (t : R), S.mul_mem hs₀ t.property, rfl⟩)
  have hmem : a ∈ Ideal.torsionOf R R (s₀ * (t : R)) := by
    rw [mem_annIdeal, mul_assoc, ht, mul_zero]
  rwa [← heq] at hmem

/-- **A commutative quasi-Frobenius ring is (Artinian and) self-injective, and both survive
localization.**  `MP_9`-specific engine: for `R` commutative Artinian and Noetherian there is an
`e : R` with `algebraMap R (S⁻¹R) e = 1` whose annihilator swallows the kernel of the structure map,
so `t ↦ e * (any preimage of t)` is a well-defined `R`-linear **section** of `R ↠ S⁻¹R`.  Baer's
criterion then transfers verbatim. -/
theorem exists_localization_section (hn : IsNoetherianRing R) (hart : IsArtinianRing R)
    (S : Submonoid R) :
    ∃ e : R, algebraMap R (Localization S) e = 1 ∧
      ∀ a : R, algebraMap R (Localization S) a = 0 → e * a = 0 := by
  obtain ⟨s₀, hs₀, hker⟩ := exists_mem_ker_le_annIdeal hn S
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd s₀ (1 : R)
  simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one] at hy
  -- shift the exponent up by one so that it is positive
  set m := n + 1 with hm
  have hym : s₀ ^ m = s₀ ^ (m + 1) * y := by
    have hfac : s₀ ^ (m + 1) * y = s₀ * (s₀ ^ m * y) := by ring
    rw [hfac, hy, hm]
    ring
  refine ⟨s₀ ^ m * y ^ m, ?_, ?_⟩
  · -- `algebraMap s₀` is a unit, and `s₀ ^ m = s₀ ^ (m+1) * y` cancels to `s₀ * y = 1` downstairs
    have hu : IsUnit (algebraMap R (Localization S) s₀) :=
      IsLocalization.map_units (Localization S) ⟨s₀, hs₀⟩
    have hcong := congrArg (algebraMap R (Localization S)) hym
    simp only [map_mul, map_pow] at hcong
    have h1 : (algebraMap R (Localization S) s₀) ^ m
        = (algebraMap R (Localization S) s₀) ^ m *
          (algebraMap R (Localization S) s₀ * algebraMap R (Localization S) y) := by
      conv_lhs => rw [hcong]
      ring
    have h2 : algebraMap R (Localization S) s₀ * algebraMap R (Localization S) y = 1 :=
      ((hu.pow m).mul_left_cancel (by rw [mul_one]; exact h1.symm))
    rw [map_mul, map_pow, map_pow, ← mul_pow, h2, one_pow]
  · intro a ha
    have h0 : s₀ * a = 0 := mem_annIdeal.mp (hker a ha)
    have hpow : s₀ ^ m * a = 0 := by
      rw [hm, pow_succ]
      calc s₀ ^ n * s₀ * a = s₀ ^ n * (s₀ * a) := by ring
        _ = 0 := by rw [h0, mul_zero]
    calc s₀ ^ m * y ^ m * a = y ^ m * (s₀ ^ m * a) := by ring
      _ = 0 := by rw [hpow, mul_zero]

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000019`).

A commutative quasi-Frobenius ring is *Artinian* (Faith's theorem — already formalized here as
`P19.isSemiprimaryRing_of_injective` — plus Hopkins–Levitzki,
`P19.isArtinianRing_of_isSemiprimaryRing`), so the structure map `R → S⁻¹R` is **surjective**
(`IsArtinianRing.localization_surjective`) and Noetherianity descends for free.  The content is
therefore entirely in self-injectivity, and the point is that this particular surjection **splits**:

* `R` Noetherian makes the kernel `⋃_{s ∈ S} ann(s)` equal to a *single* `ann(s₀)`
  (`exists_mem_ker_le_annIdeal`);
* `R` Artinian gives `s₀ᵐ = s₀ᵐ⁺¹ y`, and `e := s₀ᵐ yᵐ` then satisfies `φ e = 1` and
  `ker φ ⊆ ann(e)` (`exists_localization_section`) — concretely, `S⁻¹R` is the ring direct factor `eR` of
  `R ≅ eR × (1−e)R`;
* so `σ : t ↦ e · (any preimage of t)` is a well-defined **`R`-linear section** of `φ`.

Given that section, Baer's criterion transfers in four lines of algebra: an ideal `𝔞` of `S⁻¹R`
and a linear `g : 𝔞 → S⁻¹R` pull back to `I := φ⁻¹ 𝔞` and `σ ∘ g ∘ φ`, `Module.Baer R R` writes the
latter as multiplication by some `c₀ ∈ R`, and pushing back down `g` is multiplication by `φ c₀`.
(`Module.Baer.of_injective` / `Module.Baer.injective` convert to and from `Module.Injective`.)

Classically: a commutative QF ring is a finite product of Artinian local rings with simple socle,
and a localization of it is the sub-product supported on the factors not killed by `S`, which is
again QF.  Faith, *Algebra II*, §24; Lam, *Lectures on Modules and Rings*, GTM **189**, §15;
Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP Tracts **158**, §1. -/
@[dart_metaproperty]
theorem MP_9_P_19 : MP_9 P_19 := by
  dsimp [MP_9, P_19, P_64, P_80, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hnoeth, hinj⟩ := h
  have hn : IsNoetherianRing R := hnoeth
  have hsemi : IsSemiprimaryRing R := P19.isSemiprimaryRing_of_injective hn hinj
  have hart : IsArtinianRing R := P19.isArtinianRing_of_isSemiprimaryRing hn
  have hsurj : Function.Surjective (algebraMap R (Localization S)) :=
    IsArtinianRing.localization_surjective S (Localization S)
  refine ⟨isNoetherianRing_of_surjective R (Localization S)
      (algebraMap R (Localization S)) hsurj, ?_⟩
  -- self-injectivity, via Baer's criterion and the section built above
  obtain ⟨e, he1, he0⟩ := exists_localization_section hn hart S
  have hbaerR : Module.Baer R R := Module.Baer.of_injective hinj
  set T := Localization S with hT
  set φ := algebraMap R T with hφ
  -- a set-theoretic preimage, corrected by `e` into an `R`-linear section
  choose σ₀ hσ₀ using hsurj
  set σ : T → R := fun t => e * σ₀ t with hσdef
  have hσeq : ∀ a b : R, φ a = φ b → e * a = e * b := by
    intro a b hab
    have : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have := he0 _ this
    linear_combination this
  have hφσ : ∀ t : T, φ (σ t) = t := by
    intro t
    rw [hσdef]
    simp only [map_mul, he1, one_mul, hσ₀ t]
  have hσadd : ∀ t t' : T, σ (t + t') = σ t + σ t' := by
    intro t t'
    have hpre : φ (σ₀ (t + t')) = φ (σ₀ t + σ₀ t') := by
      rw [map_add, hσ₀, hσ₀, hσ₀]
    have h2 := hσeq _ _ hpre
    rw [hσdef]
    simp only
    rw [h2, mul_add]
  have hσsmul : ∀ (r : R) (t : T), σ (φ r * t) = r * σ t := by
    intro r t
    have hpre : φ (σ₀ (φ r * t)) = φ (r * σ₀ t) := by
      rw [map_mul, hσ₀, hσ₀]
    have h2 := hσeq _ _ hpre
    rw [hσdef]
    simp only
    rw [h2]; ring
  refine Module.Baer.injective ?_
  intro 𝔞 g
  obtain ⟨G', hG'⟩ := hbaerR (Ideal.comap φ 𝔞)
    { toFun := fun a => σ (g ⟨φ a.val, Ideal.mem_comap.mp a.property⟩)
      map_add' := by
        intro a b
        have h1 : (⟨φ (a + b).val, Ideal.mem_comap.mp (a + b).property⟩ : 𝔞)
            = ⟨φ a.val, Ideal.mem_comap.mp a.property⟩ + ⟨φ b.val, Ideal.mem_comap.mp b.property⟩ := by
          apply Subtype.ext
          simp [map_add]
        simp only [h1, map_add]
        exact hσadd _ _
      map_smul' := by
        intro r a
        have h1 : (⟨φ (r • a).val, Ideal.mem_comap.mp (r • a).property⟩ : 𝔞)
            = φ r • ⟨φ a.val, Ideal.mem_comap.mp a.property⟩ := by
          apply Subtype.ext
          simp [smul_eq_mul, map_mul]
        simp only [h1, map_smul, RingHom.id_apply, smul_eq_mul]
        exact hσsmul _ _ }
  refine ⟨(φ (G' 1)) • LinearMap.id, ?_⟩
  intro x hx
  have hax : φ (σ₀ x) = x := hσ₀ x
  have haI : σ₀ x ∈ Ideal.comap φ 𝔞 := Ideal.mem_comap.mpr (by rw [hax]; exact hx)
  have hG'mul : ∀ a : R, G' a = a * G' 1 := by
    intro a
    have h0 : G' a = G' (a • (1 : R)) := by rw [smul_eq_mul, mul_one]
    rw [h0, map_smul, smul_eq_mul]
  have h1 : (⟨φ (σ₀ x), Ideal.mem_comap.mp haI⟩ : 𝔞) = ⟨x, hx⟩ := Subtype.ext hax
  have key : σ (g ⟨x, hx⟩) = σ₀ x * G' 1 := by
    have h2 := hG' (σ₀ x) haI
    rw [hG'mul] at h2
    rw [← h1]
    exact h2.symm
  have h3 := congrArg φ key
  rw [hφσ, map_mul, hax] at h3
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
  rw [h3, mul_comm]

end Localizations

/-! ## Arbitrary products (`MP_6`): FALSE, through the Noetherian conjunct

DART-unrecorded (`METAPROP_000006` has no record for `PROP_000019`).

The two conjuncts behave *differently* here: **self-injectivity is
stable under arbitrary products** (`MP_6_P_80`, `DartLean/Slop/Products/PiInjective.lean` — the
per-coordinate Baer extension assembles with no finiteness at all), so it is the *Noetherian*
conjunct alone that kills `MP_6` for quasi-Frobenius rings.  The standing witness `∏_ℕ 𝔽₂` is a
product of fields: every factor is semisimple, hence Noetherian and self-injective, hence QF; the
product is self-injective but not Noetherian (`not_isNoetherianRing_booleanWitness`). -/

/-- `𝔽₂` is quasi-Frobenius: a field is Noetherian and, being semisimple, self-injective. -/
theorem P_19_f2Witness : P_19 F2Witness.{u} := by
  dsimp [P_19, P_64, P_80, RingProperty.left]
  exact ⟨inferInstance, Module.injective_of_isSemisimpleRing _ _⟩

/-- `∏_ℕ 𝔽₂` is not quasi-Frobenius: it is self-injective but not Noetherian. -/
theorem not_P_19_booleanWitness : ¬ P_19 BooleanWitness.{u} := by
  dsimp [P_19, P_64, P_80, RingProperty.left]
  exact fun h => not_isNoetherianRing_booleanWitness h.1

end DartLean
