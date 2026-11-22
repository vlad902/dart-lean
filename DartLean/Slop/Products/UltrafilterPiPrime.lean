module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Filtration

@[expose] public section

namespace DartLean

/-!
# Ultrafilter primes of an infinite product of commutative rings

Shared infrastructure for the `MP_6` (arbitrary product) column.

For a *finite* index type `ι`, `Spec (∏ᵢ Rᵢ)` is the disjoint union `⊔ᵢ Spec (Rᵢ)`
(`DartLean/Slop/Products/PiSpectrum.lean`), because the coordinate idempotents sum to `1` and hence one of
them escapes any given prime.  For an **infinite** `ι` this fails, and the extra "residual" primes
are exactly the ones recorded here: given an ultrafilter `𝒰` on `ι` and a coordinatewise family of
primes `𝔮 i ⊆ R i`, the set

  `germIdeal 𝒰 𝔮 = {a | {i | a i ∈ 𝔮 i} ∈ 𝒰}`

is a prime ideal of `∏ᵢ Rᵢ` (the preimage of the ultraproduct's `∏ᵢ 𝔮 i / 𝒰`).  These are the
`βι`-primes that break every "stalkwise" property at infinite index — see
`DartLean/Slop/Rings/R_100054/Def.lean` (`P_141`, J-1) and
`DartLean/Slop/RingProperties/P_139/MetaRefutations.lean` (`not_MP_6_P_139`, universally
Japanese).

The three facts that do all the work:

* `nilGerm 𝒰 = germIdeal 𝒰 (fun _ ↦ ⊥)` is contained in **every** prime obtained this way, and
  the indicator idempotent `ind R Z` of a set `Z ∈ 𝒰` lies *outside* every prime containing
  `nilGerm 𝒰` (`ind_notMem_of_nilGerm_le`);
* consequently `nilGerm 𝒰` dies in each such localization
  (`algebraMap_eq_zero_of_mem_nilGerm`) — so `nilGerm 𝒰` itself is a **minimal** prime with a
  *field* stalk when every `R i` is a domain (`isField_localization_nilGerm`);
* and a "`𝒰`-deep" element (one that is divisible by `uⁿ` up to `nilGerm 𝒰`, for every `n`)
  survives in the localization, so Krull's intersection theorem forbids the stalk from being
  Noetherian (`not_isNoetherianRing_localization_of_deep`).

Nothing here uses `Filter.Germ`/Łoś: the germ ideals are handled directly as ideals of the
product, which is all any of the consumers need.
-/

namespace UPi

open Filter

variable {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]

/-! ## The germ ideal of a coordinatewise family of ideals -/

/-- The ideal `{a | {i | a i ∈ 𝔮 i} ∈ 𝒰}` of `∏ᵢ Rᵢ`: the preimage of `∏ᵢ (𝔮 i) / 𝒰` under the
quotient map to the ultraproduct. -/
def germIdeal (𝒰 : Ultrafilter ι) (𝔮 : ∀ i, Ideal (R i)) : Ideal (∀ i, R i) where
  carrier := {a | {i | a i ∈ 𝔮 i} ∈ 𝒰}
  add_mem' {a b} ha hb := by
    refine Filter.mem_of_superset (Filter.inter_mem ha hb) ?_
    rintro i ⟨hi1, hi2⟩
    exact (𝔮 i).add_mem hi1 hi2
  zero_mem' := by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro i _
    exact (𝔮 i).zero_mem
  smul_mem' c a ha := by
    refine Filter.mem_of_superset ha ?_
    intro i hi
    exact (𝔮 i).mul_mem_left _ hi

@[simp]
theorem mem_germIdeal {𝒰 : Ultrafilter ι} {𝔮 : ∀ i, Ideal (R i)} {a : ∀ i, R i} :
    a ∈ germIdeal 𝒰 𝔮 ↔ {i | a i ∈ 𝔮 i} ∈ 𝒰 := Iff.rfl

/-- **The germ ideal of a family of primes is prime.**  Primality is exactly the ultrafilter
axiom: `{i | aᵢbᵢ ∈ 𝔮ᵢ} ⊆ {i | aᵢ ∈ 𝔮ᵢ} ∪ {i | bᵢ ∈ 𝔮ᵢ}`, and an ultrafilter containing a union
contains one of the pieces. -/
theorem germIdeal_isPrime (𝒰 : Ultrafilter ι) (𝔮 : ∀ i, Ideal (R i))
    (h : ∀ i, (𝔮 i).IsPrime) : (germIdeal 𝒰 𝔮).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one]
    intro hone
    have hempty : {i | (1 : ∀ i, R i) i ∈ 𝔮 i} = (∅ : Set ι) := by
      ext i
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hi => (h i).ne_top (Ideal.eq_top_iff_one _ |>.mpr hi)
    exact Filter.empty_notMem (𝒰 : Filter ι) (hempty ▸ hone)
  · intro a b hab
    have hsub : {i | (a * b) i ∈ 𝔮 i} ⊆ {i | a i ∈ 𝔮 i} ∪ {i | b i ∈ 𝔮 i} := by
      intro i hi
      exact (h i).mem_or_mem hi
    have : {i | a i ∈ 𝔮 i} ∪ {i | b i ∈ 𝔮 i} ∈ 𝒰 := Filter.mem_of_superset hab hsub
    exact Ultrafilter.union_mem_iff.mp this

/-- The **ultrafilter nil-germ**: `{a | a i = 0 for `𝒰`-almost all i}`.  When each `R i` is a
domain this is a *minimal* prime of `∏ᵢ Rᵢ`. -/
abbrev nilGerm (𝒰 : Ultrafilter ι) : Ideal (∀ i, R i) := germIdeal 𝒰 (fun i => (⊥ : Ideal (R i)))

theorem mem_nilGerm {𝒰 : Ultrafilter ι} {a : ∀ i, R i} :
    a ∈ nilGerm (R := R) 𝒰 ↔ {i | a i = 0} ∈ 𝒰 := by
  simp only [nilGerm, mem_germIdeal, Ideal.mem_bot]

theorem nilGerm_isPrime (𝒰 : Ultrafilter ι) [∀ i, IsDomain (R i)] :
    (nilGerm (R := R) 𝒰).IsPrime :=
  germIdeal_isPrime _ _ fun _ => Ideal.isPrime_bot

/-- Every germ prime contains the nil-germ. -/
theorem nilGerm_le (𝒰 : Ultrafilter ι) (𝔮 : ∀ i, Ideal (R i)) :
    nilGerm (R := R) 𝒰 ≤ germIdeal 𝒰 𝔮 := by
  intro a ha
  refine Filter.mem_of_superset (mem_nilGerm.mp ha) ?_
  intro i hi
  have hi0 : a i = 0 := hi
  exact (show a i ∈ 𝔮 i from hi0 ▸ (𝔮 i).zero_mem)

/-- **Monotonicity of germ ideals.** -/
theorem germIdeal_mono (𝒰 : Ultrafilter ι) {𝔮 𝔭 : ∀ i, Ideal (R i)} (h : ∀ i, 𝔮 i ≤ 𝔭 i) :
    germIdeal 𝒰 𝔮 ≤ germIdeal 𝒰 𝔭 := by
  intro a ha
  exact Filter.mem_of_superset ha fun i hi => h i hi

/-- **The product of two germ ideals sits inside the germ ideal of the coordinatewise
products.** -/
theorem germIdeal_mul_le (𝒰 : Ultrafilter ι) (𝔮 𝔭 : ∀ i, Ideal (R i)) :
    germIdeal 𝒰 𝔮 * germIdeal 𝒰 𝔭 ≤ germIdeal 𝒰 (fun i => 𝔮 i * 𝔭 i) := by
  rw [Ideal.mul_le]
  intro a ha b hb
  refine Filter.mem_of_superset (Filter.inter_mem ha hb) ?_
  rintro i ⟨h1, h2⟩
  exact Ideal.mul_mem_mul h1 h2

/-- **An ultrafilter picks out a constant value of any function to a finite type.**  (The
"`𝒰`-limit"; used to split a coefficient sequence into its `𝒰`-constant part and a remainder.) -/
theorem exists_setOf_eq_mem {α β : Type*} [Finite β] (𝒰 : Ultrafilter α) (f : α → β) :
    ∃ b : β, {i | f i = b} ∈ 𝒰 := by
  have huniv : (⋃ b ∈ (Set.univ : Set β), {i | f i = b}) ∈ 𝒰 := by
    have he : (⋃ b ∈ (Set.univ : Set β), {i | f i = b}) = Set.univ := by
      ext i; simp
    rw [he]
    exact Filter.univ_mem
  obtain ⟨b, -, hb⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp huniv
  exact ⟨b, hb⟩

/-! ## Indicator idempotents -/

open scoped Classical in
/-- The indicator idempotent of `Z ⊆ ι`: `1` on `Z`, `0` off it. -/
noncomputable def ind (R : ι → Type*) [∀ i, CommRing (R i)] (Z : Set ι) : ∀ i, R i :=
  fun i => if i ∈ Z then 1 else 0

open scoped Classical in
theorem ind_add_ind_compl (Z : Set ι) : ind R Z + ind R Zᶜ = 1 := by
  funext i
  by_cases h : i ∈ Z <;> simp [ind, h]

open scoped Classical in
theorem ind_apply_eq_zero {Z : Set ι} {i : ι} (h : i ∉ Z) : ind R Z i = 0 := by
  simp [ind, h]

open scoped Classical in
/-- If `a` vanishes on `Z`, then `a * ind R Z = 0`. -/
theorem mul_ind_eq_zero {a : ∀ i, R i} {Z : Set ι} (h : ∀ i ∈ Z, a i = 0) :
    ind R Z * a = 0 := by
  funext i
  by_cases hi : i ∈ Z
  · simp [ind, hi, h i hi]
  · simp [ind, hi]

/-- **The key escape lemma.**  If a prime `Q` contains the nil-germ of `𝒰`, then the indicator
idempotent of any `Z ∈ 𝒰` lies *outside* `Q`: its complementary idempotent `ind R Zᶜ` vanishes
on `Z ∈ 𝒰`, hence lies in `nilGerm 𝒰 ≤ Q`, and the two sum to `1`. -/
theorem ind_notMem_of_nilGerm_le {𝒰 : Ultrafilter ι} {Q : Ideal (∀ i, R i)} (hQ : Q.IsPrime)
    (hle : nilGerm (R := R) 𝒰 ≤ Q) {Z : Set ι} (hZ : Z ∈ 𝒰) : ind R Z ∉ Q := by
  classical
  intro hmem
  have hcompl : ind R Zᶜ ∈ nilGerm (R := R) 𝒰 := by
    refine mem_nilGerm.mpr (Filter.mem_of_superset hZ ?_)
    intro i hi
    exact ind_apply_eq_zero (by simpa using hi)
  have hone : (1 : ∀ i, R i) ∈ Q := by
    rw [← ind_add_ind_compl (R := R) Z]
    exact Q.add_mem hmem (hle hcompl)
  exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr hone)

/-- **The nil-germ dies in every localization at a prime above it.** -/
theorem algebraMap_eq_zero_of_mem_nilGerm {𝒰 : Ultrafilter ι} (Q : Ideal (∀ i, R i))
    [hQ : Q.IsPrime] (hle : nilGerm (R := R) 𝒰 ≤ Q) {a : ∀ i, R i}
    (ha : a ∈ nilGerm (R := R) 𝒰) :
    algebraMap (∀ i, R i) (Localization.AtPrime Q) a = 0 := by
  classical
  rw [IsLocalization.map_eq_zero_iff Q.primeCompl]
  exact ⟨⟨ind R {i | a i = 0}, ind_notMem_of_nilGerm_le hQ hle (mem_nilGerm.mp ha)⟩,
    mul_ind_eq_zero fun i hi => hi⟩

/-- **The nil-germ maps to `⊥`.** -/
theorem map_nilGerm_eq_bot {𝒰 : Ultrafilter ι} (Q : Ideal (∀ i, R i)) [Q.IsPrime]
    (hle : nilGerm (R := R) 𝒰 ≤ Q) :
    Ideal.map (algebraMap (∀ i, R i) (Localization.AtPrime Q)) (nilGerm (R := R) 𝒰) = ⊥ := by
  rw [Ideal.map_eq_bot_iff_le_ker]
  intro a ha
  exact algebraMap_eq_zero_of_mem_nilGerm Q hle ha

/-- **The stalk at the nil-germ prime is a field.**  For a product of domains `nilGerm 𝒰` is
prime, and its own image in `Localization.AtPrime (nilGerm 𝒰)` — which *is* the maximal ideal —
is `⊥`. -/
theorem isField_localization_nilGerm (𝒰 : Ultrafilter ι)
    [(nilGerm (R := R) 𝒰).IsPrime] :
    IsField (Localization.AtPrime (nilGerm (R := R) 𝒰)) := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal]
  exact map_nilGerm_eq_bot _ le_rfl

/-! ## Deep elements and failure of Noetherianity -/

/-- **A `𝒰`-deep element forbids a Noetherian stalk.**  If `u ∈ Q` and `d` is, for every `n`,
congruent modulo `nilGerm 𝒰` to a multiple of `uⁿ`, then the image of `d` in
`Localization.AtPrime Q` lies in `⋂ₙ 𝔪ⁿ` (the nil-germ having died,
`algebraMap_eq_zero_of_mem_nilGerm`).  If moreover that image is nonzero, Krull's intersection
theorem (`Ideal.iInf_pow_eq_bot_of_isLocalRing`) rules out Noetherianity. -/
theorem not_isNoetherianRing_localization_of_deep {𝒰 : Ultrafilter ι} (Q : Ideal (∀ i, R i))
    [hQ : Q.IsPrime] (hle : nilGerm (R := R) 𝒰 ≤ Q) {u d : ∀ i, R i} (hu : u ∈ Q)
    (hdeep : ∀ n : ℕ, ∃ c : ∀ i, R i, d - u ^ n * c ∈ nilGerm (R := R) 𝒰)
    (hd : algebraMap (∀ i, R i) (Localization.AtPrime Q) d ≠ 0) :
    ¬ IsNoetherianRing (Localization.AtPrime Q) := by
  intro _
  set S := Localization.AtPrime Q
  have humem : algebraMap (∀ i, R i) S u ∈ IsLocalRing.maximalIdeal S := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hu
  have hmem : ∀ n : ℕ, algebraMap (∀ i, R i) S d ∈ (IsLocalRing.maximalIdeal S) ^ n := by
    intro n
    obtain ⟨c, hc⟩ := hdeep n
    have h0 : algebraMap (∀ i, R i) S (d - u ^ n * c) = 0 :=
      algebraMap_eq_zero_of_mem_nilGerm Q hle hc
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow humem n)
  apply hd
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal S)
    (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  have : algebraMap (∀ i, R i) S d ∈ ⨅ n : ℕ, (IsLocalRing.maximalIdeal S) ^ n :=
    Ideal.mem_iInf.mpr hmem
  rwa [hbot, Ideal.mem_bot] at this

end UPi

end DartLean
