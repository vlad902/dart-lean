module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Polynomial.PolynomialSubstitution
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

namespace DartLean

open Polynomial

/-! # Metaproperties of `P_155` (Armendariz)

DART records `PROP_000155` as having `METAPROP_000003` (subrings, `MP_3`), `METAPROP_000005`
(finite products, `MP_5`, via the generic `MP_5_of_MP_6` bridge), `METAPROP_000006` (arbitrary
products, `MP_6`), `METAPROP_000010` (center, `MP_10`, via the generic `MP_10_of_MP_3` bridge),
and `METAPROP_000012` (polynomial rings, `MP_12`). -/

/-- **Subrings.** A subring `S ≤ R` embeds into `R` via `S.subtype`, hence `Polynomial S` embeds
into `Polynomial R` via `Polynomial.map S.subtype` (a ring hom, coefficientwise, no commutativity
needed). Any vanishing product `f * g = 0` in `Polynomial S` maps to a vanishing product in
`Polynomial R`, so Armendariz-ness of `R` gives vanishing coefficient products in `R`; since
`S.subtype` is injective, the same coefficient products vanish in `S`. -/
@[dart_metaproperty]
theorem MP_3_P_155 : MP_3 P_155 := by
  dsimp [MP_3, P_155]
  intro R _ S hR f g hfg i j
  have hmap : (f.map S.subtype) * (g.map S.subtype) = 0 := by
    rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
  have := hR _ _ hmap i j
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at this
  apply Subring.subtype_injective
  rw [map_mul, map_zero]
  exact this

/-- **Arbitrary products.** For each index `i`, the coefficientwise-evaluation ring hom
`Polynomial.map (Pi.evalRingHom R i) : Polynomial (∀ i, R i) →+* Polynomial (R i)` sends a
vanishing product to a vanishing product, so Armendariz-ness of each factor `R i` gives, for every
`i`, `(f.coeff m) i * (g.coeff n) i = 0`. This holds for *every* index `i` simultaneously (no
finiteness needed — unlike the ring `Polynomial (∀ i, R i)` itself, which is *not* the same as
`∀ i, Polynomial (R i)` for an infinite index type, this coefficientwise argument only ever needs
one fixed pair `(m, n)` of natural-number degrees at a time, so it goes through regardless of the
size of the index type), hence `f.coeff m * g.coeff n = 0` in `∀ i, R i` by `funext`. -/
@[dart_metaproperty]
theorem MP_6_P_155 : MP_6 P_155 := by
  dsimp [MP_6, P_155]
  intro ι _ R _ hR f g hfg m n
  funext i
  have hmap : (f.map (Pi.evalRingHom R i)) * (g.map (Pi.evalRingHom R i)) = 0 := by
    rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
  have := hR i _ _ hmap m n
  rwa [Polynomial.coeff_map, Polynomial.coeff_map] at this

@[dart_metaproperty]
theorem MP_5_P_155 : MP_5 P_155 := MP_5_of_MP_6 MP_6_P_155

@[dart_metaproperty]
theorem MP_10_P_155 : MP_10 P_155 := MP_10_of_MP_3 MP_3_P_155

/-- **Polynomial rings**, following Anderson–Camillo, *Armendariz rings and Gaussian rings*,
Comm. Algebra **26** (1998), Theorem 2: if `R` is Armendariz then so is `R[X]`.

The proof embeds the "double polynomial ring" `(R[X])[T]` into `R[X]` via `T ↦ X ^ k` for `k`
large enough that no coefficient of any coefficient (of either of the two polynomials being
tested) has degree `≥ k`; this substitution is a ring hom because `X ^ k` is central in `R[X]`
(`Polynomial.commute_X_pow`, needed even for noncommutative `R`), and it recovers each individual
`R`-coefficient of each `R[X]`-coefficient as an isolated, non-overlapping "block" of the
substituted univariate polynomial's own coefficients. Applying Armendariz-ness of `R` to the two
substituted polynomials, then reading off blocks, gives the vanishing of every
`(F.coeff i).coeff a * (G.coeff j).coeff b` (the case `a ≥ k` or `b ≥ k` is trivial: that
coefficient is `0` by the choice of `k`), from which `F.coeff i * G.coeff j = 0` follows by the
(unconditional) converse direction of the Armendariz identity: a polynomial product's coefficient
is a sum of products of coefficients. -/
@[dart_metaproperty]
theorem MP_12_P_155 : MP_12 P_155 := by
  dsimp [MP_12, P_155]
  intro R _ hR F G hFG i j
  set k : ℕ := max (blockDegreeBound F) (blockDegreeBound G) with hk_def
  have hFk : ∀ m, (F.coeff m).natDegree < k :=
    fun m => lt_of_lt_of_le (lt_blockDegreeBound F m) (le_max_left _ _)
  have hGk : ∀ m, (G.coeff m).natDegree < k :=
    fun m => lt_of_lt_of_le (lt_blockDegreeBound G m) (le_max_right _ _)
  have hψFG : blockSubst k F * blockSubst k G = 0 := by
    rw [← map_mul, hFG, map_zero]
  have hcoeffprod : ∀ a b : ℕ, (F.coeff i).coeff a * (G.coeff j).coeff b = 0 := by
    intro a b
    by_cases ha : a < k
    · by_cases hb : b < k
      · have := hR (blockSubst k F) (blockSubst k G) hψFG (k * i + a) (k * j + b)
        rwa [blockSubst_coeff F hFk i a ha, blockSubst_coeff G hGk j b hb] at this
      · push Not at hb
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hGk j) hb), mul_zero]
    · push Not at ha
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hFk i) ha), zero_mul]
  refine AddMonoidAlgebra.ext <| Finsupp.ext ?_
  intro n
  rw [Polynomial.coeff_mul, Polynomial.coeff_zero]
  apply Finset.sum_eq_zero
  intro pq _
  exact hcoeffprod pq.1 pq.2

/-! ## Corners (`MP_7`, `MP_8`)

**DART-unrecorded (`METAPROP_000007` / `METAPROP_000008` have no record for `PROP_000155`).**

This is the `MP_3`-port heuristic in its purest form.  The Armendariz condition is inherited by
*any* subset of `R` closed under addition and multiplication, because it never mentions `1`: a
corner `eRe` is such a subset (its identity is `e`, not `1`, which is exactly why it is not a
subring, and exactly what the condition does not care about).  So the proof of `MP_3_P_155` above
ports verbatim once the coefficientwise inclusion `eRe ↪ R` is upgraded from a ring hom to the
plain additive-and-multiplicative map `P155.valPoly`.

**No fullness is used**, so this is the stronger `MP_7`; `MP_8` is the free specialization.  The
`e = 0` case is harmless — the zero ring is Armendariz vacuously.

**Consistency with DART's own data**: DART records `MP_1` *and* `MP_2` **false** for
`PROP_000155` (`METAPROP_000002` cites `RING_000012`), and since `MP_1 ↔ MP_2 ∧ MP_8`, a Morita
failure that is entirely on the *matrix* leg leaves `MP_8` free to hold — the same
true-corner/false-matrix split as `P_7`, `P_92`, `P_98`, `P_104`, `P_105`.  Armendariz-ness is
indeed famously not preserved by `Mₙ(-)`: Kim–Lee, *Armendariz rings and reduced rings*, J. Algebra
**223** (2000) 477–488, note that `M₂(R)` is never Armendariz for `R` nontrivial
(`(E₁₁ + E₁₂X)(E₂₂ − E₂₁X)`-style witnesses). -/

namespace P155

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- The polynomial over `R` obtained from a polynomial over the corner `eRe` by pushing every
coefficient down along `eRe ⊆ R`.  This is *not* `Polynomial.map` of a ring hom — the inclusion
`eRe → R` does not preserve `1` — but it is additive and multiplicative, which is all the
Armendariz condition ever uses. -/
noncomputable def valPoly (f : Polynomial he.Corner) : Polynomial R :=
  ∑ n ∈ f.support, Polynomial.monomial n (f.coeff n).val

@[simp] theorem coeff_valPoly (f : Polynomial he.Corner) (n : ℕ) :
    (valPoly he f).coeff n = (f.coeff n).val := by
  classical
  rw [valPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq' f.support n (fun m => (f.coeff m).val)]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]
    rfl

@[simp] theorem valPoly_zero : valPoly he (0 : Polynomial he.Corner) = 0 := by
  ext n
  rw [coeff_valPoly, Polynomial.coeff_zero, Polynomial.coeff_zero]
  rfl

/-- `valPoly` is injective (the inclusion `eRe ⊆ R` is), so it detects nonzero polynomials. -/
theorem valPoly_eq_zero {f : Polynomial he.Corner} (h : valPoly he f = 0) : f = 0 := by
  ext n
  have hn : (valPoly he f).coeff n = (0 : Polynomial R).coeff n := by rw [h]
  rw [coeff_valPoly, Polynomial.coeff_zero] at hn
  rw [Polynomial.coeff_zero]
  exact Subtype.ext hn

/-- `valPoly` is multiplicative: the convolution formula for the coefficients of a product only
uses that `eRe ⊆ R` is additive and multiplicative. -/
theorem valPoly_mul (f g : Polynomial he.Corner) :
    valPoly he (f * g) = valPoly he f * valPoly he g := by
  ext n
  rw [coeff_valPoly, Polynomial.coeff_mul, Polynomial.coeff_mul,
    show (∑ x ∈ Finset.antidiagonal n, f.coeff x.1 * g.coeff x.2 : he.Corner).val
      = Corner.valAddHom he (∑ x ∈ Finset.antidiagonal n, f.coeff x.1 * g.coeff x.2) from rfl,
    map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [coeff_valPoly, coeff_valPoly]; rfl

end P155

/-- **`MP_7` for `PROP_000155` (Armendariz)** — DART-unrecorded.  Every corner
`eRe` of an Armendariz ring is Armendariz, with no fullness hypothesis. -/
@[dart_metaproperty]
theorem MP_7_P_155 : MP_7 P_155 := by
  dsimp [MP_7, P_155, RingProperty.left]
  intro R _ e he hR f g hfg i j
  have hmap : P155.valPoly he f * P155.valPoly he g = 0 := by
    rw [← P155.valPoly_mul, hfg, P155.valPoly_zero]
  have := hR _ _ hmap i j
  rw [P155.coeff_valPoly, P155.coeff_valPoly] at this
  exact Subtype.ext this

/-- **`MP_8` for `PROP_000155` (Armendariz)** — DART-unrecorded.  Free
specialization of the fullness-free `MP_7_P_155`. -/
@[dart_metaproperty]
theorem MP_8_P_155 : MP_8 P_155 := MP_8_of_MP_7 MP_7_P_155

/-! ### Localizations (`MP_9`) -/

/-- **`MP_9` for `PROP_000155` (Armendariz)** — DART-unrecorded (`METAPROP_000009` has no record
for `PROP_000155`).

**Pure denominator clearing.**  Given `f g ∈ (S⁻¹R)[X]` with `f g = 0`, clear denominators with
Mathlib's `IsLocalization.integerNormalization`: there are `F G ∈ R[X]` and `b, c ∈ S` with
`F.map (algebraMap) = b • f` and `G.map (algebraMap) = c • g`.  Then `(F G).map (algebraMap) = 0`,
so every coefficient of `F G` is killed by some element of `S`; taking the product `d` over the
(finite) support gives a single `d ∈ S` with `C d * F * G = 0` **in `R[X]`**.  Armendariz for `R`
applied to the pair `(C d * F, G)` yields `d · Fᵢ · Gⱼ = 0`, and pushing that down and cancelling
the units `d`, `b`, `c` of `S⁻¹R` gives `fᵢ gⱼ = 0`.

Kim–Lee,
*Armendariz rings and reduced rings*, J. Algebra **223** (2000) 477–488; Rege–Chhawchharia,
Proc. Japan Acad. **73** (1997) 14–17. -/
@[dart_metaproperty]
theorem MP_9_P_155 : MP_9 P_155 := by
  classical
  dsimp [MP_9, P_155, RingProperty.left]
  intro R _ S _ h f g hfg i j
  obtain ⟨b, hbS, hb⟩ := IsLocalization.integerNormalization_spec (S := Localization S) S f
  obtain ⟨c, hcS, hc⟩ := IsLocalization.integerNormalization_spec (S := Localization S) S g
  set F := IsLocalization.integerNormalization (S := Localization S) S f with hF
  set G := IsLocalization.integerNormalization (S := Localization S) S g with hG
  -- the product dies after mapping down
  have hFG : (F * G).map (algebraMap R (Localization S)) = 0 := by
    rw [Polynomial.map_mul, hb, hc, smul_mul_smul_comm, hfg, smul_zero]
  have hker : ∀ k, ∃ m : S, (m : R) * (F * G).coeff k = 0 := by
    intro k
    refine (IsLocalization.map_eq_zero_iff (M := S) (S := Localization S) _).mp ?_
    have hk : ((F * G).map (algebraMap R (Localization S))).coeff k = 0 := by
      rw [hFG]; simp
    rwa [Polynomial.coeff_map] at hk
  choose m hm using hker
  -- one element of `S` kills every coefficient
  set d : R := ∏ k ∈ (F * G).support, (m k : R) with hd
  have hdS : d ∈ S := Submonoid.prod_mem _ fun k _ ↦ (m k).property
  have hdkill : ∀ k, d * (F * G).coeff k = 0 := by
    intro k
    by_cases hk : k ∈ (F * G).support
    · rw [hd, ← Finset.prod_erase_mul _ _ hk, mul_assoc, hm k, mul_zero]
    · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
  have hzero : (Polynomial.C d * F) * G = 0 := by
    rw [mul_assoc]
    ext k
    simpa using hdkill k
  have harm := h (Polynomial.C d * F) G hzero i j
  rw [Polynomial.coeff_C_mul] at harm
  -- push down and cancel the units
  have hFi : algebraMap R (Localization S) (F.coeff i)
      = algebraMap R (Localization S) b * f.coeff i := by
    have := congrArg (fun p ↦ p.coeff i) hb
    simpa [Polynomial.coeff_map, Algebra.smul_def] using this
  have hGj : algebraMap R (Localization S) (G.coeff j)
      = algebraMap R (Localization S) c * g.coeff j := by
    have := congrArg (fun p ↦ p.coeff j) hc
    simpa [Polynomial.coeff_map, Algebra.smul_def] using this
  have hmapped : algebraMap R (Localization S) (d * b * c) * (f.coeff i * g.coeff j) = 0 := by
    have := congrArg (algebraMap R (Localization S)) harm
    rw [map_zero, map_mul, map_mul, hFi, hGj] at this
    rw [map_mul, map_mul]
    linear_combination this
  have hunit : IsUnit (algebraMap R (Localization S) (d * b * c)) :=
    IsLocalization.map_units (Localization S) ⟨d * b * c, S.mul_mem (S.mul_mem hdS hbS) hcS⟩
  exact (hunit.mul_right_eq_zero).mp hmapped

/-! ## Power series rings (`MP_14`) — **REFUTED, formalized**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000155`).
**`MP_14 P_155` is false.**  Formalized as `not_MP_14_P_155` in
`DartLean/Slop/RingProperties/P_155/MetaRefutations.lean`, with the witness `KLLRing` in
`DartLean/Slop/Rings/R_100088/Def.lean` (there `q = p(-X)` is used instead of `p(X²)`).

**The question** was exactly: *is `R⟦X⟧` Armendariz whenever `R` is?*  This is **not** the
much better-studied question "is `R` power-serieswise Armendariz?" — the literature on power
series and the Armendariz condition is almost entirely about the latter (T.-K. Lee and Y. Zhou,
*A unified approach to the Armendariz property of polynomial rings and power series rings*,
Colloq. Math. **113** (2008) 151–168, Cor. 7: `R` is Armendariz of power series type iff `R⟦X⟧`
is; in their `I`-Armendariz framework, Def. 1/2 + Thm. 5, plain Armendariz is `0`-Armendariz and
Thm. 5 for `I = 0` is only the *polynomial* statement `R[x]` — their machinery says nothing about
plain Armendariz for `R⟦X⟧`).  So `MP_14` is true on the strictly smaller power-serieswise class
(in particular for all reduced `R`), and false in general, as follows.

**Witness.**  `R = F[a₀, a₁, a₂, …] ⧸ (𝔞³ + J)`, with `F` a field of characteristic `≠ 2`,
`𝔞 = (a₀, a₁, …)`, and `J = (dₙ : n ≥ 0)` where `dₙ = Σ_{i+j=n} aᵢaⱼ`.  This is the *commutative*
ring of N. K. Kim, K. H. Lee and Y. Lee, *Power series rings satisfying a zero divisor property*,
Comm. Algebra **34** (2006) 2205–2218, **Example 2.4** (the commuting-variable version of their
Example 2.1(2), after Hamann–Swan), where it is stated to be Armendariz but not
power-serieswise Armendariz.

Grade by `deg aᵢ = 1`: `R = F ⊕ V₁ ⊕ V₂` with `V₁ = ⟨aᵢ⟩`, `V₂ = Sym²V₁ ⧸ W`, `W = ⟨dₙ⟩`, and
`𝔞³ = 0`.  Writing a quadratic element as a symmetric matrix `ξ = Σ_{i,j} C_{ij} aᵢaⱼ`, one has
`ξ = 0` in `V₂` **iff** `C_{ij}` depends only on `i + j`.  Hence `a₀² = 0` and `a₀a₁ = d₁/2 = 0`,
while `a₁² ≠ 0` and `a₀a₂ = -a₁²/2 ≠ 0` (the `i+j = 2` antidiagonal is `{a₀a₂, a₁², a₂a₀}` and
`C₀₂ = 0` would force `C₁₁ = 0`).

**The refutation.**  Put `p = Σᵢ aᵢ Xⁱ` and `q = p(X²) = Σᵢ aᵢ X²ⁱ` in `R⟦X⟧`.  Then
`p² = Σₙ dₙ Xⁿ = 0` and `q² = Σₙ dₙ X²ⁿ = 0`, while
`pq = Σₙ (Σ_{i+2j=n} aᵢaⱼ) Xⁿ` has `X²`-coefficient `a₂a₀ + a₀a₁ = a₀a₂ ≠ 0`
(the `X⁰` and `X¹` coefficients `a₀²` and `a₁a₀` do vanish).  So in `R⟦X⟧[y]`,
`(p + qy)(p - qy) = p² - q²y² = 0` (commutativity kills the `y`-term) yet the coefficient product
`p·(-q) = -pq ≠ 0`: **`R⟦X⟧` is not Armendariz**.  `q = p(X²)` is the whole trick — the
substitution `X ↦ X²` is a ring endomorphism of `R⟦X⟧`, so it manufactures a *second*,
non-proportional square-zero element out of the single one `p` that non-power-serieswise-
Armendarizness supplies.  Note `p` is genuinely a power series: no polynomial pair `(p, q)` can
do this, since `R[X]` *is* Armendariz (`MP_12_P_155`).

**`R` really is Armendariz** (verified here, not merely quoted, since Kim–Lee–Lee assert it
without proof).  Let `f = Σ fₖ yᵏ`, `g = Σ g_l y^l ∈ R[y]` with `f g = 0`, and split
`fₖ = αₖ + uₖ + wₖ`, `g_l = β_l + v_l + z_l` along `F ⊕ V₁ ⊕ V₂`.  The degree-`0` part of `f g`
says `A·B = 0` in `F[y]` for `A = Σ αₖ yᵏ`, `B = Σ β_l y^l`, so `A = 0` or `B = 0`.  If `A ≠ 0`
then the degree-`1` and degree-`2` parts give `A·v = 0` and `A·z = 0`, i.e. `g = 0`; symmetrically
if `B ≠ 0`.  So assume `A = B = 0`; then `fₖ g_l = uₖ v_l` and the hypothesis is
`Σ_{k+l=m} uₖv_l = 0` in `V₂` for every `m`.  Set `Λᵢ(y) = Σₖ λ_{ki} yᵏ`, `M_j(y) = Σ_l μ_{lj}y^l`
for `uₖ = Σ λ_{ki}aᵢ`, `v_l = Σ μ_{lj}aⱼ`; by the matrix criterion the hypothesis is exactly that
`B(i,j) := ΛᵢM_j + ΛⱼMᵢ ∈ F[y]` depends only on `i + j`, and the goal is the same statement for
each fixed `(k, l)`.  Let `N` be the largest index in the joint support of `(Λ, M)`.  If `N ≥ 1`,
comparing `B(N,N) = 2Λ_N M_N` with `B(N+1, N-1) = 0` gives `Λ_N M_N = 0`, so exactly one of
`Λ_N, M_N` vanishes; say `Λ_N = 0 ≠ M_N`.  Then for `j ≥ 1`, `B(N, j) = Λ_j M_N` must equal
`B(N+1, j-1) = 0`, so `Λ_j = 0` for all `j ≥ 1`; and then `B(0, n) = Λ₀Mₙ = B(1, n-1) = 0` forces
`Mₙ = 0` for `n ≥ 2`.  Hence every `uₖ ∈ ⟨a₀⟩` and every `v_l ∈ ⟨a₀, a₁⟩`, so
`uₖv_l ∈ ⟨a₀², a₀a₁⟩ = 0`.  The mirror case and `N = 0` are identical.  (A random search over
`3`-term `y`-polynomials with coefficients in `⟨a₀,…,a₆⟩` found no violation either.)

**Formalization.**  `KLLRing` avoids the `MvPolynomial` quotient: it is `ℚ ⊕ V₁ ⊕ V₂` with the
product given by an explicit symmetric pairing `V₁ × V₁ → V₂` whose kernel encodes the `dₙ`.

**Reusable rule** (worth carrying to other `MP_14` cells about *polynomial identities in a second
variable*): over a **commutative** `R`, `R⟦X⟧` fails Armendariz as soon as it contains `p, q` with
`p² = q² = 0` and `pq ≠ 0`, via `(p + qy)(p - qy) = 0`; and the endomorphism `X ↦ Xᵏ` of `R⟦X⟧`
turns one square-zero power series into an infinite supply of them.  Any property whose failure is
detected by such a pair is therefore `MP_14`-false on any `R` that is not power-serieswise
Armendariz for a *squaring* reason. -/

/-- **`MP_11` ("is local") is TRUE for `P_155` (Armendariz).** DaRT-unrecorded. If `f g = 0` in
`R[X]` then the images satisfy `f g = 0` in every `R_𝔪[X]`, so each `aᵢ bⱼ` vanishes in every `R_𝔪`,
hence in `R` (`eq_zero_of_localization_atPrime_maximal`). -/
@[dart_metaproperty]
theorem MP_11_P_155 : MP_11 P_155 := by
  intro R _ _ H f g hfg i j
  refine eq_zero_of_localization_atPrime_maximal fun 𝔪 h𝔪 => ?_
  have h := @H 𝔪 h𝔪.isPrime (f.map (algebraMap R _)) (g.map (algebraMap R _))
    (by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]) i j
  simpa [Polynomial.coeff_map] using h

end DartLean
