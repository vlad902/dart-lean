module

public import DartLean.Slop.TauCetiBridge.SkewPolynomialTwist
public import DartLean.Attributes
public import DartLean.Slop.Rings.R_73.CyclotomicResidue

@[expose] public section

namespace DartLean

open Polynomial Multiplicative

/-! # DART `RING_000073`: Bergman's right-but-not-left primitive ring

Source: G. M. Bergman, *A ring primitive on the right but not on the left*, Proc. Amer. Math.
Soc. **15** (1964) 473–475 (DART's `CITE_000082`), as transcribed on DART's expanded-details
page for `RING_000073`.

The construction:

* `D = ℚ(X)` and `α : D → D` the field endomorphism `r(X) ↦ r(X²)`;
* `A = D[Y; α]`, the skew polynomial ring with `Y·d = α(d)·Y`;
* for each odd `n > 0`, `ν_n` is the `Φ_n`-adic valuation of `ℚ(X)` (`Φ_n` = the `n`-th
  cyclotomic polynomial), extended to `A` by `ν_n(Σ dᵢYⁱ) = minᵢ ν_n(dᵢ)`;
* `V` is an **infinite** set of these valuations, `V = {ν_n : n ∈ S}` for an infinite set `S` of
  odd numbers, and `B = {a ∈ A : ∀ v ∈ V, v(a) ≥ 0}`.

DART's details page leaves `V` free ("Let `V` be an infinite set of valuations of this type …"),
so `RING_000073` is a **family**, and `R_73.Param` carries `S`.  The page's finiteness condition
holds for every such `V` (a nonzero rational function has finitely many irreducible factors), as
does Bergman's second condition (for each `v ∈ V` some `x_v` is `V`-integral with `v(x_v) > 0`:
take `x_{ν_n} = Φ_n(X)`), so neither is a field of `R_73.Param`.

## What is formalized here

`ν_n(r) ≥ 0` is *by definition* "`r` lies in the valuation subring `ℚ[X]_{(Φ_n)}`", i.e.
`r = p/q` with `Φ_n ∤ q`; so `bergmanO` below is literally `⋂_{v ∈ V} 𝒪_v`, with no valuation
API needed, and `R_73Sub = {a ∈ A : every coefficient lies in bergmanO}` is literally Bergman's
`B`.

The one nontrivial input is **Bergman's footnote 1** (p. 474), `ν_n ∘ α = ν_n` for odd `n`,
without which `B` is not closed under multiplication.  It is proved in
`DartLean/Slop/Rings/R_73/CyclotomicExpand.lean` (`cyclotomic_dvd_expand_two_iff`), in the divisibility
form `Φ_n ∣ q(X²) ↔ Φ_n ∣ q`, by an elementary argument: `Φ_n(X²) = Φ_{2n}(X)Φ_n(X)`, so
`X ↦ X²` descends to an endomorphism of the *field* `ℚ[X]/(Φ_n)`, which is therefore injective.
So the definition below is faithful, with no stand-in.
-/

/-! ### `α : ℚ(X) → ℚ(X)`, `r(X) ↦ r(X²)` -/

/-- Bergman's `α : ℚ(X) → ℚ(X)`, `r(X) ↦ r(X²)`: the unique extension of `Polynomial.expand ℚ 2`
to the field of fractions.  It is a field endomorphism, and **not** surjective. -/
noncomputable def alphaRat : RatFunc ℚ →+* RatFunc ℚ :=
  IsFractionRing.lift (A := ℚ[X]) (K := RatFunc ℚ) (L := RatFunc ℚ)
    (g := (algebraMap ℚ[X] (RatFunc ℚ)).comp DartLean.expandTwo)
    (by
      rw [RingHom.coe_comp]
      exact (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp DartLean.expandTwo_injective)

@[simp] theorem alphaRat_algebraMap (q : ℚ[X]) :
    alphaRat (algebraMap ℚ[X] (RatFunc ℚ) q)
      = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.expand ℚ 2 q) :=
  IsFractionRing.lift_algebraMap _ q

/-! ### `𝒪 = ⋂_{n ∈ S} ℚ[X]_{(Φ_n)}`, the coefficient ring -/

/-- DaRT's free parameter for `RING_000073`: the infinite set `S` of odd indices with
`V = {ν_n : n ∈ S}`. -/
structure R_73.Param where
  /-- The indices `n` of the valuations `ν_n ∈ V`. -/
  S : Set ℕ
  /-- Every `ν_n ∈ V` is induced by an odd cyclotomic polynomial. -/
  odd : ∀ n ∈ S, Odd n
  /-- `V` is infinite. -/
  infinite : S.Infinite

/-- Vacuity guard: `S` = all odd numbers. -/
instance R_73.Param.nonempty : Nonempty R_73.Param :=
  ⟨⟨Set.range fun m : ℕ => 2 * m + 1, by rintro _ ⟨m, rfl⟩; exact ⟨m, rfl⟩,
    Set.infinite_range_of_injective fun a b h => by simpa using h⟩⟩

namespace R_73.Param

variable (prm : R_73.Param)

theorem pos {n : ℕ} (hn : n ∈ prm.S) : 0 < n := (prm.odd n hn).pos

/-- Some index in `S`. -/
noncomputable def n₀ : ℕ := prm.infinite.nonempty.some

theorem n₀_mem : prm.n₀ ∈ prm.S := prm.infinite.nonempty.some_mem

/-- Some index in `S` other than `1`. -/
noncomputable def n₁ : ℕ := (prm.infinite.sdiff (Set.finite_singleton 1)).nonempty.some

theorem n₁_mem : prm.n₁ ∈ prm.S :=
  (prm.infinite.sdiff (Set.finite_singleton 1)).nonempty.some_mem.1

theorem n₁_ne_one : prm.n₁ ≠ 1 :=
  (prm.infinite.sdiff (Set.finite_singleton 1)).nonempty.some_mem.2

end R_73.Param

variable (prm : R_73.Param)

/-- `Φ_n` is not a unit, for `0 < n`. -/
theorem not_cyclotomic_dvd_one {n : ℕ} (hpos : 0 < n) : ¬ cyclotomic n ℚ ∣ 1 := fun hd =>
  (cyclotomic.irreducible_rat hpos).not_isUnit (isUnit_of_dvd_one hd)

theorem cyclotomic_prime_rat {n : ℕ} (hpos : 0 < n) : Prime (cyclotomic n ℚ) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (cyclotomic.irreducible_rat hpos)

/-- **Bergman's coefficient ring** `𝒪 = ⋂_{v ∈ V} 𝒪_v`, `V = {ν_n : n ∈ S}`: the rational
functions `r` with `ν_n(r) ≥ 0` for every `n ∈ S`, i.e. writable as `p/q` with `Φ_n ∤ q`. -/
def bergmanO : Subring (RatFunc ℚ) where
  carrier := {r | ∀ n ∈ prm.S, ∃ p q : ℚ[X], ¬ cyclotomic n ℚ ∣ q ∧
    r * algebraMap ℚ[X] (RatFunc ℚ) q = algebraMap ℚ[X] (RatFunc ℚ) p}
  zero_mem' := fun n hn => ⟨0, 1, not_cyclotomic_dvd_one (prm.pos hn), by simp⟩
  one_mem' := fun n hn => ⟨1, 1, not_cyclotomic_dvd_one (prm.pos hn), by simp⟩
  add_mem' := by
    rintro x y hx hy n hnS
    have hn := prm.pos hnS
    obtain ⟨a, b, hb, hxb⟩ := hx n hnS
    obtain ⟨c, d, hd, hyd⟩ := hy n hnS
    refine ⟨a * d + c * b, b * d, fun h => ((cyclotomic_prime_rat hn).2.2 _ _ h).elim hb hd, ?_⟩
    push_cast [map_mul, map_add]
    linear_combination (algebraMap ℚ[X] (RatFunc ℚ) d) * hxb +
      (algebraMap ℚ[X] (RatFunc ℚ) b) * hyd
  neg_mem' := by
    rintro x hx n hnS
    obtain ⟨a, b, hb, hxb⟩ := hx n hnS
    exact ⟨-a, b, hb, by rw [map_neg, ← hxb]; ring⟩
  mul_mem' := by
    rintro x y hx hy n hnS
    have hn := prm.pos hnS
    obtain ⟨a, b, hb, hxb⟩ := hx n hnS
    obtain ⟨c, d, hd, hyd⟩ := hy n hnS
    refine ⟨a * c, b * d, fun h => ((cyclotomic_prime_rat hn).2.2 _ _ h).elim hb hd, ?_⟩
    push_cast [map_mul]
    linear_combination (y * algebraMap ℚ[X] (RatFunc ℚ) d) * hxb +
      (algebraMap ℚ[X] (RatFunc ℚ) a) * hyd

variable {prm}

theorem mem_bergmanO {r : RatFunc ℚ} :
    r ∈ bergmanO prm ↔ ∀ n ∈ prm.S, ∃ p q : ℚ[X], ¬ cyclotomic n ℚ ∣ q ∧
      r * algebraMap ℚ[X] (RatFunc ℚ) q = algebraMap ℚ[X] (RatFunc ℚ) p := Iff.rfl

/-- **Bergman's footnote 1**, in the form needed: `𝒪` is stable under `α`.  This is what makes
`B` a subring; without it `mul_mem'` below is false as stated. -/
theorem alphaRat_mem_bergmanO {r : RatFunc ℚ} (hr : r ∈ bergmanO prm) :
    alphaRat r ∈ bergmanO prm := by
  intro n hnS
  obtain ⟨p, q, hq, hrq⟩ := hr n hnS
  refine ⟨Polynomial.expand ℚ 2 p, Polynomial.expand ℚ 2 q,
    not_cyclotomic_dvd_expand_two (prm.odd n hnS) (prm.pos hnS) hq, ?_⟩
  rw [← alphaRat_algebraMap, ← alphaRat_algebraMap, ← map_mul, hrq]

theorem alphaRat_iterate_mem_bergmanO (k : ℕ) {r : RatFunc ℚ} (hr : r ∈ bergmanO prm) :
    (⇑alphaRat)^[k] r ∈ bergmanO prm := by
  induction k with
  | zero => simpa using hr
  | succ k ih => rw [Function.iterate_succ_apply']; exact alphaRat_mem_bergmanO ih

/-! ### `A = ℚ(X)[Y; α]` -/

/-- The action of `Multiplicative ℕ` on `ℚ(X)` by powers of `α`, as Mathlib's `SkewPolynomial`
requires.  `α` is only an endomorphism, so this cannot be routed through `RingAut`. -/
noncomputable instance ratFuncAlphaAction : MulSemiringAction (Multiplicative ℕ) (RatFunc ℚ) :=
  alphaRat.powersMulSemiringAction

theorem smul_ratFunc_def (m : Multiplicative ℕ) (r : RatFunc ℚ) :
    m • r = (⇑alphaRat)^[m.toAdd] r := by
  simpa using RingHom.powersMulSemiringAction_smul alphaRat m.toAdd r

/-- `A = ℚ(X)[Y; α]`, Bergman's ambient skew polynomial ring: `Y · d = α(d) · Y`. -/
noncomputable abbrev BergmanA : Type := SkewPolynomial (RatFunc ℚ)

/-! ### `B`, the intersection of the valuation subrings of `A` -/

variable (prm)

/-- **Bergman's `B`**: the elements of `A = ℚ(X)[Y; α]` all of whose coefficients lie in
`𝒪 = ⋂_{v ∈ V} 𝒪_v`, i.e. `{a ∈ A : ∀ v ∈ V, v(a) ≥ 0}` — recall `v(Σ dᵢYⁱ) = minᵢ v(dᵢ)`. -/
noncomputable def R_73Sub : Subring BergmanA where
  carrier := {a | ∀ i : ℕ, a.coeff i ∈ bergmanO prm}
  zero_mem' := by intro i; simp
  one_mem' := by
    intro i
    rw [SkewPolynomial.coeff_one]
    split_ifs
    · exact (bergmanO prm).one_mem
    · exact (bergmanO prm).zero_mem
  add_mem' {a b} ha hb := by
    intro i
    rw [SkewPolynomial.coeff_add]
    exact (bergmanO prm).add_mem (ha i) (hb i)
  neg_mem' {a} ha := by
    intro i
    rw [SkewPolynomial.coeff_neg]
    exact (bergmanO prm).neg_mem (ha i)
  mul_mem' {a b} ha hb := by
    classical
    intro i
    have hcoe : ∀ (c : BergmanA) (g : Multiplicative ℕ),
        SkewMonoidAlgebra.coeff c g = SkewPolynomial.coeff c g.toAdd := fun _ _ => rfl
    change SkewMonoidAlgebra.coeff (a * b) (ofAdd i) ∈ bergmanO prm
    rw [SkewMonoidAlgebra.coeff_mul]
    refine AddSubmonoidClass.finsuppSum_mem _ _ _ fun g₁ _ => ?_
    refine AddSubmonoidClass.finsuppSum_mem _ _ _ fun g₂ _ => ?_
    split_ifs
    · rw [hcoe, hcoe, smul_ratFunc_def]
      exact (bergmanO prm).mul_mem (ha _) (alphaRat_iterate_mem_bergmanO _ (hb _))
    · exact (bergmanO prm).zero_mem

theorem mem_R_73Sub {a : BergmanA} : a ∈ R_73Sub prm ↔ ∀ i : ℕ, a.coeff i ∈ bergmanO prm :=
  Iff.rfl

/-- DART `RING_000073`, **Bergman's right-but-not-left primitive ring**. -/
@[implicit_reducible]
noncomputable def R_73 := ↥(R_73Sub prm)

noncomputable instance : Ring (R_73 prm) := inferInstanceAs (Ring ↥(R_73Sub prm))

instance : Nontrivial (R_73 prm) := inferInstanceAs (Nontrivial ↥(R_73Sub prm))

/-! ### `PROP_000008`: `B` is a **domain**

`A = ℚ(X)[Y; α]` is a domain because `ℚ(X)` is and `α` is injective (Bergman, p. 473, 2nd
paragraph, citing Ore 1933); `B` is a subring of it. -/

theorem alphaRat_injective : Function.Injective alphaRat := alphaRat.injective

theorem phi_eq_alphaRat :
    (SkewPolynomial.φ : RatFunc ℚ →+* RatFunc ℚ) = alphaRat := by
  ext r
  change (⇑alphaRat)^[(ofAdd 1 : Multiplicative ℕ).toAdd] r = alphaRat r
  rfl

noncomputable instance : IsDomain BergmanA :=
  SkewPolynomial.isDomain_of_injective (R := RatFunc ℚ) (by rw [phi_eq_alphaRat]; exact alphaRat_injective)

noncomputable instance : IsDomain (R_73 prm) := inferInstanceAs (IsDomain ↥(R_73Sub prm))

variable {prm}

/-! ### Non-degeneracy: `𝒪` and `B` are proper

A check that the definitions above really are the valuation-intersection ones and have not
collapsed: for `n ∈ S`, `1/Φ_n` has `ν_n = -1 < 0`, so it is outside `𝒪`, and the corresponding
constant is outside `B`. -/

theorem inv_cyclotomic_notMem_bergmanO {n : ℕ} (hnS : n ∈ prm.S) :
    (algebraMap ℚ[X] (RatFunc ℚ) (cyclotomic n ℚ))⁻¹ ∉ bergmanO prm := by
  intro h
  obtain ⟨p, q, hq, hpq⟩ := h n hnS
  have hne : algebraMap ℚ[X] (RatFunc ℚ) (cyclotomic n ℚ) ≠ 0 := fun hz =>
    (cyclotomic.monic n ℚ).ne_zero
      ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (by rw [hz, map_zero]))
  refine hq ⟨p, (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) ?_⟩
  have h2 : algebraMap ℚ[X] (RatFunc ℚ) (cyclotomic n ℚ) *
      ((algebraMap ℚ[X] (RatFunc ℚ) (cyclotomic n ℚ))⁻¹ * algebraMap ℚ[X] (RatFunc ℚ) q)
      = algebraMap ℚ[X] (RatFunc ℚ) (cyclotomic n ℚ) * algebraMap ℚ[X] (RatFunc ℚ) p :=
    congrArg _ hpq
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h2
  rw [h2, map_mul]

theorem R_73Sub_ne_top : R_73Sub prm ≠ ⊤ := by
  intro htop
  have hmem : (SkewPolynomial.C ((algebraMap ℚ[X] (RatFunc ℚ) (cyclotomic prm.n₀ ℚ))⁻¹) :
      BergmanA) ∈ R_73Sub prm := htop ▸ Subring.mem_top _
  have h0 := hmem 0
  rw [SkewPolynomial.coeff_C_zero] at h0
  exact inv_cyclotomic_notMem_bergmanO prm.n₀_mem h0

/-! ### `X` and `Y` lie in `B`

Bergman's Proposition 1 ("any subring of `A` containing `X` and `Y` is right primitive") applies
to `B` because both generators are in it: `X` is a polynomial, so `ν_n(X) ≥ 0` for every `n`. -/

theorem polynomial_mem_bergmanO (p : ℚ[X]) : algebraMap ℚ[X] (RatFunc ℚ) p ∈ bergmanO prm :=
  fun _ hn => ⟨p, 1, not_cyclotomic_dvd_one (prm.pos hn), by simp⟩

/-- The element `X ∈ ℚ(X) ⊆ A` lies in `B`. -/
theorem C_X_mem_R_73Sub :
    (SkewPolynomial.C (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X) : BergmanA) ∈ R_73Sub prm := by
  intro i
  rw [SkewPolynomial.coeff_C]
  split_ifs
  · exact polynomial_mem_bergmanO _
  · exact (bergmanO prm).zero_mem

/-- The variable `Y` lies in `B`. -/
theorem Y_mem_R_73Sub : (SkewPolynomial.X : BergmanA) ∈ R_73Sub prm := by
  intro i
  rw [SkewPolynomial.coeff_X]
  split_ifs
  · exact (bergmanO prm).one_mem
  · exact (bergmanO prm).zero_mem

attribute [dart_ring] R_73

end DartLean
