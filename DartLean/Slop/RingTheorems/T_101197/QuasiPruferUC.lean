module

public import DartLean.Slop.Valuation.NormalGoldmanGlobal
public import DartLean.Slop.Dimension.CatenaryChainBound

@[expose] public section

/-! # Almost maximal N-1 Goldman domains have Prüfer integral closure

For an almost maximal domain `R` whose integral closure `R'` (in `FractionRing R`) is a finite
`R`-module and which has a Goldman element `v`:
* `R'` is again an almost maximal domain (`NormalGoldman.isLinearlyCompact_integralClosure_quotient`:
  `R' ⧸ I` is a finitely generated module over the linearly compact ring `R ⧸ (I ∩ R)`),
* `R'` is Goldman with the same `v` (`NormalGoldman.dvd_pow_integralClosure`),
* so `R'` is arithmetical, i.e. Prüfer (`NormalGoldman.distrib_integralClosure`): `R` is
  quasi-Prüfer.

In a catenary domain every prime has finite height (`NormalGoldman.height_ne_top_of_isCatenaryOrder`).

## Failed route: quasi-Prüfer does not give universal catenarity

These lemmas were steps 1–2 of an attempted proof that an almost maximal N-1 Goldman catenary
domain is universally catenary. Step 3 was "a catenary quasi-Prüfer domain with finitely many
maximal ideals and finite heights is universally catenary", read from P. Sahandi, *Universally
catenarian integral domains, strong S-domains and semistar operations*, Comm. Algebra 38 (2010)
673–683, Thm 4.3 (6) ⟹ (1) with `⋆ = d`. That statement is **false**, so step 3 was removed and the
rule is open.

Counterexample. Let `K = k(s,t)`, `V₁` the DVR `K ∩ k⟦z⟧` (`s ↦ z`, `t ↦ z·g(z)`, `g` transcendental
over `k(z)`) and `V₂` the rank-2 `(ord_s, ord_t)` valuation ring. Both have residue field `k` and
they are independent. `T = V₁ ∩ V₂` is Bézout with maximal ideals `M₁` (height 1) and `M₂` (height
2), and `Spec T = {0, M₁, p₂, M₂}`. Let `J = M₁ ∩ M₂`, so `T ⧸ J ≅ k × k`, and let `R` be the
preimage of the diagonal `k`.
* Take `u ≡ (1, 0) mod J`. Then `T = R + R u` and `u² − u ∈ J`, so `R' = T` is Prüfer and finite
  over `R`.
* `Spec R = {0, p₂ ∩ R, J}` is a chain, so `R` is local, 2-dimensional and catenary.
* `R[x]` is not catenary. Let `P = ker (R[x] → T, x ↦ u)` and let `Q₁` be the preimage of `M₁`.
  Then `0 ⋖ P ⋖ Q₁` is saturated, but `0 ⊂ (p₂ ∩ R)[x] ⊂ J[x] ⊂ Q₁` is longer.

The missing hypothesis is that primes of `R'` over the same prime of `R` have equal heights
(A. Bouvier, D. E. Dobbs, M. Fontana, *Universally catenarian integral domains*, Adv. Math. 72
(1988) 211–238, Thm 6.1). Here `M₁` and `M₂` both lie over `J`, with heights 1 and 2. This `R` is
not almost maximal (`R ⧸ (p₂ ∩ R) ≅ k[t]_(t)`), so a proof of the rule must use almost maximality
beyond quasi-Prüfer. A refutation would need the same gluing with `V₂` maximal of rank 2 and `V₁`
almost maximal of rank 1.
-/

namespace DartLean

namespace NormalGoldman

universe u v

/-- `Mⁿ` is linearly compact if `M` is. -/
theorem IsLinearlyCompact.pi_fin {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]
    (h : IsLinearlyCompact A M) : ∀ n : ℕ, IsLinearlyCompact A (Fin n → M)
  | 0 => IsLinearlyCompact.of_subsingleton
  | n + 1 => by
    have e : (M × (Fin n → M)) ≃ₗ[A] (Fin (n + 1) → M) := Fin.consLinearEquiv A (fun _ => M)
    exact (h.prod (IsLinearlyCompact.pi_fin h n)).of_surjective e.toLinearMap e.surjective

/-- A finitely generated module over a linearly compact ring is linearly compact. -/
theorem isLinearlyCompact_of_finite {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M]
    [Module A M] [Module.Finite A M] (h : IsLinearlyCompact A A) : IsLinearlyCompact A M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  exact (IsLinearlyCompact.pi_fin h n).of_surjective f hf

variable {R : Type u} [CommRing R] [IsDomain R]

local notation "R'" => integralClosure R (FractionRing R)

/-- **The integral closure of an almost maximal N-1 domain is almost maximal.** -/
theorem isLinearlyCompact_integralClosure_quotient [Module.Finite R R']
    (hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I)) (I : Ideal R') (hI : I ≠ ⊥) :
    IsLinearlyCompact (R' ⧸ I) (R' ⧸ I) := by
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hJ : I.under R ≠ ⊥ :=
    Ideal.under_ne_bot_of_integral_mem hx0 hxI (Algebra.IsIntegral.isIntegral x)
  have hLC := hq _ hJ
  have : Module.Finite R (R' ⧸ I) := Module.Finite.of_surjective
    ((Submodule.mkQ I).restrictScalars R) Ideal.Quotient.mk_surjective
  have : Module.Finite (R ⧸ I.under R) (R' ⧸ I) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have h1 : IsLinearlyCompact (R ⧸ I.under R) (R' ⧸ I) := isLinearlyCompact_of_finite hLC
  exact h1.of_restrictScalars

/-- **Goldman passes to the integral closure** with the same element. -/
theorem dvd_pow_integralClosure {v : R} (hloc : IsLocalization.Away v (FractionRing R))
    (q : R') (hq : q ≠ 0) : ∃ n : ℕ, q ∣ algebraMap R R' v ^ n := by
  have hq' : (q : FractionRing R) ≠ 0 := fun h => hq (Subtype.ext h)
  obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hr⟩ :=
    IsLocalization.surj (Submonoid.powers v) (q : FractionRing R)⁻¹
  refine ⟨n, algebraMap R R' r, Subtype.ext ?_⟩
  simp only at hr
  have h2 : (q : FractionRing R) * algebraMap R (FractionRing R) r =
      algebraMap R (FractionRing R) (v ^ n) := by
    rw [← hr, ← mul_assoc, mul_inv_cancel₀ hq', one_mul]
  change ((algebraMap R R' v ^ n : R') : FractionRing R) =
    (q : FractionRing R) * ((algebraMap R R' r : R') : FractionRing R)
  rw [← map_pow]
  exact h2.symm

/-- **An almost maximal N-1 Goldman domain is quasi-Prüfer**: its integral closure is
arithmetical (Prüfer). -/
theorem distrib_integralClosure [Module.Finite R R']
    (hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I)) {v : R} (hv : v ≠ 0)
    (hloc : IsLocalization.Away v (FractionRing R)) (I J K : Ideal R') :
    I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K := by
  have : IsIntegrallyClosed R' := integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing R)
    (L := FractionRing R)
  have hv' : algebraMap R R' v ≠ 0 := fun h => hv (by
    have := congrArg (fun y : R' => (y : FractionRing R)) h
    exact IsFractionRing.injective R (FractionRing R) (by simpa using this))
  exact distrib_of_almostMaximal_goldman (isLinearlyCompact_integralClosure_quotient hq) hv'
    (dvd_pow_integralClosure hloc) I J K

/-- In a catenary domain every prime has finite height: a saturated chain from `(0)` bounds every
chain ending at the prime. -/
theorem height_ne_top_of_isCatenaryOrder (hcat : IsCatenaryOrder (PrimeSpectrum R))
    (x : PrimeSpectrum R) : Order.height x ≠ ⊤ := by
  let P : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hPx : P ≤ x := bot_le (a := x.asIdeal)
  obtain ⟨s, hs⟩ := hcat.1 P x hPx
  refine ne_top_of_le_ne_top (b := (s.length : ℕ∞)) (ENat.natCast_ne_top _) ?_
  refine Order.height_le fun t ht => ?_
  have hhead : P ≤ t.head := bot_le (a := t.head.asIdeal)
  rcases hhead.lt_or_eq with hlt | heq
  · have := hcat.length_le_of_isSaturatedChain hs (t.cons P hlt) (by simp) (by simp [ht])
    simp only [RelSeries.cons_length] at this
    exact_mod_cast (Nat.le_succ _).trans this
  · exact_mod_cast hcat.length_le_of_isSaturatedChain hs t heq.symm ht

end NormalGoldman

end DartLean
