module

public import DartLean.Slop.CommutativeAlgebra.NormalityCriterion
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Regular.Flat

@[expose] public section

universe u

/-!
# The fibre criterion for normality

[Stacks 0C22](https://stacks.math.columbia.edu/tag/0C22) (Lemma 10.163.8) = Matsumura,
*Commutative Ring Theory*, Corollary to Theorem 23.9 (ii), p. 184:

> if `A → B` is a flat homomorphism of Noetherian rings, `A` is normal and all fibre rings
> `κ(p) ⊗_A B` are normal, then `B` is normal.

The proof here is **Serre-free**: it never mentions `(Rk)`/`(Sk)`, depth, `Ext`, or the flat-local
depth formula (Matsumura 23.7).  What replaces them is
`DartLean.isNormalRing_of_forall_isPrime` from `DartLean/Slop/CommutativeAlgebra/NormalityCriterion.lean`, which only
asks, prime by prime, for *either* an integrally closed domain *or* a regular pair in the maximal
ideal; and the observation that a normal `A_p` is either a field, or has principal maximal ideal
(a DVR), or already contains a regular pair.  In the first case `B_Q ≅ B_Q / pB_Q` is a fibre
localization, in the second `pB_Q` is principal and the fibre supplies the second member of the
pair, in the third the pair is transported up by flatness (`IsWeaklyRegular.of_flat`).
-/

namespace DartLean

open scoped TensorProduct
open IsLocalRing RingTheory.Sequence

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- `B_Q ⧸ p B_Q` is a localization of the fibre `κ(p) ⊗_A B`, so a normal fibre makes it an
integrally closed domain. -/
theorem isDomain_and_isIntegrallyClosed_quotient_of_isNormalRing_fiber
    (p : Ideal A) [p.IsPrime] (hfib : IsNormalRing (p.Fiber B))
    (Q : Ideal B) [hQ : Q.IsPrime] [hlo : Q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
    [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime Q)] :
    IsDomain ((Localization.AtPrime Q) ⧸ p.map (algebraMap A (Localization.AtPrime Q))) ∧
      IsIntegrallyClosed
        ((Localization.AtPrime Q) ⧸ p.map (algebraMap A (Localization.AtPrime Q))) := by
  obtain ⟨q, hq, rfl⟩ : ∃ (q : Ideal (p.Fiber B)) (_ : q.IsPrime),
      q.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] p.Fiber B) = Q := by
    refine ⟨(PrimeSpectrum.primesOverOrderIsoFiber A B p ⟨Q, hQ, hlo⟩).asIdeal, inferInstance, ?_⟩
    have h1 := PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply (R := A) (S := B) (p := p)
      (PrimeSpectrum.primesOverOrderIsoFiber A B p ⟨Q, hQ, hlo⟩)
    rw [(PrimeSpectrum.primesOverOrderIsoFiber A B p).symm_apply_apply] at h1
    exact h1.symm
  obtain ⟨hd, hic⟩ := hfib q hq
  have := hd
  have := hic
  let E := Ideal.Fiber.localizationAlgEquivQuotient p q
  exact ⟨E.toRingEquiv.isDomain_iff.mp hd,
    IsIntegrallyClosed.of_equiv (R := Localization.AtPrime q) E.toRingEquiv⟩

/-- **The fibre criterion for normality**, [Stacks 0C22](https://stacks.math.columbia.edu/tag/0C22).
No locality assumption is needed. -/
@[stacks 0C22]
theorem IsNormalRing.of_flat_of_normal_fibers_of_isNoetherianRing
    [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B] (hA : IsNormalRing A)
    (hfib : ∀ (p : Ideal A) (_hp : p.IsPrime), IsNormalRing (p.ResidueField ⊗[A] B)) :
    IsNormalRing B := by
  refine isNormalRing_of_forall_isPrime B fun Q hQ ↦ ?_
  have := hQ
  have hp : (Q.under A).IsPrime := Ideal.comap_isPrime _ _
  set p : Ideal A := Q.under A with hpdef
  let _ := Localization.AtPrime.algebraOfLiesOver p Q
  obtain ⟨hAd, hAic⟩ := hA p hp
  have := hAd
  have := hAic
  -- `p B_Q` is the extension of the maximal ideal of `A_p`
  have hmapeq : p.map (algebraMap A (Localization.AtPrime Q)) =
      (maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  -- `p B_Q ≤ Q B_Q`
  have hpBQle : p.map (algebraMap A (Localization.AtPrime Q)) ≤
      maximalIdeal (Localization.AtPrime Q) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, ← Localization.AtPrime.map_eq_maximalIdeal,
      IsScalarTower.algebraMap_apply A B (Localization.AtPrime Q)]
    exact Ideal.mem_map_of_mem _ (show algebraMap A B a ∈ Q from ha)
  by_cases hAfield : maximalIdeal (Localization.AtPrime p) = ⊥
  · -- `A_p` is a field: `B_Q` *is* a fibre localization
    left
    obtain ⟨hFd, hFic⟩ :=
      isDomain_and_isIntegrallyClosed_quotient_of_isNormalRing_fiber p (hfib p hp) Q
    have hbot : p.map (algebraMap A (Localization.AtPrime Q)) = ⊥ := by
      rw [hmapeq, hAfield, Ideal.map_bot]
    have := hFd
    have := hFic
    let E : (Localization.AtPrime Q) ⧸ p.map (algebraMap A (Localization.AtPrime Q)) ≃+*
        Localization.AtPrime Q :=
      (Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot _)
    exact ⟨E.isDomain_iff.mp hFd, IsIntegrallyClosed.of_equiv E⟩
  rcases isPrincipal_or_exists_isRegularPair (C := Localization.AtPrime p) with hprin | hpair
  · -- `A_p` is a DVR: `p B_Q` is principal, generated by a nonzerodivisor
    obtain ⟨x, hx⟩ := hprin
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hAfield (by simpa using hx)
    have hxreg : IsSMulRegular (Localization.AtPrime p) x := fun a b h ↦ mul_left_cancel₀ hx0 h
    set f := algebraMap (Localization.AtPrime p) (Localization.AtPrime Q) with hf
    have hx'reg : IsSMulRegular (Localization.AtPrime Q) (f x) := by
      have h1 : IsWeaklyRegular (Localization.AtPrime p) [x] :=
        (isWeaklyRegular_singleton_iff (Localization.AtPrime p) x).mpr hxreg
      have h2 := h1.of_flat (S := Localization.AtPrime Q)
      simpa [isWeaklyRegular_singleton_iff] using h2
    have hspan : p.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {f x} := by
      rw [hmapeq, hx, Ideal.map_span]
      simp
    have hxmem : f x ∈ maximalIdeal (Localization.AtPrime Q) :=
      hpBQle (hspan ▸ Ideal.mem_span_singleton_self _)
    by_cases hmaxeq : maximalIdeal (Localization.AtPrime Q) = Ideal.span {f x}
    · exact Or.inl (isDomain_and_isIntegrallyClosed_of_maximalIdeal_eq_span hx'reg hmaxeq)
    · -- the fibre is a domain and supplies the second member of the pair
      obtain ⟨hFd, -⟩ :=
        isDomain_and_isIntegrallyClosed_quotient_of_isNormalRing_fiber p (hfib p hp) Q
      have := hFd
      obtain ⟨y, hy, hy'⟩ : ∃ y ∈ maximalIdeal (Localization.AtPrime Q), y ∉ Ideal.span {f x} := by
        by_contra! h
        exact hmaxeq (le_antisymm h (by rw [← hspan]; exact hpBQle))
      refine Or.inr ⟨f x, y, hxmem, hy, hx'reg, fun u hu ↦ ?_⟩
      -- work in `B_Q ⧸ p B_Q`, a domain
      set I := p.map (algebraMap A (Localization.AtPrime Q)) with hI
      have hmem : ∀ v : Localization.AtPrime Q, f x ∣ v ↔ Ideal.Quotient.mk I v = 0 := by
        intro v
        rw [Ideal.Quotient.eq_zero_iff_mem, hspan, Ideal.mem_span_singleton]
      have hyne : Ideal.Quotient.mk I y ≠ 0 := by
        intro hc
        rw [Ideal.Quotient.eq_zero_iff_mem, hspan] at hc
        exact hy' hc
      rw [hmem] at hu ⊢
      rw [map_mul] at hu
      rcases mul_eq_zero.mp hu with h | h
      · exact absurd h hyne
      · exact h
  · -- `A_p` already contains a regular pair; transport it up by flatness
    obtain ⟨x, y, hxm, hym, hxy⟩ := hpair
    set f := algebraMap (Localization.AtPrime p) (Localization.AtPrime Q) with hf
    have h2 := ((isWeaklyRegular_pair_iff x y).mpr hxy).of_flat (S := Localization.AtPrime Q)
    have hpairQ : IsRegularPair (f x) (f y) := by
      rw [← isWeaklyRegular_pair_iff]
      simpa using h2
    have hle : (maximalIdeal (Localization.AtPrime p)).map f ≤
        maximalIdeal (Localization.AtPrime Q) := by
      rw [← hmapeq]; exact hpBQle
    exact Or.inr ⟨f x, f y, hle (Ideal.mem_map_of_mem _ hxm), hle (Ideal.mem_map_of_mem _ hym),
      hpairQ⟩

end DartLean
