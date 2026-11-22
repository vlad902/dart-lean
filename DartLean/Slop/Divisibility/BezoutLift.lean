module

public import DartLean.Slop.RingProperties.P_67.Meta

@[expose] public section

namespace DartLean

/-! # Bézout from pairwise lifts to a fixed Bézout ring

A commutative ring `R` is Bézout as soon as **every pair** of its elements can be written as
`u · f a`, `u · f b` for a *single* unit-free multiplier `u : R`, a ring hom `f : A →+* R` from a
fixed Bézout ring `A`, and `a b : A`.  The multiplier `u` and the hom `f` may both depend on the
pair; only `A` is fixed (which keeps the statement universe-polymorphism-free).

This is the standard "increasing union of Bézout subrings is Bézout" argument, packaged so that
the ring-specific work is just *producing the level*.  It is what `RING_000117` (`ℚ[ℚ]`) needs:
any two elements have supports in a single `(1/N)ℤ`, and after multiplying by a monomial they lie
in the image of `ℚ[ℕ] ≅ ℚ[X]`.

Note that `u` need not be a unit: `u · f d` divides `u · f a = x` whenever `d ∣ a`, and the Bézout
identity in `A` transports through `f` after multiplying by `u`. -/
theorem isBezout_of_pair_lifts {R A : Type*} [CommRing R] [CommRing A] [IsBezout A]
    (H : ∀ x y : R, ∃ (f : A →+* R) (u : R) (a b : A), x = u * f a ∧ y = u * f b) :
    IsBezout R := by
  refine IsBezout.of_span_pair_isPrincipal ?_
  intro x y
  obtain ⟨f, u, a, b, hx, hy⟩ := H x y
  have hfg : (Ideal.span ({a, b} : Set A) : Ideal A).FG :=
    Submodule.fg_span (Set.toFinite _)
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span ({a, b} : Set A)) hfg).principal
  have hamem : a ∈ (Ideal.span ({a, b} : Set A)) := Ideal.subset_span (by simp)
  have hbmem : b ∈ (Ideal.span ({a, b} : Set A)) := Ideal.subset_span (by simp)
  rw [hd] at hamem hbmem
  have hda : d ∣ a := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hamem
    exact ⟨c, by rw [← hc, smul_eq_mul, mul_comm]⟩
  have hdb : d ∣ b := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hbmem
    exact ⟨c, by rw [← hc, smul_eq_mul, mul_comm]⟩
  have hdmem : d ∈ Ideal.span ({a, b} : Set A) := by
    rw [hd]; exact Ideal.subset_span rfl
  refine ⟨⟨u * f d, ?_⟩⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · obtain ⟨t, ht⟩ := hda
      refine Ideal.mem_span_singleton.mpr ⟨f t, ?_⟩
      rw [hx, ht, map_mul, mul_assoc]
    · obtain ⟨t, ht⟩ := hdb
      refine Ideal.mem_span_singleton.mpr ⟨f t, ?_⟩
      rw [hy, ht, map_mul, mul_assoc]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    obtain ⟨p, q, hpq⟩ : ∃ p q : A, d = p * a + q * b := by
      rw [Ideal.mem_span_pair] at hdmem
      obtain ⟨p, q, h⟩ := hdmem
      exact ⟨p, q, h.symm⟩
    rw [SetLike.mem_coe, Ideal.mem_span_pair]
    refine ⟨f p, f q, ?_⟩
    rw [hx, hy, hpq, map_add, map_mul, map_mul]
    ring

end DartLean
