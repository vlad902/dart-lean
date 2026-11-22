module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.Flat.IntegrallyClosed

@[expose] public section

/-! # Integrally closed domains descend along faithfully flat maps

If `A → B` is faithfully flat and `B` is an integrally closed domain, then so is `A`
(`isDomain_isIntegrallyClosed_of_faithfullyFlat`).  `A → B` is injective, and for `a / b ∈ Frac A`
integral over `A`, its image is integral over `B`, so `b ∣ a` in `B`; faithful flatness gives
`b B ∩ A = b A` (`Ideal.comap_map_eq_self_of_faithfullyFlat`).  Matsumura, *Commutative Ring
Theory*, Cor. to Thm. 23.9 / Nagata, *Local Rings* (1962), (18.4) in the special case of a domain.
-/

namespace DartLean

universe u

open scoped nonZeroDivisors

/-- **Faithfully flat descent of "integrally closed domain".** -/
theorem isDomain_isIntegrallyClosed_of_faithfullyFlat {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] [IsDomain B] [IsIntegrallyClosed B] :
    IsDomain A ∧ IsIntegrallyClosed A := by
  have hinj : Function.Injective (algebraMap A B) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : a ∈ ((⊥ : Ideal A).map (algebraMap A B)).comap (algebraMap A B) := by
      rw [Ideal.mem_comap, Ideal.map_bot, Ideal.mem_bot]; exact ha
    rwa [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.mem_bot] at this
  have : Nontrivial A := (algebraMap A B).domain_nontrivial
  have hdom : IsDomain A := hinj.isDomain (algebraMap A B)
  exact ⟨hdom, TauCeti.IsIntegrallyClosed.of_faithfullyFlat A B⟩

end DartLean
