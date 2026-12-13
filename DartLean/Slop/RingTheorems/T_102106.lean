module

public import DartLean.Slop.Products.PiChainConditions
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingTheorems.T_283
public import DartLean.Slop.RingTheorems.T_286
public import DartLean.Slop.RingTheorems.T_326
public import DartLean.Slop.RingTheorems.T_101415

@[expose] public section

/-! # Normal J-2 rings satisfy ACC on principal ideals

A J-2 ring has finitely many minimal primes. Normality makes the local rings domains,
so the Chinese remainder theorem splits the ring into its minimal-prime quotients.
Each quotient is normal because it is a localization at its coordinate idempotent,
and J-2 because it is a finite-type algebra. The factors are therefore Krull domains,
which satisfy ACC on principal ideals by the Krull-to-Mori implication. The result
follows by finite-product closure.

This combines existing results, including the normal J-2 domain criterion `T_101415`.
No published source for this non-Noetherian formulation was found. -/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_102106 : P_118 R ∧ P_134 R → P_88.left R := by
  rintro ⟨⟨hc, hn⟩, ⟨_, hJ⟩⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have hloc : ∀ (m : Ideal R) [m.IsMaximal], IsDomain (Localization.AtPrime m) :=
    fun m _ ↦ (hn m).1
  have hfin : (minimalPrimes R).Finite := J2Krull.finite_minimalPrimes hJ ⊥
  obtain ⟨e, _⟩ := CoherentRules.exists_ringEquiv_pi hloc hfin
  let P := minimalPrimes R
  let A (p : P) := R ⧸ (p : Ideal R)
  have : Finite P := hfin.to_subtype
  have hPi := e.forall_isDomain_and_isIntegrallyClosed hn
  have hacc (p : P) : P_88.left (A p) := by
    have : (p : Ideal R).IsPrime := p.property.isPrime
    have hJp : IsJ2 (A p) := hJ.of_finiteType inferInstance
    let : Algebra (∀ p, A p) (A p) := PiSpec.algEval A p
    have := PiSpec.isLocalizationAway_eval A p
    have hnp : P_118 (A p) :=
      (P_118_iff _).2 (IsLocalization.forall_isDomain_and_isIntegrallyClosed
        (Submonoid.powers (PiSpec.idem A p)) (A p) hPi)
    have hp : P_127 (A p) := T_326.mpr ⟨(show IsDomain (A p) from inferInstance), hnp⟩
    exact (T_283 (T_286 (T_101415 ⟨⟨inferInstance, hJp⟩, hp⟩))).1
  exact P_88.well_defined e.symm
    (PiIdeal.wellFoundedGT_of_proj (fun _ hI p ↦ PiIdeal.isPrincipal_proj hI p) hacc)

theorem T_102106_right : P_118 R ∧ P_134 R → P_88.right R := by
  intro h
  let : IsMulCommutative R := h.1.1
  let : CommRing R := IsMulCommutative.instCommRing
  exact P_88.well_defined (RingEquiv.toOpposite R) (T_102106 h)

end DartLean
