module

public import DartLean.Slop.CommutativeAlgebra.GoldmanMoriDimension
public import DartLean.Slop.Excellence.FiniteJ0ModelsCriteria
public import DartLean.Slop.RingProperties.P_141.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101255` — Goldman domain ∧ Mori domain ⟹ J-1

**Proof.**  Let `R` be a Mori domain that is Goldman, with `u ≠ 0` in every nonzero prime.

1. Every nonzero prime is maximal (`GoldmanMori.isMaximal_of_ne_bot`, the dimension bound used by
   `T_101075`).
2. `R` has finitely many maximal ideals (`GoldmanMori.finite_maximal`, i.e. `T_101045`: V. Barucci,
   *Mori domains*, in S. T. Chapman, S. Glaz (eds.), *Non-Noetherian Commutative Ring Theory*,
   Kluwer (2000), 57–73, Theorem 3.3).
3. So `Spec R = {0, M₁, …, M_r}`.  The generic point is regular (`R_(0)` is a field), so the
   singular locus is a subset of the finite set of closed points `{M₁, …, M_r}`, hence closed
   (`isOpen_regularLocus_of_finite_maximal`).

The combination is this project's own: a search of DaRT's publications (Barucci, Goldman, Mori,
J-1) found no source stating it.  Every hypothesis is used: Mori and Goldman each fail to imply J-1
alone. -/

namespace GoldmanMoriJ1

variable {R : Type u} [CommRing R] [IsDomain R]

/-- A domain with finitely many maximal ideals in which every nonzero prime is maximal is J-1. -/
theorem isOpen_regularLocus_of_finite_maximal (hfin : {I : Ideal R | I.IsMaximal}.Finite)
    (hmax : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → P.IsMaximal) : IsOpen (regularLocus R) := by
  set S : Set (PrimeSpectrum R) := {m | m.asIdeal.IsMaximal}
  have hSfin : S.Finite := hfin.preimage fun a _ b _ h => PrimeSpectrum.ext h
  have hsub : (regularLocus R)ᶜ ⊆ S := by
    intro p hp
    by_cases hp0 : p.asIdeal = ⊥
    · exfalso
      apply hp
      have : p = ⟨⊥, Ideal.isPrime_bot⟩ := PrimeSpectrum.ext hp0
      rw [this]
      exact FiniteJ0Models.bot_mem_regularLocus R
    · exact hmax p.asIdeal p.isPrime hp0
  have hclosed : IsClosed (regularLocus R)ᶜ := by
    rw [← Set.biUnion_of_singleton (regularLocus R)ᶜ]
    exact (hSfin.subset hsub).isClosed_biUnion fun m hm =>
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal m).mpr (hsub hm)
  exact isClosed_compl_iff.mp hclosed

end GoldmanMoriJ1

variable {R : Type u} [Ring R]

/-- **T_101255** (matching `T_101255/LOG.yaml`, side codes `0:122 ∧ 0:145 ⟹ 0:141`):
*a Mori domain that is a Goldman domain is J-1.* -/
@[dart_ring_theorem]
theorem T_101255 : P_122 R ∧ P_145 R → P_141 R := by
  rintro ⟨⟨hc, hd, hwf⟩, h145⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDomain R := hd
  obtain ⟨u, hu, hdvd⟩ := exists_forall_dvd_pow_of_P_145 h145
  have hP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → u ∈ P := fun P hP hP0 =>
    mem_of_isPrime_of_ne_bot_of_forall_dvd_pow hdvd hP hP0
  exact ⟨hc, GoldmanMoriJ1.isOpen_regularLocus_of_finite_maximal
    (GoldmanMori.finite_maximal hu hP hwf)
    (fun P hP' hP0 => GoldmanMori.isMaximal_of_ne_bot hu hP hwf hP' hP0)⟩

end DartLean
