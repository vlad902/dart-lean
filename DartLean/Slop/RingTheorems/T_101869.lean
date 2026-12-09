module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Excellence.J2LocalMaximalFG
public import DartLean.Slop.Excellence.J2NoetherianHelpers
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import TauCeti.RingTheory.KrullDimension.Localization

@[expose] public section

namespace DartLean

/-! # `T_101869` — semiprime J-2 rings of Krull dimension one are Noetherian

The proof is self-contained and based on the local criterion for Noetherianity.  Semiprimeness
gives reducedness.  A localization at a prime remains reduced and J-2, and its minimal primes are
finite.  Quotienting by one of these minimal primes gives a local J-2 domain of dimension at most
one: every nonzero prime is maximal, while the zero prime is finitely generated.  Cohen's prime
criterion makes each such domain Noetherian.  The reduced local ring embeds into the finite product
of these Noetherian domain quotients, so is Noetherian.  Finally, the J-2 Noetherian local-global
criterion applies, using finite generation up to radical of prime ideals.

No external source for this particular implication is known.  The proof only uses Krull
dimension at most one. -/

private theorem isReduced_of_P_11 {R : Type*} [CommRing R] (hsemi : P_11 R) :
    IsReduced R :=
  (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx =>
    hsemi x fun r => by
      calc x * r * x = r * (x ^ 2) := by ring
        _ = 0 := by rw [hx, mul_zero]

private theorem isNoetherian_local_domain_of_isJ2
    {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R]
    [Ring.KrullDimLE 1 R] (hJ : IsJ2 R) : IsNoetherianRing R := by
  apply IsNoetherianRing.of_prime_ne_bot
  intro P hP hbot
  have hmax : P.IsMaximal :=
    (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹Ring.KrullDimLE 1 R›) P hbot hP
  rw [IsLocalRing.eq_maximalIdeal hmax]
  exact NotJ2.fg_maximalIdeal_of_isJ2 hJ

private theorem isNoetherian_local_reduced_of_isJ2_dimOne
    {R : Type*} [CommRing R] [IsLocalRing R] [IsReduced R]
    [Ring.KrullDimLE 1 R] (hJ : IsJ2 R) : IsNoetherianRing R := by
  classical
  have hfin := J2Krull.finite_minimalPrimes hJ (⊥ : Ideal R)
  let : Fintype (minimalPrimes R) := hfin.fintype
  have hquot : ∀ p : minimalPrimes R, IsNoetherianRing (R ⧸ (p : Ideal R)) := by
    intro p
    let q : Ideal R := p
    have hq : q.IsPrime := p.property.1.1
    have : IsDomain (R ⧸ q) := Ideal.Quotient.isDomain q
    have : IsLocalRing (R ⧸ q) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
    have hJq : IsJ2 (R ⧸ q) := hJ.of_finiteType inferInstance
    have hdimq : Ring.KrullDimLE 1 (R ⧸ q) :=
      Ring.krullDimLE_iff.mpr
        ((ringKrullDim_quotient_le q).trans (Ring.krullDimLE_iff.mp ‹Ring.KrullDimLE 1 R›))
    exact isNoetherian_local_domain_of_isJ2 hJq
  have hmodule : ∀ p : minimalPrimes R, IsNoetherian R (R ⧸ (p : Ideal R)) := by
    intro p
    let q : Ideal R := p
    let f := Ideal.Quotient.mk q
    let l : (R ⧸ q) →ₛₗ[f] (R ⧸ q) :=
      { AddMonoidHom.id _ with
        map_smul' := fun r m => by
          induction m using Quotient.inductionOn with
          | h x => rfl }
    exact (l.isNoetherian_iff_of_bijective Function.bijective_id).mpr (hquot p)
  let φ : R →ₗ[R] ∀ p : minimalPrimes R, R ⧸ (p : Ideal R) :=
    LinearMap.pi fun p => (p : Ideal R).mkQ
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hx' : ∀ p : minimalPrimes R, x ∈ (p : Ideal R) := fun p => by
      have h := congrFun (LinearMap.mem_ker.mp hx) p
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [φ] using h)
    have hnil : x ∈ nilradical R := by
      change x ∈ Ideal.radical ⊥
      rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      exact fun p hp => hx' ⟨p, hp⟩
    exact (Submodule.mem_bot R).mpr (IsReduced.eq_zero _ ((mem_nilradical).mp hnil))
  exact isNoetherian_of_injective φ hφ

private theorem isNoetherian_of_isReduced_of_isJ2_dimOne
    {R : Type*} [CommRing R] [IsReduced R] [Ring.KrullDimLE 1 R]
    (hJ : IsJ2 R) : IsNoetherianRing R := by
  refine J2Noetherian.isNoetherianRing_of_isJ2_of_locally hJ
    (fun P _ => ?_) (fun Q hQ => J2Krull.exists_fg_le_radical hJ Q)
  let A := Localization.AtPrime P
  let hJA : IsJ2 A := hJ.of_isLocalization P.primeCompl A
  have : IsReduced A := isReduced_localizationPreserves P.primeCompl A inferInstance
  have hdimR : ringKrullDim R ≤ 1 := Ring.krullDimLE_iff.mp ‹Ring.KrullDimLE 1 R›
  have hdimA : ringKrullDim A ≤ 1 := by
    rw [TauCeti.ringKrullDim_localization_le_iff_height_le P.primeCompl 1]
    intro q hq hdisj
    let : q.IsPrime := hq
    exact (Ideal.height_le_ringKrullDim_of_isPrime (I := q)).trans hdimR
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hdimA
  exact isNoetherian_local_reduced_of_isJ2_dimOne hJA

/-- **`T_101869`**: a semiprime J-2 ring of Krull dimension one is left Noetherian. -/
@[dart_ring_theorem]
theorem T_101869 {R : Type u} [Ring R] :
    P_134 R ∧ P_11 R ∧ ringClassicalKrullDim R = 1 → P_64.left R := by
  rintro ⟨⟨hc, hJ⟩, hsemi, hdim⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsReduced R := isReduced_of_P_11 hsemi
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by
    rw [← ringClassicalKrullDim_eq_ringKrullDim]
    exact hdim.le)
  exact isNoetherian_of_isReduced_of_isJ2_dimOne hJ

end DartLean
