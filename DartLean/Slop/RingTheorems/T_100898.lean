module

public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.Slop.RingTheorems.T_405
public import DartLean.Slop.ChainConditions.NagataNoetherian
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

@[expose] public section

universe u

namespace DartLean

/-! # `T_100898` — an almost Dedekind h-local domain is Dedekind (and conversely)

**Citation.** R. Gilmer, *Multiplicative Ideal Theory*, Marcel Dekker (1972), Theorem 37.2: a
domain that is not a field is Dedekind iff it is almost Dedekind and every nonzero element lies in
only finitely many maximal ideals.  The first clause of h-local is exactly that finite-character
condition.

**Proof (⟹).** If `R` is a field it is Dedekind.  Otherwise every localization at a maximal ideal
is a DVR, hence Noetherian; h-local gives finite character (a nonzero `a` lies only in the
maximal ideals containing `(a) ≠ 0`); Nagata's criterion (`isNoetherianRing_of_finiteCharacter`)
makes `R` Noetherian, and a Noetherian almost Dedekind domain is Dedekind
(`T_405.isDedekindDomain_of_almostDedekind`).

**Proof (⟸, strengthening to an iff).** A Dedekind domain is almost Dedekind
(`T_405.almostDedekind_of_isDedekindDomain`).  It is h-local: a maximal ideal containing a nonzero
`I` is a minimal prime over `I` (every prime between them is nonzero, hence maximal), and a
Noetherian ring has finitely many minimal primes over `I`; and a nonzero prime is maximal, so it
lies in a unique maximal ideal (itself). -/

namespace T_100898

variable {R : Type u} [CommRing R]

/-- A Dedekind domain is h-local. -/
theorem isHLocal_of_isDedekindDomain [IsDedekindDomain R] : IsHLocal R := by
  refine ⟨fun I hI _ => ?_, fun P hP hP0 => ?_⟩
  · refine (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).subset ?_
    rintro m ⟨hm, hIm⟩
    refine ⟨⟨hm.isPrime, hIm⟩, fun p ⟨hp, hIp⟩ hpm => ?_⟩
    have hp0 : p ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hIp))
    exact ((Ring.DimensionLEOne.maximalOfPrime hp0 hp).eq_of_le hm.ne_top hpm).ge
  · have hPm : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
    exact ⟨P, ⟨hPm, le_rfl⟩, fun m ⟨hm, hPle⟩ => (hPm.eq_of_le hm.ne_top hPle).symm⟩

/-- Gilmer 37.2 (2) ⟹ (1), with h-local in place of finite character. -/
theorem isDedekindDomain_of_almostDedekind_of_isHLocal (had : T_405.AlmostDedekind R)
    (hhl : IsHLocal R) : IsDedekindDomain R := by
  obtain ⟨hd, hcase⟩ := had
  rcases hcase with hf | hloc
  · let _ := hf.toField
    infer_instance
  · have : IsNoetherianRing R := by
      refine isNoetherianRing_of_finiteCharacter (fun a ha => ?_) fun m hm => ?_
      · refine (hhl.finite_maximal (Ideal.span {a}) ?_).subset ?_
        · rwa [Ne, Ideal.span_singleton_eq_bot]
        · rintro m ⟨hm, ham⟩
          exact ⟨hm, (Ideal.span_singleton_le_iff_mem m).mpr ham⟩
      · have := hloc m hm
        infer_instance
    exact T_405.isDedekindDomain_of_almostDedekind hloc

end T_100898

/-- **`T_100898`**: almost Dedekind domain ∧ h-local domain ⟺ Dedekind domain
(DaRT's stated direction is ⟹; the converse is the strengthening). -/
@[dart_ring_theorem]
theorem T_100898 {R : Type u} [Ring R] : P_153 R ∧ P_166 R ↔ P_111 R := by
  constructor
  · rintro ⟨⟨hc, had⟩, ⟨_, _, hhl⟩⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hc, T_100898.isDedekindDomain_of_almostDedekind_of_isHLocal had hhl⟩
  · rintro ⟨hc, hded⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨⟨hc, T_405.almostDedekind_of_isDedekindDomain⟩,
      ⟨hc, inferInstance, T_100898.isHLocal_of_isDedekindDomain⟩⟩

end DartLean
