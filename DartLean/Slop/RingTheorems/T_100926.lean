module

public import DartLean.RingProperties.P_66.Def
public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.Divisibility.PIRFGC
public import DartLean.Slop.RingTheorems.T_100675

@[expose] public section

universe u

namespace DartLean

/-! # `T_100926` — commutative ∧ principal ideal ring ∧ zero socle ⟹ regular ∧ normal

**Proof.**  The rule follows from the Zariski–Samuel structure theorem (O. Zariski, P. Samuel,
*Commutative Algebra* I, Ch. IV §15, Thm 33: a commutative PIR is a finite product of PIDs and
special PIRs, and a special PIR has nonzero socle), but the argument below is direct.  Let `R` be a
commutative PIR with zero socle and `P` a prime; pick a maximal `𝔪 ⊇ P`.
1. If some prime `Q ⊊ 𝔪`, then `Q = 𝔪 Q` and Nakayama gives `s ∉ 𝔪` with `s Q = 0`
   (`PIR.exists_smul_eq_zero_of_lt_maximal`); as `s ∉ P`, `R_P` is a domain
   (`PIRJZero.isDomain_localization`).
2. Otherwise `𝔪 = (t)` is a minimal prime, so `t y = 0` for some `y ≠ 0`
   (`Ideal.exists_mul_mem_of_mem_minimalPrimes`), i.e. `𝔪 y = 0`.  Then `R y ≅ R ⧸ 𝔪` is a
   minimal ideal and the socle is nonzero: excluded.
So every `R_P` is a local principal ideal domain: regular (Mathlib's instance for local PIDs) and
integrally closed (a PID is a UFD).

**Strengthening.**  None of the conclusion needs anything beyond "every `R_P` is a domain", which is
what zero socle buys; DaRT's side codes are immaterial since `R` is commutative.
-/

namespace PIRZeroSocle

variable {A : Type u} [CommRing A]

/-- A nonzero element killed by a maximal ideal spans a minimal ideal, so the socle is nonzero. -/
theorem socle_ne_bot_of_mul_eq_zero {m : Ideal A} (hm : m.IsMaximal) {x : A} (hx : x ≠ 0)
    (hmx : ∀ a ∈ m, a * x = 0) : Ring.socle A ≠ ⊥ := by
  set I : Ideal A := Ideal.span {x} with hI
  have hatom : IsAtom I := by
    refine ⟨fun h0 => hx ?_, fun J hJ => ?_⟩
    · have : x ∈ I := Ideal.mem_span_singleton_self x
      rwa [h0, Ideal.mem_bot] at this
    by_contra hJ0
    obtain ⟨z, hzJ, hz0⟩ := (Submodule.ne_bot_iff J).mp hJ0
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (hJ.le hzJ)
    have hc : c ∉ m := fun hc => hz0 (hmx c hc)
    obtain ⟨d, i, hi, hdi⟩ := hm.exists_inv hc
    have hxJ : x ∈ J := by
      have : d * (c * x) ∈ J := J.mul_mem_left d hzJ
      have hx' : x = d * (c * x) := by
        calc x = (d * c + i) * x := by rw [hdi, one_mul]
          _ = d * (c * x) + i * x := by ring
          _ = d * (c * x) := by rw [hmx i hi, add_zero]
      rwa [← hx'] at this
    exact hJ.ne (le_antisymm hJ.le ((Ideal.span_singleton_le_iff_mem _).mpr hxJ))
  intro h0
  have hle : I ≤ Ring.socle A := by
    rw [socle_eq_sSup_atoms]
    exact le_sSup hatom
  rw [h0] at hle
  exact hatom.1 (le_bot_iff.mp hle)

variable [IsPrincipalIdealRing A]

/-- **In a commutative PIR with zero socle every localization at a prime is a domain.** -/
theorem isDomain_localization (hsoc : Ring.socle A = ⊥) (P : Ideal A) [hP : P.IsPrime] :
    IsDomain (Localization.AtPrime P) := by
  obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal P hP.ne_top
  by_cases hex : ∃ Q : Ideal A, Q.IsPrime ∧ Q ≤ m ∧ Q ≠ m
  · obtain ⟨Q, hQ, hQm, hne⟩ := hex
    obtain ⟨s, hs, hsQ⟩ := PIR.exists_smul_eq_zero_of_lt_maximal hQ hm hQm hne
    exact PIRJZero.isDomain_localization hQ hsQ P fun h => hs (hPm h)
  · exfalso
    push Not at hex
    obtain ⟨Q, hQmin, hQm⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal A) ≤ m)
    have hQeq : Q = m := hex Q hQmin.1.1 hQm
    subst hQeq
    obtain ⟨t, ht⟩ := (IsPrincipalIdealRing.principal Q).principal
    have ht' : Q = Ideal.span {t} := ht
    have htQ : t ∈ Q := ht' ▸ Ideal.mem_span_singleton_self t
    obtain ⟨y, hy, hty⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hQmin htQ
    rw [Ideal.mem_bot] at hy hty
    refine socle_ne_bot_of_mul_eq_zero hm hy (fun a ha => ?_) hsoc
    rw [ht'] at ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [mul_assoc, hty, mul_zero]

/-- **T_100926, regular half.** -/
theorem isRegularRing (hsoc : Ring.socle A = ⊥) : IsRegularRing A where
  isRegularLocalRing_localization P _ := by
    have : IsDomain (Localization.AtPrime P) := isDomain_localization hsoc P
    have : IsPrincipalIdealRing (Localization.AtPrime P) :=
      isPrincipalIdealRing_localization P.primeCompl inferInstance
    infer_instance

/-- **T_100926, normal half.** -/
theorem normal (hsoc : Ring.socle A = ⊥) (P : Ideal A) [P.IsPrime] :
    IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P) := by
  have : IsDomain (Localization.AtPrime P) := isDomain_localization hsoc P
  have : IsPrincipalIdealRing (Localization.AtPrime P) :=
    isPrincipalIdealRing_localization P.primeCompl inferInstance
  exact ⟨inferInstance, inferInstance⟩

end PIRZeroSocle

variable {R : Type u} [Ring R]

/-- **T_100926** (matching `T_100926/LOG.yaml`, side codes `0:1 ∧ 2:66 ∧ ¬2:100 ⟹ 0:116 ∧ 0:118`):
*a commutative principal ideal ring with zero socle is regular and normal.* -/
@[dart_ring_theorem]
theorem T_100926 : P_1 R ∧ P_66.left R ∧ ¬ P_100.left R → P_116 R ∧ P_118 R := by
  rintro ⟨hc, h66, h100⟩
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsPrincipalIdealRing R := h66
  have hsoc : Ring.socle R = ⊥ := not_not.mp h100
  exact ⟨⟨hc', PIRZeroSocle.isRegularRing hsoc⟩, ⟨hc', fun P _ => PIRZeroSocle.normal hsoc P⟩⟩

end DartLean
