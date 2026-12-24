module

public import DartLean.Slop.RingProperties.P_122.Meta
public import DartLean.Slop.CommutativeAlgebra.GoldmanMoriDimension
public import DartLean.Slop.ChainConditions.SemiNoetherianCommutative
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

universe u

namespace DartLean

/-! # `T_102118` — a one-dimensional Mori domain is semi-Noetherian

**Statement.**  *"ring is Mori domain AND has Krull dimension (classical) 1 ===> ring is
semi-Noetherian on the left"* (`T_102118/LOG.yaml`).  In fact the proof only needs classical
Krull dimension `≤ 1`, and the right-handed version follows from commutativity.

**Citation.**  The statement is not in V. Barucci, *Mori domains*, in *Non-Noetherian Commutative
Ring Theory* (Chapman–Glaz, eds.), Kluwer (2000), 57–73.  The proof uses two facts from that
paper: Theorem 2.5 (localizations of a Mori domain are Mori), formalized as `MP_9_P_122`, and
Theorem 2.6 (Raillard: a divisorial ideal of a Mori domain contains a power of its radical), in
the principal-ideal special case formalized as `GoldmanMori.exists_pow_radical_le`.

**Proof.**  Let `A` be a one-dimensional Mori domain and take a maximal ideal `m`.  The
localization `A_m` is a local domain of Krull dimension `≤ 1` and is again Mori (`MP_9_P_122`).
Suppose `N ≠ 0` is an ideal of the local domain with `𝔪 N = N`.  Pick `0 ≠ a ∈ N`; it is a
nonunit, so `a ∈ 𝔪`.  Since every prime containing `a` is nonzero and hence maximal,
`rad(aA) = 𝔪`.  Raillard's theorem gives `𝔪ⁿ ⊆ aA` for some `n`, hence
`N = 𝔪ⁿ N ⊆ aA · N`; writing `a = a y` with `y ∈ N` and cancelling `a` gives `1 ∈ N`, contradicting
`N = 𝔪 N` in a local ring.  Thus some `𝔪 N ≠ N`, so every nonzero ideal has a maximal subideal
(`P_176_of_forall_exists_maximal_mul_ne`).  Finally `P_176_of_isDomain_of_localization` lifts
semi-Noetherianity from `A_m` back to the domain `A` (only one maximal localization is needed). -/

namespace MoriDimOneSemiNoetherian

/-- **Local core.**  A local domain in which every nonzero prime is maximal and whose nonzero
divisorial ideals satisfy ACC is semi-Noetherian. -/
theorem P_176_left_of_isLocalRing {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    (hdim : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → P = IsLocalRing.maximalIdeal R)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) :
    P_176.left R := by
  classical
  refine P_176_of_forall_exists_maximal_mul_ne fun N hN => ?_
  by_cases hMN : IsLocalRing.maximalIdeal R * N = N
  · exfalso
    obtain ⟨a, haN, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    by_cases hau : IsUnit a
    · have hNtop : N = ⊤ := Ideal.eq_top_of_isUnit_mem N haN hau
      have hmtop : IsLocalRing.maximalIdeal R = ⊤ := by
        calc IsLocalRing.maximalIdeal R = IsLocalRing.maximalIdeal R * ⊤ :=
              (Ideal.mul_top _).symm
          _ = IsLocalRing.maximalIdeal R * N := by rw [hNtop]
          _ = N := hMN
          _ = ⊤ := hNtop
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top hmtop
    · have ham : a ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.mem_maximalIdeal a).mpr hau
      have hrad : (Ideal.span {a}).radical = IsLocalRing.maximalIdeal R := by
        rw [Ideal.radical_eq_sInf]
        refine le_antisymm ?_ ?_
        · exact sInf_le ⟨(Ideal.span_singleton_le_iff_mem (IsLocalRing.maximalIdeal R)).mpr ham,
            (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
        · refine le_sInf fun J hJ => ?_
          have hJ0 : J ≠ ⊥ := by
            intro hbot
            apply ha0
            have : a ∈ J := hJ.1 (Ideal.mem_span_singleton_self a)
            simpa [hbot] using this
          exact (hdim J hJ.2 hJ0).ge
      have hpow : ∀ k : ℕ, IsLocalRing.maximalIdeal R ^ k * N = N := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          calc IsLocalRing.maximalIdeal R ^ (k + 1) * N
              = IsLocalRing.maximalIdeal R ^ k * (IsLocalRing.maximalIdeal R * N) := by
                rw [pow_succ, mul_assoc]
            _ = IsLocalRing.maximalIdeal R ^ k * N := by rw [hMN]
            _ = N := ih
      obtain ⟨n, hn⟩ := GoldmanMori.exists_pow_radical_le (R := R) ha0 hwf
      rw [hrad] at hn
      have hle : N ≤ Ideal.span {a} * N := by
        calc N = IsLocalRing.maximalIdeal R ^ n * N := (hpow n).symm
          _ ≤ Ideal.span {a} * N := Ideal.mul_mono hn le_rfl
      obtain ⟨y, hyN, hay⟩ := (Ideal.mem_span_singleton_mul).mp (hle haN)
      have hy1 : y = 1 := mul_left_cancel₀ ha0 (by rw [hay, mul_one])
      have h1 : (1 : R) ∈ N := by simpa [hy1] using hyN
      have hNtop : N = ⊤ := (Ideal.eq_top_iff_one N).mpr h1
      have hmtop : IsLocalRing.maximalIdeal R = ⊤ := by
        calc IsLocalRing.maximalIdeal R = IsLocalRing.maximalIdeal R * ⊤ :=
              (Ideal.mul_top _).symm
          _ = IsLocalRing.maximalIdeal R * N := by rw [hNtop]
          _ = N := hMN
          _ = ⊤ := hNtop
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top hmtop
  · exact ⟨IsLocalRing.maximalIdeal R, IsLocalRing.maximalIdeal.isMaximal R, hMN⟩

/-- **Global core with dimension `≤ 1`.** -/
theorem P_176_left_of_krullDimLE_one {R : Type u} [CommRing R] [IsDomain R]
    (hdim : Ring.KrullDimLE 1 R)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) :
    P_176.left R := by
  classical
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have hmprime : m.IsPrime := hm.isPrime
  have hmmax : m.IsMaximal := hm
  have hdimR : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → P.IsMaximal := fun P hP hP0 =>
    (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim) P hP0 hP
  let B := Localization.AtPrime m
  have hBdim : ∀ P : Ideal B, P.IsPrime → P ≠ ⊥ → P = IsLocalRing.maximalIdeal B := by
    intro P hP hP0
    let e := IsLocalization.AtPrime.orderIsoOfPrime B m
    let q : Ideal R := (e ⟨P, hP⟩).val
    have hqprime : q.IsPrime := (e ⟨P, hP⟩).property.1
    have hqle : q ≤ m := (e ⟨P, hP⟩).property.2
    have hq0 : q ≠ ⊥ := by
      intro hqbot
      have hT : e ⟨P, hP⟩ =
          (⟨⊥, Ideal.isPrime_bot, bot_le⟩ :
            {p : Ideal R // p.IsPrime ∧ p ≤ m}) := Subtype.ext hqbot
      have hbot : e (⟨⊥, Ideal.isPrime_bot⟩ : {p : Ideal B // p.IsPrime}) =
          (⟨⊥, Ideal.isPrime_bot, bot_le⟩ :
            {p : Ideal R // p.IsPrime ∧ p ≤ m}) := by
        apply le_antisymm
        · rw [← hT]
          exact e.monotone (show (⊥ : Ideal B) ≤ P from bot_le)
        · exact show ((⊥ : Ideal R)) ≤ (e _).val from bot_le
      have hPeq : (⟨P, hP⟩ : {p : Ideal B // p.IsPrime}) =
          ⟨⊥, Ideal.isPrime_bot⟩ := e.injective (hT.trans hbot.symm)
      exact hP0 (congrArg Subtype.val hPeq)
    have hqmax : q.IsMaximal := hdimR q hqprime hq0
    have hqeq : q = m := hqmax.eq_of_le hm.ne_top hqle
    have hunder : P.under R = m := hqeq
    exact (Localization.AtPrime.eq_maximalIdeal_iff_under_eq (I := m) (R := R) (J := P)).mp
      hunder
  have h122R : P_122.left R := ⟨inferInstance, inferInstance, hwf⟩
  have h122B : P_122.left B := MP_9_P_122 m.primeCompl h122R
  dsimp only [P_122, SymmetricRingProperty.coe_apply] at h122B
  have hwfB : WellFoundedGT {I : Ideal B // I ≠ ⊥ ∧ IsDivisorialIdeal I} := h122B.2.2
  have hB : P_176.left B := P_176_left_of_isLocalRing hBdim hwfB
  exact P_176_of_isDomain_of_localization m hB

end MoriDimOneSemiNoetherian

variable {R : Type u} [Ring R]

/-- **T_102118** (matching `T_102118/LOG.yaml`, side codes `0:122 ∧ dim 1:1 ⟹ 2:176`):
*a Mori domain of classical Krull dimension `1` is semi-Noetherian on the left.* -/
@[dart_ring_theorem]
theorem T_102118 : P_122 R ∧ ringClassicalKrullDim R = 1 → P_176.left R := by
  rintro ⟨⟨hcomm, hdom, hwf⟩, hdim⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDomain R := hdom
  have hdimLE : Ring.KrullDimLE 1 R := by
    rw [Ring.krullDimLE_iff, ← ringClassicalKrullDim_eq_ringKrullDim R]
    exact hdim.le
  exact MoriDimOneSemiNoetherian.P_176_left_of_krullDimLE_one hdimLE hwf

/-- Right-handed version of `T_102118`; follows from commutativity. -/
theorem T_102118_right : P_122 R ∧ ringClassicalKrullDim R = 1 → P_176.right R := by
  rintro ⟨⟨hcomm, hdom, hwf⟩, hdim⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDomain R := hdom
  have hdimLE : Ring.KrullDimLE 1 R := by
    rw [Ring.krullDimLE_iff, ← ringClassicalKrullDim_eq_ringKrullDim R]
    exact hdim.le
  have hleft : P_176.left R :=
    MoriDimOneSemiNoetherian.P_176_left_of_krullDimLE_one hdimLE hwf
  exact RingProperty.right_of_isMulCommutative hcomm hleft

end DartLean
