module

public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.RingProperties.P_20.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_54.Def
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section

universe u

open Cardinal IsLocalRing

namespace DartLean

/-! # `T_100358` — a countable complete local ring is semiprimary

**Citation.**  None found (`citation: []`).  The rule generalizes the complete-local hypothesis of W. Bruns and J. Herzog, *Cohen–Macaulay Rings*,
revised ed., Cambridge Stud. Adv. Math. 39 (1998), Cor. 3.3.19: there the ring is Noetherian;
here `P_143` is only "local and `𝔪`-adically complete (Hausdorff and precomplete)", with no
Noetherian hypothesis.

**Proof.**  If `𝔪ⁿ ≤ 𝔪ⁿ⁺¹` for some `n`, then `𝔪ⁿ ≤ 𝔪ᵏ` for all `k`, so `𝔪ⁿ ⊆ ⋂ₖ 𝔪ᵏ = 0`
(Hausdorff): `𝔪 = J(R)` is nilpotent and `R/𝔪` is a field, so `R` is semiprimary.  Otherwise pick
`xₙ ∈ 𝔪ⁿ ∖ 𝔪ⁿ⁺¹`; for every `ε : ℕ → Bool` the series `∑ εₙ xₙ` converges (precompleteness), and
two series first differing at `n` differ by `± xₙ` modulo `𝔪ⁿ⁺¹`; so `2^ℵ₀ ≤ #R`, contradicting
countability.  (This generalizes `continuum_le_mk_of_isPrecomplete` of `Slop/CompleteLocalDVR`,
which uses `xₙ = xⁿ`.)
-/

namespace CountableCompleteLocal

section Engine

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- The `n`-th partial sum `∑_{k < n} εₖ xₖ`. -/
def digitSum (x : ℕ → R) (ε : ℕ → Bool) (n : ℕ) : R :=
  ∑ k ∈ Finset.range n, cond (ε k) (x k) 0

theorem digitSum_sub_mem {x : ℕ → R} (hx : ∀ n, x n ∈ I ^ n) (ε : ℕ → Bool) {m n : ℕ}
    (hmn : m ≤ n) : digitSum x ε n - digitSum x ε m ∈ I ^ m := by
  rw [digitSum, digitSum, ← Finset.sum_Ico_eq_sub _ hmn]
  refine Submodule.sum_mem _ fun k hk => ?_
  have hk' : m ≤ k := (Finset.mem_Ico.mp hk).1
  cases ε k
  · exact Submodule.zero_mem _
  · exact Ideal.pow_le_pow_right hk' (hx k)

/-- **Uncountability engine.**  If `R` is `I`-adically precomplete and `xₙ ∈ Iⁿ ∖ Iⁿ⁺¹` for every
`n`, then `𝔠 ≤ #R`. -/
theorem continuum_le_mk [IsPrecomplete I R] {x : ℕ → R} (hx : ∀ n, x n ∈ I ^ n)
    (hsep : ∀ n : ℕ, x n ∉ I ^ (n + 1)) : Cardinal.continuum ≤ #R := by
  have hsmul : ∀ n : ℕ, (I ^ n • (⊤ : Submodule R R)) = I ^ n := fun n => by
    simp only [smul_eq_mul, ← Ideal.one_eq_top, mul_one]
  have hex : ∀ ε : ℕ → Bool,
      ∃ L : R, ∀ n, digitSum x ε n ≡ L [SMOD (I ^ n • ⊤ : Submodule R R)] := by
    intro ε
    refine IsPrecomplete.prec' (fun n => digitSum x ε n) ?_
    intro m n hmn
    rw [SModEq.sub_mem, hsmul]
    simpa using Submodule.neg_mem (I ^ m) (digitSum_sub_mem hx ε hmn)
  choose L hL using hex
  have hinj : Function.Injective L := by
    intro ε δ hεδ
    by_contra hne
    have hex' : ∃ n, ε n ≠ δ n := by
      by_contra h
      exact hne (funext (by simpa using not_exists.mp h))
    set n := Nat.find hex'
    have hlt : ∀ k, k < n → ε k = δ k := fun k hk => not_not.mp (Nat.find_min hex' hk)
    have hdiff : ε n ≠ δ n := Nat.find_spec hex'
    have hsum : digitSum x ε (n + 1) - digitSum x δ (n + 1)
        = cond (ε n) (x n) 0 - cond (δ n) (x n) 0 := by
      rw [digitSum, digitSum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
      have hzero : ∑ k ∈ Finset.range n,
          (cond (ε k) (x k) 0 - cond (δ k) (x k) (0 : R)) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hlt k (Finset.mem_range.mp hk)]; ring
      rw [hzero, zero_add]
    have hmem : digitSum x ε (n + 1) - digitSum x δ (n + 1) ∈ I ^ (n + 1) := by
      have h1 := hL ε (n + 1)
      have h2 := hL δ (n + 1)
      rw [SModEq.sub_mem, hsmul] at h1 h2
      have hrw : digitSum x ε (n + 1) - digitSum x δ (n + 1)
          = (digitSum x ε (n + 1) - L ε) - (digitSum x δ (n + 1) - L δ) := by
        rw [hεδ]; ring
      rw [hrw]
      exact Submodule.sub_mem _ h1 h2
    rw [hsum] at hmem
    refine hsep n ?_
    cases hb : ε n <;> cases hc : δ n <;> simp_all
  have hinj' : Function.Injective (fun z : ULift.{u} (ℕ → Bool) => L z.down) :=
    fun a b hab => ULift.ext (hinj hab)
  simpa using Cardinal.mk_le_of_injective hinj'

end Engine

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- In a countable `𝔪`-adically complete local ring, `𝔪` is nilpotent. -/
theorem maximalIdeal_pow_eq_bot [Countable R] (hc : IsAdicComplete (maximalIdeal R) R) :
    ∃ n : ℕ, maximalIdeal R ^ n = ⊥ := by
  set m := maximalIdeal R
  by_cases h : ∃ n, m ^ n ≤ m ^ (n + 1)
  · obtain ⟨n, hn⟩ := h
    have hge : ∀ k, m ^ n ≤ m ^ k := by
      intro k
      rcases le_total k n with hk | hk
      · exact Ideal.pow_le_pow_right hk
      · induction k, hk using Nat.le_induction with
        | base => exact le_rfl
        | succ k _ ih =>
          calc m ^ n ≤ m ^ (n + 1) := hn
            _ = m ^ n * m := pow_succ _ _
            _ ≤ m ^ k * m := Ideal.mul_mono_left ih
            _ = m ^ (k + 1) := (pow_succ _ _).symm
    refine ⟨n, eq_bot_iff.mpr fun x hx => ?_⟩
    rw [Ideal.mem_bot]
    refine hc.toIsHausdorff.haus x fun k => ?_
    rw [SModEq.zero]
    simpa only [smul_eq_mul, ← Ideal.one_eq_top, mul_one] using hge k hx
  · push Not at h
    have hx : ∀ n, ∃ x ∈ m ^ n, x ∉ m ^ (n + 1) := fun n => IsConcreteLE.not_le_iff_exists.mp (h n)
    choose x hxm hxn using hx
    have := hc.toIsPrecomplete
    have hle := continuum_le_mk (I := m) hxm hxn
    exact absurd (Cardinal.mk_le_aleph0 (α := R))
      (not_le.mpr (lt_of_lt_of_le Cardinal.aleph0_lt_continuum hle))

/-- Commutative core of **T_100358**. -/
theorem isSemiprimaryRing [Countable R] (hc : IsAdicComplete (maximalIdeal R) R) :
    IsSemiprimaryRing R := by
  obtain ⟨n, hn⟩ := maximalIdeal_pow_eq_bot hc
  have hJ := IsLocalRing.ringJacobson_eq_maximalIdeal R
  refine ⟨?_, ?_⟩
  · have : IsSemisimpleRing (ResidueField R) := inferInstance
    exact RingEquiv.isSemisimpleRing (R := ResidueField R) (Ideal.quotEquivOfEq hJ.symm)
  · rw [hJ]; exact ⟨n, hn⟩

/-- A reduced countable complete local ring is a field. -/
theorem isField_of_isReduced [Countable R] [IsReduced R] (hc : IsAdicComplete (maximalIdeal R) R) :
    IsField R := by
  obtain ⟨n, hn⟩ := maximalIdeal_pow_eq_bot hc
  have hm : maximalIdeal R = ⊥ := eq_bot_iff.mpr fun x hx => by
    rw [Ideal.mem_bot]
    refine IsNilpotent.eq_zero ⟨n, ?_⟩
    have : x ^ n ∈ maximalIdeal R ^ n := Ideal.pow_mem_pow hx n
    rwa [hn, Ideal.mem_bot] at this
  exact (IsLocalRing.isField_iff_maximalIdeal_eq).mpr hm

end CountableCompleteLocal

variable {R : Type u} [Ring R]

/-- **T_100358**: a countable (`PROP_000149`) complete local ring (`PROP_000143`) is semiprimary
(`PROP_000020`). -/
@[dart_ring_theorem]
theorem T_100358 :
    P_143 R ∧ P_149 R → P_20 R :=
  fun ⟨h143, h149⟩ => by
  obtain ⟨hcomm, hloc, hc⟩ := h143
  let : CommRing R := IsMulCommutative.instCommRing
  have : Countable R := h149
  exact CountableCompleteLocal.isSemiprimaryRing hc

/-- **T_100358, reduced corollary** (derivable, no row): a reduced (`PROP_000010`) complete local ring that is not
a field (`PROP_000054`) is uncountable. -/
theorem T_100358_reduced (h143 : P_143 R) (h10 : P_10 R) (h54 : ¬ P_54 R) : ¬ P_149 R := by
  intro h149
  obtain ⟨hcomm, hloc, hc⟩ := h143
  let : CommRing R := IsMulCommutative.instCommRing
  have : Countable R := h149
  have : IsReduced R := h10
  exact h54 (CountableCompleteLocal.isField_of_isReduced hc)

end DartLean
