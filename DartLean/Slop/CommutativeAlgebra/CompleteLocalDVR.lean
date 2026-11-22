module

public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.Slop.RingProperties.P_161.Def
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section

universe u

open Cardinal IsLocalRing

namespace DartLean

/-! # Complete local rings and complete DVRs: both signs

Two reusable halves, both stated for a general commutative ring so later columns
(`RING_000047`, `RING_000051`, `RING_000055`, `RING_000061`, `RING_000064`, `RING_000065`,
`RING_000094`, …) can reuse them.

**Positive.** `P_143_of_isAdicComplete` / `P_161_of_isAdicComplete` package the two DART
properties as instance lookups: any `IsLocalRing` with `IsAdicComplete (maximalIdeal ·)` is
"complete local", and a DVR with the same instance is a "complete discrete valuation ring".

**Negative.** `continuum_le_mk_of_isPrecomplete` is a *general* uncountability engine: if `R` is
`I`-adically precomplete and carries an element `x ∈ I` with `x ^ n ∉ I ^ (n+1)` for every `n`,
then the `2 ^ ℵ₀` "digit expansions" `∑ εₖ xᵏ` all converge and are pairwise distinct, so
`𝔠 ≤ #R`.  For a DVR the uniformizer satisfies the hypothesis automatically, giving
`continuum_le_mk_of_isAdicComplete_of_isDiscreteValuationRing`: **a complete DVR is
uncountable**, hence the packaged `not_P_143_of_countable` / `not_P_161_of_countable`.

This is the cheap refutation of `PROP_000143`/`PROP_000161` for `RING_000069` (`ℤ_(2)`, a
*countable* DVR): DART's own reasons are "Hensel's lemma does not apply" / "its completion is the
`p`-adic integers", but a cardinality count is much cheaper and needs no Hensel theory at all.
-/

/-! ## Positive side -/

/-- A complete local ring (in the `IsAdicComplete` sense) satisfies DART's `PROP_000143`. -/
theorem P_143_of_isAdicComplete (R : Type u) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : P_143 R :=
  ⟨CommMagma.to_isCommutative, inferInstance, inferInstance⟩

/-- A discrete valuation ring that is complete for its maximal-adic topology satisfies DART's
`PROP_000161` ("complete discrete valuation ring"). -/
theorem P_161_of_isAdicComplete (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R] : P_161 R :=
  ⟨CommMagma.to_isCommutative, inferInstance, inferInstance, inferInstance⟩

/-! ## Negative side: a complete DVR is uncountable -/

section Uncountable

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- The `n`-th partial sum `∑_{k < n} εₖ xᵏ` of the "digit expansion" attached to `ε`. -/
private def digitSum (x : R) (ε : ℕ → Bool) (n : ℕ) : R :=
  ∑ k ∈ Finset.range n, cond (ε k) (x ^ k) 0

private theorem digitSum_def (x : R) (ε : ℕ → Bool) (n : ℕ) :
    digitSum x ε n = ∑ k ∈ Finset.range n, cond (ε k) (x ^ k) 0 := rfl

private theorem digitSum_sub_mem {x : R} (hx : x ∈ I) (ε : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    digitSum x ε n - digitSum x ε m ∈ I ^ m := by
  rw [digitSum_def, digitSum_def, ← Finset.sum_Ico_eq_sub _ hmn]
  refine Submodule.sum_mem _ fun k hk => ?_
  have hk' : m ≤ k := (Finset.mem_Ico.mp hk).1
  cases hb : ε k
  · rw [Bool.cond_false]; exact Submodule.zero_mem _
  · rw [Bool.cond_true]
    exact Ideal.pow_le_pow_right hk' (Ideal.pow_mem_pow hx k)

/-- **The uncountability engine.**  If `R` is `I`-adically precomplete and `x ∈ I` satisfies
`x ^ n ∉ I ^ (n+1)` for every `n`, then `𝔠 ≤ #R`: the `2 ^ ℵ₀` series `∑ εₖ xᵏ` (`ε : ℕ → Bool`)
all converge by precompleteness, and two of them that first differ in digit `n` differ by
`± x ^ n` modulo `I ^ (n+1)`, hence are distinct. -/
theorem continuum_le_mk_of_isPrecomplete [IsPrecomplete I R] {x : R} (hx : x ∈ I)
    (hsep : ∀ n : ℕ, x ^ n ∉ I ^ (n + 1)) : Cardinal.continuum ≤ #R := by
  have hsmul : ∀ n : ℕ, (I ^ n • (⊤ : Submodule R R)) = I ^ n := fun n => by
    simp only [smul_eq_mul, ← Ideal.one_eq_top, mul_one]
  have hex : ∀ ε : ℕ → Bool,
      ∃ L : R, ∀ n, digitSum x ε n ≡ L [SMOD (I ^ n • ⊤ : Submodule R R)] := by
    intro ε
    refine IsPrecomplete.prec' (fun n => digitSum x ε n) ?_
    intro m n hmn
    rw [SModEq.sub_mem, hsmul]
    have h := Submodule.neg_mem (I ^ m) (digitSum_sub_mem hx ε hmn)
    simpa using h
  choose L hL using hex
  have hinj : Function.Injective L := by
    intro ε δ hεδ
    by_contra hne
    have hex' : ∃ n, ε n ≠ δ n := by
      by_contra h
      exact hne (funext (by simpa using not_exists.mp h))
    set n := Nat.find hex' with hn
    have hlt : ∀ k, k < n → ε k = δ k := fun k hk => not_not.mp (Nat.find_min hex' hk)
    have hdiff : ε n ≠ δ n := Nat.find_spec hex'
    have hsum : digitSum x ε (n + 1) - digitSum x δ (n + 1)
        = cond (ε n) (x ^ n) 0 - cond (δ n) (x ^ n) 0 := by
      rw [digitSum_def, digitSum_def, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
      have hzero : ∑ k ∈ Finset.range n,
          (cond (ε k) (x ^ k) 0 - cond (δ k) (x ^ k) (0 : R)) = 0 :=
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
    cases hb : ε n
    · have hb' : δ n = true := by
        cases hc : δ n
        · exact absurd (hb.trans hc.symm) hdiff
        · rfl
      simp only [hb, hb', Bool.cond_false, Bool.cond_true, zero_sub] at hmem
      simpa using Submodule.neg_mem _ hmem
    · have hb' : δ n = false := by
        cases hc : δ n
        · rfl
        · exact absurd (hb.trans hc.symm) hdiff
      simp only [hb, hb', Bool.cond_false, Bool.cond_true, sub_zero] at hmem
      exact hmem
  have hinj' : Function.Injective (fun z : ULift.{u} (ℕ → Bool) => L z.down) :=
    fun a b hab => ULift.ext (hinj hab)
  simpa using Cardinal.mk_le_of_injective hinj'

end Uncountable

section DVR

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- **A complete discrete valuation ring is uncountable** (`𝔠 ≤ #R`).  Take `x` a uniformizer:
`maximalIdeal R ^ n = (x ^ n)`, and `x ^ n ∈ (x ^ (n+1))` would make `x` a unit. -/
theorem continuum_le_mk_of_isAdicComplete_of_isDiscreteValuationRing
    (h : IsAdicComplete (maximalIdeal R) R) : Cardinal.continuum ≤ #R := by
  obtain ⟨x, hirr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hspan : maximalIdeal R = Ideal.span {x} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer x).mp hirr
  have hpre := h.toIsPrecomplete
  refine continuum_le_mk_of_isPrecomplete (I := maximalIdeal R) (x := x) ?_ ?_
  · rw [hspan]; exact Ideal.mem_span_singleton_self x
  · intro n hn
    rw [hspan, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hn
    obtain ⟨c, hc⟩ := hn
    have hx0 : x ≠ 0 := hirr.ne_zero
    have hone : (1 : R) = x * c := by
      refine mul_left_cancel₀ (pow_ne_zero n hx0) ?_
      calc x ^ n * 1 = x ^ n := mul_one _
        _ = x ^ (n + 1) * c := hc
        _ = x ^ n * (x * c) := by ring
    exact hirr.not_isUnit ⟨⟨x, c, hone.symm, by rw [mul_comm]; exact hone.symm⟩, rfl⟩

/-- A **countable** discrete valuation ring is not complete local (`PROP_000143` fails). -/
theorem not_P_143_of_countable [Countable R] : ¬ P_143 R := by
  intro hP
  obtain ⟨_, _, hcomplete⟩ := hP
  have hle := continuum_le_mk_of_isAdicComplete_of_isDiscreteValuationRing R hcomplete
  exact absurd (Cardinal.mk_le_aleph0 (α := R))
    (not_le.mpr (lt_of_lt_of_le Cardinal.aleph0_lt_continuum hle))

/-- **A countable commutative ring is never a complete discrete valuation ring.**  No DVR
hypothesis is needed on `R` here: `P_161` supplies its own. -/
theorem not_P_161_of_countable' (S : Type u) [CommRing S] [Countable S] : ¬ P_161 S := by
  intro hP
  obtain ⟨_, _, _, hcomplete⟩ := hP
  have hle := continuum_le_mk_of_isAdicComplete_of_isDiscreteValuationRing S hcomplete
  exact absurd (Cardinal.mk_le_aleph0 (α := S))
    (not_le.mpr (lt_of_lt_of_le Cardinal.aleph0_lt_continuum hle))

end DVR

end DartLean
