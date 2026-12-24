module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.Regular.BiregularPatching
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingTheorems.T_100036
public import DartLean.Slop.RingTheorems.T_102273.Descent

@[expose] public section

universe u

namespace DartLean

/-! # `T_102613` — a prime ring of classical Krull dimension `0` is simple

**Statement.** `P_9 R` (prime) and `ringClassicalKrullDim R = 0` (`DIM_000001 = 0`) imply `P_3 R`
(simple).  Indeed `0` is a prime two-sided ideal, and in Krull dimension `0`
every prime ideal is maximal among prime two-sided ideals, so `⊥` is the only prime two-sided
ideal.  If a proper two-sided ideal `I ≠ ⊥` existed, a maximal two-sided ideal `M ⊇ I` would be
prime (here `mem_or_mem_of_isCoatom`), contradicting uniqueness of `⊥`.

**Equivalence.**  A simple ring is prime
(`isPrimeIdeal_bot_of_isSimpleRing`, proving `P_9`) and has classical Krull dimension `0`
(`ringClassicalKrullDim_eq_zero_of_isSimpleRing`, `T_100154`), giving the converse.
The zero ring is excluded automatically: `ringClassicalKrullDim R = 0` forces `Nontrivial R`
(`nontrivial_of_ringClassicalKrullDim_ne_bot`).

**Citation.** No published source is known: the implication is an immediate consequence of the
standard fact that a maximal two-sided ideal is prime and that `dim = 0` makes `⊥` maximal.

**Sidedness.** `P_9`, `P_3` and `DIM_000001` are all symmetric, hence the row is symmetric. -/

variable {R : Type u} [Ring R]

/-- The forward direction of `T_102613`: a prime ring of classical Krull dimension `0` is
simple. -/
theorem T_102613_imp (h : P_9 R ∧ ringClassicalKrullDim R = 0) : P_3 R := by
  rcases h with ⟨hprime, hdim⟩
  have hnt : Nontrivial R :=
    nontrivial_of_ringClassicalKrullDim_ne_bot (by rw [hdim]; simp)
  have hbot : IsPrimeIdeal (⊥ : TwoSidedIdeal R) := isPrimeIdeal_bot_of_P_9 hprime
  have hdim' : Order.krullDim {P : TwoSidedIdeal R // IsPrimeIdeal P} ≤ 0 := by
    rw [ringClassicalKrullDim] at hdim
    exact hdim.le
  -- `⊥` is the only prime two-sided ideal: every other prime is above it, and all primes are
  -- maximal in dimension `0`.
  have huniq : ∀ P : TwoSidedIdeal R, IsPrimeIdeal P → P = ⊥ := by
    intro P hP
    have hbotmax := (Order.krullDim_nonpos_iff_forall_isMax.mp hdim')
      (⟨⊥, hbot⟩ : {P : TwoSidedIdeal R // IsPrimeIdeal P})
    have hle : P ≤ (⊥ : TwoSidedIdeal R) :=
      hbotmax (b := ⟨P, hP⟩) (Subtype.mk_le_mk.mpr bot_le)
    exact le_bot_iff.mp hle
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  by_contra hIt
  obtain ⟨M, hM, hIM⟩ := TwoSidedIdeal.exists_le_coatom hIt
  have hMprime : IsPrimeIdeal M :=
    ⟨hM.1, fun a b hab => DartLean.HeredOre.Descent.mem_or_mem_of_isCoatom hM hab⟩
  have hMbot : M = ⊥ := huniq M hMprime
  exact hI (le_bot_iff.mp (hMbot ▸ hIM))

/-- A simple ring is prime (`P_9`). -/
private theorem P_9_of_isSimpleRing' [IsSimpleRing R] : P_9 R := by
  intro a b hab
  have h := (isPrimeIdeal_bot_of_isSimpleRing (R := R)).2 a b (fun r => by
    simpa using hab r)
  simpa using h

/-- **T_102613** (strengthened to an equivalence): a ring is simple if and only if it is prime
and has classical Krull dimension `0`. -/
@[dart_ring_theorem]
theorem T_102613 : P_9 R ∧ ringClassicalKrullDim R = 0 ↔ P_3 R := by
  constructor
  · exact T_102613_imp
  · intro hsimple
    have : IsSimpleRing R := hsimple
    exact ⟨P_9_of_isSimpleRing', ringClassicalKrullDim_eq_zero_of_isSimpleRing R⟩

end DartLean
