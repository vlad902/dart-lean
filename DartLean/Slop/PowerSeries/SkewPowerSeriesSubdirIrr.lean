module

public import DartLean.Slop.RingProperties.P_178.MetaRefutations
public import DartLean.Slop.PowerSeries.SkewPowerSeries

/-! # Skew power series are not subdirectly irreducible

Namespace `SkewPowerSeries`: `orderIdeal σ n` (two-sided ideal of `x`-order `≥ n`), `not_P_178` (`¬
P_178 (SkewPowerSeries A σ)`, `A` nontrivial), `not_P_178_subring` (any subring containing the
single-coefficient series `δ_n`).
-/

@[expose] public section

namespace DartLean

namespace SkewPowerSeries

/-- The two-sided ideal of skew power series of `x`-order `≥ n`. -/
noncomputable def orderIdeal {A : Type*} [Ring A] (σ : A →+* A) (n : ℕ) :
    TwoSidedIdeal (SkewPowerSeries A σ) := TwoSidedIdeal.mk'
  {g | ∀ i < n, g.coeff i = 0} (fun i _ => by simp)
  (fun hx hy i hi => by simp [hx i hi, hy i hi]) (fun hx i hi => by simp [hx i hi])
  (fun {x y} hy i hi => by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hy p.2 (by have := Finset.mem_antidiagonal.mp hp; omega), mul_zero])
  (fun {x y} hx i hi => by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hx p.1 (by have := Finset.mem_antidiagonal.mp hp; omega), _root_.iterate_map_zero, zero_mul])

/-- **A skew power series ring over a nontrivial ring is not subdirectly irreducible**: the ideals
of `x`-order `≥ n` are nonzero (they contain `xⁿ`) with zero intersection. -/
theorem not_P_178 {A : Type*} [Ring A] [Nontrivial A] (σ : A →+* A) :
    ¬ P_178 (SkewPowerSeries A σ) := by
  refine SubdirectlyIrreducibleChain.not_P_178 (orderIdeal σ) (fun n h0 => ?_) (fun f hf => ?_)
  · have hmem : (⟨fun i => if i = n then 1 else 0⟩ : SkewPowerSeries A σ) ∈ orderIdeal σ n :=
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun i hi => by simp [Nat.ne_of_lt hi]
    rw [h0, TwoSidedIdeal.mem_bot] at hmem
    simpa using congrArg (fun g : SkewPowerSeries A σ => g.coeff n) hmem
  · obtain ⟨d, hd⟩ := exists_coeff_ne_zero hf
    exact ⟨d + 1, fun h => hd (((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp h) d d.lt_succ_self)⟩

/-- **A subring of a skew power series ring containing all the monomials `xⁿ` (more precisely the
series with a single coefficient `1`) is not subdirectly irreducible**: pull back the `x`-order
ideals. -/
theorem not_P_178_subring {A : Type*} [Ring A] [Nontrivial A] (σ : A →+* A)
    (B : Subring (SkewPowerSeries A σ))
    (hB : ∀ n, (⟨fun i => if i = n then 1 else 0⟩ : SkewPowerSeries A σ) ∈ B) :
    ¬ P_178 B := by
  refine SubdirectlyIrreducibleChain.not_P_178
    (fun n => (orderIdeal σ n).comap B.subtype) (fun n h0 => ?_) (fun f hf => ?_)
  · have hmem : (⟨_, hB n⟩ : B) ∈ (orderIdeal σ n).comap B.subtype := by
      rw [TwoSidedIdeal.mem_comap]
      exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun i hi => by simp [Nat.ne_of_lt hi]
    rw [h0, TwoSidedIdeal.mem_bot] at hmem
    simpa using congrArg (fun g : B => (g : SkewPowerSeries A σ).coeff n) hmem
  · obtain ⟨d, hd⟩ := exists_coeff_ne_zero (show (f : SkewPowerSeries A σ) ≠ 0 from
      fun h => hf (Subtype.ext h))
    refine ⟨d + 1, fun h => hd ?_⟩
    rw [TwoSidedIdeal.mem_comap] at h
    exact ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp h) d d.lt_succ_self

end SkewPowerSeries

end DartLean
