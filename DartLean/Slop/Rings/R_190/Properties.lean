module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_190.Opposite
public import DartLean.Slop.Rings.R_190.Subsets
public import DartLean.Slop.ChainConditions.SemiNoetherianLocalSeparated
public import DartLean.Slop.RingProperties.P_178.MetaRefutations
public import DartLean.Slop.RingProperties.P_45.Def

@[expose] public section

/-! # `R_190`: ring-property facts

Proofs of `P_m` facts about `R_190` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

variable {prm : R_190.Param}

/-- **`PROP_000045` (strongly π-regular) holds for `RING_000190`** (DART `has_on_left = true`).

`R_190` is local with nil Jacobson radical: `augQ_190 : R ↠ ℚ(X)` has nil kernel
(`isNilpotent_of_augQ_eq_zero_190`).  So each `x` is either a unit — take `n = 1`, `y = x⁻¹`,
and `x = x²·x⁻¹` — or lies in the kernel and is nilpotent, in which case `xⁿ = 0 = xⁿ⁺¹·0`.

This is the corrected Rowen/Cedó–Rowen statement (F. Cedó and L. H. Rowen, *Addendum to
"Examples of semiperfect rings"*, Israel J. Math. **107** (1998) 343–348), which DART's data
matches. -/
@[dart_ring_property]
theorem P_45_R_190 (prm : R_190.Param) : P_45 (R_190 prm) := by
  intro x
  by_cases hx : augQ_190 prm x = 0
  · obtain ⟨m, hm⟩ := isNilpotent_of_augQ_eq_zero_190 hx
    refine ⟨m + 1, 0, Nat.succ_pos m, ?_⟩
    rw [pow_succ, hm, zero_mul, mul_zero]
  · obtain ⟨u, hu⟩ := isUnit_of_augQ_ne_zero_190 hx
    refine ⟨1, (↑u⁻¹ : (R_190 prm)), Nat.one_pos, ?_⟩
    rw [pow_one, show (1 : ℕ) + 1 = 2 from rfl, pow_two, ← hu, mul_assoc,
      Units.mul_inv, mul_one]

end

section

variable {prm : R_190.Param}

/-- The involution on `R_190` given by the reversal `rev_190` of `Opposite.lean` (`a ↔ b`,
products reversed, `ℚ(X)` fixed). -/
@[instance_reducible]
noncomputable def R_190.starRing (prm : R_190.Param) : StarRing (R_190 prm) where
  star := rev_190
  star_involutive := rev_190_rev
  star_mul := rev_190_mul
  star_add := rev_190_add

/-- `RING_000190` is involutive (`PROP_000163`): `rev_190` is an additive anti-automorphism of
order two (Rowen's relator set is stable under reversal with `A ↔ B`). -/
@[dart_ring_property]
theorem P_163_R_190 (prm : R_190.Param) : P_163 (R_190 prm) :=
  ⟨R_190.starRing prm⟩

end

section

variable {prm : R_190.Param}

/-- **`PROP_000176` (semi-Noetherian) holds on the left for `RING_000190`** (Rowen's ring).
`R_190` is local, and the letter-length filtration `F190 n` of the normal form is a separated
`J`-filtration of left ideals (`J = (a, b)` raises letter length), so the local
separated-filtration criterion (C4) applies. -/
@[dart_ring_property]
theorem P_176_left_R_190 (prm : R_190.Param) : P_176.left (R_190 prm) := by
  have : IsLocalRing (R_190 prm) := P_23_R_190 prm
  exact SemiNoetherianLocalSeparated.P_176_left_of_isLocalRing_of_filtration (F190 prm) (F190_zero prm)
    (fun n a ha b hb => mul_mem_F190_succ
      (by have := ha; rwa [R_190_jacobson_eq, RingHom.mem_ker] at this) hb)
    (fun x hx => eq_zero_of_forall_mem_F190 hx)

end

section

variable {prm : R_190.Param}

/-- **`PROP_000178` (subdirectly irreducible) fails for `RING_000190`** (Rowen's ring).
`K190 n = {x | x R ⊆ F190 n}` (normal forms of letter length `≥ n`) is a two-sided ideal
containing the nonzero block power `β_{n+2}^{n+1}`, and `⋂ K190 n ⊆ ⋂ F190 n = 0`. -/
@[dart_ring_property]
theorem not_P_178_R_190 (prm : R_190.Param) : ¬ P_178 (R_190 prm) :=
  SubdirectlyIrreducibleChain.not_P_178 (K190 prm)
    (fun n h => by
      obtain ⟨x, hx0, hx⟩ := exists_ne_zero_mem_K190 prm n
      rw [h] at hx
      exact hx0 ((TwoSidedIdeal.mem_bot _).mp hx))
    (fun f hf => by
      by_contra hc
      push Not at hc
      exact hf (eq_zero_of_forall_mem_F190 fun n => by
        simpa using (mem_K190 prm).mp (hc n) 1))

end

end DartLean
