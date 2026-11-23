module

public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Rings.R_139.Def
public import DartLean.Slop.Radicals.FiniteRingData

@[expose] public section

namespace DartLean

/-! # DART's `SUBSET_000007` (right socle) for `RING_000139` = `ℤ[X]/(X², 8)`

`Def.lean` computes the left socle (`R_139_socle_eq : socle R_139 = (4X) = {0, 4X}`), which is
DART's `SUBSET_000008`.  DART records the same two-element set for the **right** socle; `R_139`
is commutative, so this is the `op`-image of the left socle
(`socle_op_eq_span_op`, `DartLean/Slop/Socle/SubsetsOpposite.lean`). -/

/-- **The socle of `ℤ[X]/(X², 8)` is `(4X) = {0, 4X}`**, matching DART's
`SUBSET_000007`/`SUBSET_000008` for `RING_000139`. -/
@[dart_ring_fact]
theorem R_139_socle_eq : Ring.socle R_139 = Ideal.span {s_139} := by
  rw [socle_eq_sSup_atoms]
  refine le_antisymm (sSup_le fun p hp ↦ ?_) (le_sSup isAtom_span_s_139)
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ p, a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hp.1 (le_bot_iff.mp fun x hx ↦ by simpa using hcon x hx)
  obtain ⟨r, hr⟩ := exists_mul_eq_s_139 a ha0
  have hs : s_139 ∈ p := hr ▸ Ideal.mul_mem_left _ _ ha
  have hle : Ideal.span {s_139} ≤ p := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hs)
  rcases (hp.le_iff).mp hle with h | h
  · exact absurd h span_s_139_ne_bot
  · exact h.ge

/-! ### Elementwise subsets of `ℤ[X]/(X², 8)`

An element is `a + bX` with `a, b ∈ ℤ/8`.  `R_139` is local with residue field `𝔽₂`, so
everything is governed by the parity of the constant term `a = TrivSqZeroExt.fst`. -/

/-- **Units** of `ℤ[X]/(X², 8)`: the elements with odd constant term. -/
@[dart_ring_fact]
theorem R_139_units_eq : units R_139 = {x | (TrivSqZeroExt.fst x).val % 2 = 1} := by
  ext x
  exact (R_139_isUnit_iff x).trans (ZMod8_isUnit_iff _)

/-- **Jacobson radical** (`R_139` is local): the elements with even constant term. -/
@[dart_ring_fact]
theorem R_139_jacobson_eq :
    (Ring.jacobson R_139 : Set R_139) = {x | (TrivSqZeroExt.fst x).val % 2 = 0} := by
  ext x
  rw [SetLike.mem_coe, IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  have := Set.ext_iff.mp R_139_units_eq x
  simp only [units, Set.mem_ofPred_eq] at this ⊢
  rw [this]
  omega

/-- **The maximal ideal** (`SUBSET_000010`): the elements with even constant term. -/
@[dart_ring_fact]
theorem R_139_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal R_139 : Set R_139) = {x | (TrivSqZeroExt.fst x).val % 2 = 0} := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_139_jacobson_eq

/-- **The singular ideal** (`SUBSET_000006`): the elements with even constant term, i.e. `J`. -/
@[dart_ring_fact]
theorem R_139_singularIdeal_eq :
    (singularIdeal R_139 : Set R_139) = {x | (TrivSqZeroExt.fst x).val % 2 = 0} := by
  ext x
  rw [SetLike.mem_coe, mem_singularIdeal_iff_forall, Set.mem_ofPred_eq]
  revert x
  decide +kernel

end DartLean
