module

public import DartLean.Slop.Rings.R_139.Def
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Rings.R_139.Subsets
public import DartLean.Slop.ChainConditions.FiniteRingLength
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

theorem R_139_natCard_eq : Nat.card R_139 = 64 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- `DIM_000003`, as a cardinal. -/
@[dart_ring_fact]
theorem R_139_card_eq : Cardinal.mk R_139 = 64 := by
  rw [← Nat.cast_card, R_139_natCard_eq]
  norm_cast

@[dart_ring_fact]
theorem R_139_krullDim_eq : ringClassicalKrullDim R_139 = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine le_antisymm ?_ Order.krullDim_nonneg
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff]
  exact Ring.KrullDimLE.mk₀ fun P hP ↦ IsArtinianRing.isMaximal_of_isPrime P

theorem R_139_mem_jacobson_iff (x : R_139) :
    x ∈ Ring.jacobson R_139 ↔ (TrivSqZeroExt.fst x).val % 2 = 0 := by
  simpa using Set.ext_iff.mp R_139_jacobson_eq x

/-- `J(R_139)^4 = 0`: the powers of `J` are cut out by congruence conditions on the two
coordinates `a + bX`. -/
theorem R_139_jacobson_pow_four : Ring.jacobson R_139 ^ 4 = ⊥ := by
  have step2 : ∀ a b : R_139, (TrivSqZeroExt.fst a).val % 2 = 0 → (TrivSqZeroExt.fst b).val % 2 = 0 →
      (TrivSqZeroExt.fst (a * b)).val % 4 = 0 ∧ (TrivSqZeroExt.snd (a * b)).val % 2 = 0 := by
    decide +kernel
  have add2 : ∀ x y : R_139, ((TrivSqZeroExt.fst x).val % 4 = 0 ∧ (TrivSqZeroExt.snd x).val % 2 = 0) →
      ((TrivSqZeroExt.fst y).val % 4 = 0 ∧ (TrivSqZeroExt.snd y).val % 2 = 0) →
      ((TrivSqZeroExt.fst (x + y)).val % 4 = 0 ∧ (TrivSqZeroExt.snd (x + y)).val % 2 = 0) := by
    decide +kernel
  have step3 : ∀ a b : R_139, ((TrivSqZeroExt.fst a).val % 4 = 0 ∧ (TrivSqZeroExt.snd a).val % 2 = 0) →
      (TrivSqZeroExt.fst b).val % 2 = 0 →
      ((TrivSqZeroExt.fst (a * b)).val = 0 ∧ (TrivSqZeroExt.snd (a * b)).val % 4 = 0) := by
    decide +kernel
  have add3 : ∀ x y : R_139, ((TrivSqZeroExt.fst x).val = 0 ∧ (TrivSqZeroExt.snd x).val % 4 = 0) →
      ((TrivSqZeroExt.fst y).val = 0 ∧ (TrivSqZeroExt.snd y).val % 4 = 0) →
      ((TrivSqZeroExt.fst (x + y)).val = 0 ∧ (TrivSqZeroExt.snd (x + y)).val % 4 = 0) := by
    decide +kernel
  have step4 : ∀ a b : R_139, ((TrivSqZeroExt.fst a).val = 0 ∧ (TrivSqZeroExt.snd a).val % 4 = 0) →
      (TrivSqZeroExt.fst b).val % 2 = 0 → a * b = 0 := by
    decide +kernel
  have h2 : ∀ x ∈ Ring.jacobson R_139 ^ 2,
      (TrivSqZeroExt.fst x).val % 4 = 0 ∧ (TrivSqZeroExt.snd x).val % 2 = 0 := fun x hx =>
    mem_pow_succ_induction (k := 1) add2
      (fun a ha b hb => step2 a b ((R_139_mem_jacobson_iff a).1 (mem_pow_one.1 ha))
        ((R_139_mem_jacobson_iff b).1 hb)) hx
  have h3 : ∀ x ∈ Ring.jacobson R_139 ^ 3,
      (TrivSqZeroExt.fst x).val = 0 ∧ (TrivSqZeroExt.snd x).val % 4 = 0 := fun x hx =>
    mem_pow_succ_induction (k := 2) add3
      (fun a ha b hb => step3 a b (h2 a ha) ((R_139_mem_jacobson_iff b).1 hb)) hx
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  exact mem_pow_succ_induction (k := 3) (P := fun x => x = 0)
    (fun x y hx hy => by rw [hx, hy, add_zero])
    (fun a ha b hb => step4 a b (h3 a ha) ((R_139_mem_jacobson_iff b).1 hb)) hx

theorem R_139_jacobson_pow_three_ne_bot : Ring.jacobson R_139 ^ 3 ≠ ⊥ := by
  intro h
  have h2 : (TrivSqZeroExt.inl (2 : ZMod 8) : R_139) ∈ Ring.jacobson R_139 :=
    (R_139_mem_jacobson_iff _).2 (by decide)
  have hε : (TrivSqZeroExt.inr (1 : ZMod 8) : R_139) ∈ Ring.jacobson R_139 :=
    (R_139_mem_jacobson_iff _).2 (by decide)
  have hmem : (TrivSqZeroExt.inl (2 : ZMod 8) * TrivSqZeroExt.inl 2 * TrivSqZeroExt.inr 1 : R_139) ∈
      Ring.jacobson R_139 ^ 3 :=
    mul_mem_pow_succ (k := 2) (mul_mem_pow_succ (k := 1) (mem_pow_one.2 h2) h2) hε
  rw [h, Submodule.mem_bot] at hmem
  revert hmem
  decide +kernel

/-- **DART's `DIM_000007` for `RING_000139`**, left: Loewy length `4` (`J⁴ = 0 ≠ J³`). -/
@[dart_ring_fact]
theorem R_139_loewyLength_eq : loewyLengthLeft R_139 = 4 := by
  have := loewyLengthLeft_eq_succ_of_finite (R := R_139) (n := 3)
    (by simpa using R_139_jacobson_pow_four) R_139_jacobson_pow_three_ne_bot
  simpa using this

/-- **DART's `DIM_000002` for `RING_000139`** (composition length): `6`, since `|R| = 2^6` and the
only simple module is the residue field `𝔽₂`. -/
@[dart_ring_fact]
theorem R_139_length_eq : Module.length R_139 R_139 = 6 := by
  have hB : ∀ r : R_139, r * r - r ∈ Ring.jacobson R_139 := by
    intro r
    rw [R_139_mem_jacobson_iff]
    revert r; decide
  exact length_self_eq_of_boolean hB (R_139_natCard_eq.trans (by norm_num))

end DartLean
