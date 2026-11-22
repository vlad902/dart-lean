module

public import DartLean.Slop.Socle.LoewyLength

@[expose] public section

universe u

namespace DartLean

/-! # Loewy length of a semilocal ring is the nilpotency index of `J(R)`

For `R` with `R ⧸ J(R)` semisimple, the Loewy series of `_R R` is the series of annihilators of
the powers of the radical: `Loewy_k(R) = {x | J^k x = 0}`.  Hence `loewyLengthLeft R ≤ n ↔ J^n = 0`.
-/

/-- The `J`-torsion submodule of a module: `{y | J y = 0}`. -/
def jacobsonTorsion (R : Type u) (Q : Type*) [Ring R] [AddCommGroup Q] [Module R Q] :
    Submodule R Q where
  carrier := {y | ∀ j ∈ Ring.jacobson R, j • y = 0}
  zero_mem' _ _ := smul_zero _
  add_mem' ha hb j hj := by rw [smul_add, ha j hj, hb j hj, add_zero]
  smul_mem' c y hy j hj := by
    rw [← mul_smul]
    exact hy (j * c) (Ideal.mul_mem_right c _ hj)

section

variable {R : Type u} [Ring R] [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
  {Q : Type*} [AddCommGroup Q] [Module R Q]

/-- **Over a semilocal ring the socle of a module is its `J`-torsion.** -/
theorem socle_eq_jacobsonTorsion : TauCeti.socle R Q = jacobsonTorsion R Q := by
  apply le_antisymm
  · refine TauCeti.socle_le fun m hm => ?_
    intro y hy j hj
    have h := Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator R m hj) ⟨y, hy⟩
    simpa [Subtype.ext_iff] using h
  · have hT : Module.IsTorsionBySet R (jacobsonTorsion R Q) (Ring.jacobson R : Set R) := by
      intro y ⟨j, hj⟩
      exact Subtype.ext (y.property j hj)
    let _ := hT.module
    have : IsSemisimpleModule R (jacobsonTorsion R Q) :=
      hT.isSemisimpleModule_iff.mp inferInstance
    exact TauCeti.le_socle_iff_isSemisimpleModule.mpr this

/-- The Loewy series of `_R R` consists of the annihilators of the powers of `J(R)`. -/
theorem mem_loewySeries_nat_iff (k : ℕ) {x : R} :
    x ∈ loewySeries R R k ↔ ∀ a ∈ Ring.jacobson R ^ k, a * x = 0 := by
  induction k generalizing x with
  | zero =>
    rw [Nat.cast_zero, loewySeries_zero, Submodule.pow_zero, Ideal.one_eq_top, Submodule.mem_bot]
    exact ⟨fun h a _ => by simp [h], fun h => by simpa using h 1 Submodule.mem_top⟩
  | succ k ih =>
    rw [loewySeries_natCast_succ, mem_socleSucc, socle_eq_jacobsonTorsion]
    change (∀ j ∈ Ring.jacobson R, j • Submodule.Quotient.mk x = 0) ↔ _
    simp only [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero, ih]
    constructor
    · intro h a ha
      rw [Submodule.pow_succ] at ha
      refine Submodule.mul_induction_on ha (fun a ha j hj => ?_) (fun a b ha hb => ?_)
      · rw [mul_assoc]; exact h j hj a ha
      · rw [add_mul, ha, hb, add_zero]
    · intro h j hj a ha
      rw [← mul_assoc]
      exact h (a * j) (by
        rw [Submodule.pow_succ]; exact Submodule.mul_mem_mul ha hj)

/-- **Semilocal rings: left Loewy length `≤ n` iff `J(R)^n = 0`.** -/
theorem loewyLengthLeft_le_nat_iff (n : ℕ) :
    loewyLengthLeft R ≤ n ↔ Ring.jacobson R ^ n = ⊥ := by
  rw [loewyLength_le_nat_iff, eq_top_iff, eq_bot_iff]
  constructor
  · intro h a ha
    have := (mem_loewySeries_nat_iff n).1 (h (Submodule.mem_top (x := 1))) a ha
    simpa using this
  · intro h x _
    rw [mem_loewySeries_nat_iff]
    intro a ha
    rw [(Submodule.mem_bot R).1 (h ha), zero_mul]

end

theorem loewyLengthRight_le_nat_iff_of_finite {R : Type u} [Ring R] [Finite R] (n : ℕ) :
    loewyLengthRight R ≤ n ↔ Ring.jacobson R ^ n = ⊥ := by
  have : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    IsSemiprimaryRing.isSemisimpleRing
  rw [loewyLengthRight, loewyLengthLeft_le_nat_iff, eq_bot_iff, eq_bot_iff]
  constructor
  · intro h a ha
    have := h (x := MulOpposite.op a)
      ((TauCeti.Ring.op_mem_jacobson_mulOpposite_pow_iff).2 ha)
    exact MulOpposite.op_injective (by simpa using this)
  · intro h a ha
    obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
    have := h ((TauCeti.Ring.op_mem_jacobson_mulOpposite_pow_iff).1 ha)
    simp [Submodule.mem_bot] at this ⊢
    simp [this]

theorem loewyLengthLeft_le_nat_iff_of_finite {R : Type u} [Ring R] [Finite R] (n : ℕ) :
    loewyLengthLeft R ≤ n ↔ Ring.jacobson R ^ n = ⊥ :=
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsSemiprimaryRing.isSemisimpleRing
  loewyLengthLeft_le_nat_iff n

theorem withTop_eq_succ_of_le_of_not_le {x : WithTop Ordinal.{u}} {n : ℕ}
    (h1 : x ≤ ((n + 1 : ℕ) : WithTop Ordinal.{u})) (h2 : ¬ x ≤ (n : WithTop Ordinal.{u})) :
    x = ((n + 1 : ℕ) : WithTop Ordinal.{u}) := by
  induction x using WithTop.recTopCoe with
  | top => exact absurd h1 (by simp)
  | coe α =>
    have h1' : α ≤ ((n + 1 : ℕ) : Ordinal.{u}) := by exact_mod_cast h1
    have h2' : ¬ α ≤ (n : Ordinal.{u}) := by exact_mod_cast h2
    have : α = ((n + 1 : ℕ) : Ordinal.{u}) := by
      refine le_antisymm h1' ?_
      rw [Nat.cast_succ, ← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt (not_le.1 h2')
    rw [this]; rfl

/-- **Loewy length of a finite ring** (left): if `J^(n+1) = 0 ≠ J^n` then it is `n + 1`. -/
theorem loewyLengthLeft_eq_succ_of_finite {R : Type u} [Ring R] [Finite R] {n : ℕ}
    (h1 : Ring.jacobson R ^ (n + 1) = ⊥) (h2 : Ring.jacobson R ^ n ≠ ⊥) :
    loewyLengthLeft R = ((n + 1 : ℕ) : WithTop Ordinal.{u}) :=
  withTop_eq_succ_of_le_of_not_le ((loewyLengthLeft_le_nat_iff_of_finite _).2 h1)
    (fun h => h2 ((loewyLengthLeft_le_nat_iff_of_finite _).1 h))

/-- **Loewy length of a finite ring** (right). -/
theorem loewyLengthRight_eq_succ_of_finite {R : Type u} [Ring R] [Finite R] {n : ℕ}
    (h1 : Ring.jacobson R ^ (n + 1) = ⊥) (h2 : Ring.jacobson R ^ n ≠ ⊥) :
    loewyLengthRight R = ((n + 1 : ℕ) : WithTop Ordinal.{u}) :=
  withTop_eq_succ_of_le_of_not_le ((loewyLengthRight_le_nat_iff_of_finite _).2 h1)
    (fun h => h2 ((loewyLengthRight_le_nat_iff_of_finite _).1 h))

theorem loewyLengthLeft_eq_two_of_finite {R : Type u} [Ring R] [Finite R]
    (h1 : Ring.jacobson R ^ 2 = ⊥) (h2 : Ring.jacobson R ≠ ⊥) : loewyLengthLeft R = 2 := by
  have := loewyLengthLeft_eq_succ_of_finite (R := R) (n := 1) h1 (by rwa [Submodule.pow_one])
  simpa using this

theorem loewyLengthRight_eq_two_of_finite {R : Type u} [Ring R] [Finite R]
    (h1 : Ring.jacobson R ^ 2 = ⊥) (h2 : Ring.jacobson R ≠ ⊥) : loewyLengthRight R = 2 := by
  have := loewyLengthRight_eq_succ_of_finite (R := R) (n := 1) h1 (by rwa [Submodule.pow_one])
  simpa using this

theorem loewyLengthLeft_eq_three_of_finite {R : Type u} [Ring R] [Finite R]
    (h1 : Ring.jacobson R ^ 3 = ⊥) (h2 : Ring.jacobson R ^ 2 ≠ ⊥) : loewyLengthLeft R = 3 := by
  have := loewyLengthLeft_eq_succ_of_finite (R := R) (n := 2) h1 h2
  simpa using this

theorem loewyLengthRight_eq_three_of_finite {R : Type u} [Ring R] [Finite R]
    (h1 : Ring.jacobson R ^ 3 = ⊥) (h2 : Ring.jacobson R ^ 2 ≠ ⊥) : loewyLengthRight R = 3 := by
  have := loewyLengthRight_eq_succ_of_finite (R := R) (n := 2) h1 h2
  simpa using this

end DartLean
