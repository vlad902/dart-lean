module

public import DartLean.Slop.Rings.R_56.Basic
public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.Rings.R_56.JacobsonKernel
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Triangular.TriangularJacobson
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Idealization.TrivialExtension

@[expose] public section

namespace DartLean

universe u

open R_56

/-! # Socles and singular ideals of `RING_000056` (`SUB_5`–`SUB_8`)

`R = S ⋉ D` with `S = D ⊗_F F(x)` a simple domain, `D` a faithful left `S`-module and a simple
right `S`-module.  The left socle is `0` (`R_56_socle_eq`).  The
square-zero ideal `0 ⊕ D` is the right socle and is essential on the right (`socle_op_eq_sqZeroOp`,
`isEssential_socle_op` in `DartLean/Slop/Idealization/TrivialExtension.lean`), so the right singular ideal is its left
annihilator, again `0 ⊕ D`.  On the left, `0 ⊕ D` is an essential left
ideal killing itself, so `0 ⊕ D ⊆ Z(_R R)`; and `Z(_R R) ∩ S` is a two-sided ideal of the simple
ring `S` not containing `1`, hence `0`. -/

variable (prm : R_56.Param.{u})

/-- **`SUB_7` (right socle) for `RING_000056`**: the square-zero ideal `0 ⊕ D`. -/
theorem R_56_mem_socle_op_iff (X : (R_56 prm)ᵐᵒᵖ) :
    X ∈ Ring.socle (R_56 prm)ᵐᵒᵖ ↔ TrivSqZeroExt.fst X.unop = 0 := by
  change X ∈ Ring.socle (TrivSqZeroExt (S prm) prm.D)ᵐᵒᵖ ↔ _
  rw [socle_op_eq_sqZeroOp (isSimpleModule_op_D prm), mem_sqZeroOp]

/-- `Ring.socle (R_56 prm)ᵐᵒᵖ` as a set (`R_56_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_56_socle_op_eq :
    (Ring.socle (R_56 prm)ᵐᵒᵖ : Set ((R_56 prm)ᵐᵒᵖ)) =
      {X : (R_56 prm)ᵐᵒᵖ | TrivSqZeroExt.fst X.unop = 0} :=
  Set.ext fun y => R_56_mem_socle_op_iff (X := y)

/-- **`SUB_8` (left socle) for `RING_000056`**: `{0}`. -/
@[dart_ring_fact]
theorem R_56_socle_eq : Ring.socle (R_56 prm) = ⊥ := by
  rw [Ring.socle_def, sSup_eq_bot]
  intro I hI
  exact absurd hI (R_56.not_isSimpleModule prm I)

/-- **`SUB_5` (right singular ideal) for `RING_000056`**: the square-zero ideal `0 ⊕ D`. -/
theorem R_56_mem_singularIdeal_op_iff (X : (R_56 prm)ᵐᵒᵖ) :
    X ∈ singularIdeal (R_56 prm)ᵐᵒᵖ ↔ TrivSqZeroExt.fst X.unop = 0 := by
  change X ∈ singularIdeal (TrivSqZeroExt (S prm) prm.D)ᵐᵒᵖ ↔ _
  rw [mem_singularIdeal_iff_of_isEssential_socle (isEssential_socle_op (isSimpleModule_op_D prm)),
    socle_op_eq_sqZeroOp (isSimpleModule_op_D prm)]
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective X
  rw [MulOpposite.unop_op]
  constructor
  · intro h
    have hw : ∀ w : prm.D, x.fst • w = 0 := fun w => by
      have := h (MulOpposite.op (TrivSqZeroExt.inr w)) (by simp)
      rw [← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff, mul_inr] at this
      exact TrivSqZeroExt.inr_injective (this.trans (TrivSqZeroExt.inr_zero _).symm)
    exact FaithfulSMul.eq_of_smul_eq_smul (fun w => by rw [hw, zero_smul])
  · intro h Z hZ
    rw [mem_sqZeroOp] at hZ
    rw [← MulOpposite.op_unop Z, ← MulOpposite.op_mul, eq_inr_of_mem_sqZero (x := Z.unop) hZ,
      mul_inr, h, zero_smul, TrivSqZeroExt.inr_zero, MulOpposite.op_zero]

/-- `singularIdeal (R_56 prm)ᵐᵒᵖ` as a set (`R_56_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_56_singularIdeal_op_eq :
    (singularIdeal (R_56 prm)ᵐᵒᵖ : Set ((R_56 prm)ᵐᵒᵖ)) =
      {X : (R_56 prm)ᵐᵒᵖ | TrivSqZeroExt.fst X.unop = 0} :=
  Set.ext fun y => R_56_mem_singularIdeal_op_iff (X := y)

/-- `0 ⊕ D` lies in the left singular ideal: its left annihilator contains `0 ⊕ D`, which is an
essential left ideal because `D` is a faithful right `S`-module. -/
theorem R_56_inr_mem_singularIdeal (w : prm.D) :
    (TrivSqZeroExt.inr w : TrivSqZeroExt (S prm) prm.D) ∈ singularIdeal (TrivSqZeroExt (S prm) prm.D) := by
  have : FaithfulSMul (S prm)ᵐᵒᵖ prm.D := faithfulSMul_op_of_isSimpleRing
  rw [mem_singularIdeal]
  refine isEssential_of_forall_exists_smul fun y hy => ?_
  by_cases hy1 : y.fst = 0
  · refine ⟨1, by rwa [one_smul], ?_⟩
    rw [one_smul, mem_leftAnnihilator_singleton, eq_inr_of_mem_sqZero (x := y) hy1, TrivSqZeroExt.inr_mul_inr]
  · obtain ⟨m, hm⟩ := exists_op_smul_ne_zero (R := S prm) (W := prm.D) hy1
    refine ⟨TrivSqZeroExt.inr m, ?_, ?_⟩
    · rw [smul_eq_mul, inr_mul]
      exact fun h => hm (TrivSqZeroExt.inr_injective (h.trans (TrivSqZeroExt.inr_zero _).symm))
    · rw [smul_eq_mul, mem_leftAnnihilator_singleton, inr_mul, TrivSqZeroExt.inr_mul_inr]

/-- **`SUB_6` (left singular ideal) for `RING_000056`**: the square-zero ideal `0 ⊕ D`. -/
theorem R_56_mem_singularIdeal_iff (x : R_56 prm) :
    x ∈ singularIdeal (R_56 prm) ↔ TrivSqZeroExt.fst x = 0 := by
  change x ∈ singularIdeal (TrivSqZeroExt (S prm) prm.D) ↔ _
  constructor
  · intro hx
    by_contra h0
    let Z := singularIdeal (TrivSqZeroExt (S prm) prm.D)
    let I : TwoSidedIdeal (S prm) := TwoSidedIdeal.mk' {s | (TrivSqZeroExt.inl s : TrivSqZeroExt (S prm) prm.D) ∈ Z}
      (by simp only [Set.mem_ofPred_eq, TrivSqZeroExt.inl_zero]; exact Z.zero_mem)
      (fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, TrivSqZeroExt.inl_add] at ha hb ⊢
        exact Z.add_mem ha hb)
      (fun {a} ha => by
        simp only [Set.mem_ofPred_eq, TrivSqZeroExt.inl_neg] at ha ⊢
        exact Z.neg_mem ha)
      (fun {a b} hb => by
        simp only [Set.mem_ofPred_eq, TrivSqZeroExt.inl_mul] at hb ⊢
        exact Z.mul_mem_left _ _ hb)
      (fun {a b} ha => by
        simp only [Set.mem_ofPred_eq, TrivSqZeroExt.inl_mul] at ha ⊢
        exact Z.mul_mem_right _ _ ha)
    have hs : x.fst ∈ I := by
      rw [TwoSidedIdeal.mem_mk']
      change (TrivSqZeroExt.inl x.fst : TrivSqZeroExt (S prm) prm.D) ∈ Z
      have : (TrivSqZeroExt.inl x.fst : TrivSqZeroExt (S prm) prm.D) =
          (@id (TrivSqZeroExt (S prm) prm.D) x) - TrivSqZeroExt.inr x.snd :=
        TrivSqZeroExt.ext (by simp) (by simp)
      rw [this]
      exact Z.sub_mem hx (R_56_inr_mem_singularIdeal prm _)
    have hI : I = ⊤ := (eq_bot_or_eq_top I).resolve_left fun h => h0 (by
      have := h ▸ hs
      simpa using this)
    have h1 : (1 : S prm) ∈ I := by simp [hI]
    rw [TwoSidedIdeal.mem_mk'] at h1
    change (TrivSqZeroExt.inl 1 : TrivSqZeroExt (S prm) prm.D) ∈ Z at h1
    rw [TrivSqZeroExt.inl_one, mem_singularIdeal] at h1
    have hbot : leftAnnihilator {(1 : TrivSqZeroExt (S prm) prm.D)} = ⊥ := by
      ext y
      simp
    rw [hbot] at h1
    exact h1 ⊤ top_ne_bot (by simp)
  · intro h
    have : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext (by simpa using h) (by simp)
    rw [this]
    exact R_56_inr_mem_singularIdeal prm _

/-- `singularIdeal (R_56 prm)` as a set (`R_56_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_56_singularIdeal_eq :
    (singularIdeal (R_56 prm) : Set (R_56 prm)) = {x : R_56 prm | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_56_mem_singularIdeal_iff (x := y)

/-- **`SUB_1` (Jacobson radical) for `RING_000056`**: the square-zero ideal `0 ⊕ D`, since
`S = D ⊗_F F(x)` is simple, so `J(S) = 0`. -/
theorem R_56_mem_jacobson_iff (x : R_56 prm) :
    x ∈ Ring.jacobson (R_56 prm) ↔ TrivSqZeroExt.fst x = 0 := by
  change x ∈ Ring.jacobson (TrivSqZeroExt (S prm) prm.D) ↔ _
  rw [R_56.jacobson_eq_ker]
  rfl

/-- `Ring.jacobson (R_56 prm)` as a set (`R_56_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_56_jacobson_eq :
    (Ring.jacobson (R_56 prm) : Set (R_56 prm)) = {x : R_56 prm | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_56_mem_jacobson_iff (x := y)

/-- **`SUB_2` (units) for `RING_000056`**: `s + d` is a unit iff `s` is a unit of
`S = D ⊗_F F(x)`. -/
theorem R_56_mem_units_iff (x : R_56 prm) :
    x ∈ units (R_56 prm) ↔ IsUnit (TrivSqZeroExt.fst x : S prm) :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst (R := S prm) (M := prm.D)

/-- `units (R_56 prm)` as a set (`R_56_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_56_units_eq :
    (units (R_56 prm) : Set (R_56 prm)) = {x : R_56 prm | IsUnit (TrivSqZeroExt.fst x : S prm)} :=
  Set.ext fun y => R_56_mem_units_iff (x := y)

/-- **`SUB_3` (nilpotents) for `RING_000056`**: `0 ⊕ D`, as `S` is a domain. -/
@[dart_ring_fact]
theorem R_56_nilpotents_eq :
    nilpotents (R_56 prm) = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := S prm) (M := prm.D)

/-- **`SUB_11` (prime radical) for `RING_000056`**: `0 ⊕ D`. -/
theorem R_56_mem_primeRadical_iff (x : R_56 prm) :
    x ∈ primeRadical (R_56 prm) ↔ TrivSqZeroExt.fst x = 0 :=
  TrivSqZeroExt.mem_primeRadical_iff_of_isReduced (R := S prm) (M := prm.D) (x := x)

/-- `primeRadical (R_56 prm)` as a set (`R_56_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_56_primeRadical_eq :
    (primeRadical (R_56 prm) : Set (R_56 prm)) = {x : R_56 prm | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_56_mem_primeRadical_iff (x := y)

/-- **Zero divisors** (`SUBSET_000009`) of `R_56 = S ⋉ D`: `(s, w)` is a zero divisor iff `s` kills
a nonzero element of `D` under the **right** action `w ↦ w·s` (`w·(d ⊗ p) = p(a) w d`).  The left
action `s · w = γ(s) w` is through the injective `γ : S → D`, so it kills nothing unless `s = 0`,
which the right-hand clause already covers (`1·0 = 0`). -/
theorem R_56_mem_zeroDivisors_iff (x : R_56 prm) :
    x ∈ zeroDivisors (R_56 prm) ↔
      ∃ w : prm.D, w ≠ 0 ∧ (MulOpposite.op (TrivSqZeroExt.fst x : S prm)) • w = 0 := by
  refine (mem_zeroDivisors_trivSqZeroExt_iff_of_noZeroDivisors
    (R := S prm) (M := prm.D) x).trans ⟨?_, Or.inr⟩
  rintro (⟨w, hw, h⟩ | h)
  · rw [smul_def] at h
    have h0 : TrivSqZeroExt.fst x = 0 :=
      γ_injective prm (by rw [map_zero]; exact (mul_eq_zero.mp h).resolve_right hw)
    exact ⟨1, one_ne_zero, by rw [h0, MulOpposite.op_zero, zero_smul]⟩
  · exact h

/-- `zeroDivisors (R_56 prm)` as a set (`R_56_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_56_zeroDivisors_eq :
    (zeroDivisors (R_56 prm) : Set (R_56 prm)) =
      {x : R_56 prm | ∃ w : prm.D, w ≠ 0 ∧ (MulOpposite.op (TrivSqZeroExt.fst x : S prm)) • w = 0}
        :=
  Set.ext fun y => R_56_mem_zeroDivisors_iff (x := y)

end DartLean
