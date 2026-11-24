module

public import DartLean.Slop.Rings.R_161.Properties
public import DartLean.Slop.Rings.R_161.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Regular.RankFunctionUnits
public import DartLean.Slop.Regular.RankFunctionIdempotents
public import DartLean.Slop.Regular.RankFunctionNilpotent

@[expose] public section

namespace DartLean

/-- `R_161` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_161_zeroDivisors_eq (prm : R_161.Param) : zeroDivisors (R_161 prm) = (units (R_161 prm))ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr (P_14_R_161 prm)

/-- **Units** of `R_161`: the elements of full rank, `N x = 1` (von Neumann's normalized rank /
the rank-metric completion's rank function; Goodearl, *Von Neumann Regular Rings*, ch. 16, 19.6). -/
theorem R_161_mem_units_iff (prm : R_161.Param) (x : R_161 prm) :
    x ∈ units (R_161 prm) ↔ R_161.N prm x = 1 := by
  change IsUnit x ↔ _
  rw [← isUnit_unop]
  exact PseudoRankFunction.isUnit_iff_eq_one (RankCompletion.NCRank_isRankFunction prm.k prm.D)
    (RankCompletion.isVonNeumannRegular_RC prm.k prm.D) _

/-- `units (R_161 prm)` as a set (`R_161_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_161_units_eq (prm : R_161.Param) :
    (units (R_161 prm) : Set (R_161 prm)) = {x : R_161 prm | R_161.N prm x = 1} :=
  Set.ext fun y => R_161_mem_units_iff (x := y)

/-- **Idempotents** of `R_161`: the `x` with `N x + N (1 - x) = 1`, `N` the normalized rank (in
`M_n(D)` this is the rank identity `rk A + rk (1 - A) = n + rk (A - A²)`;
`PseudoRankFunction.isIdempotentElem_iff`). -/
theorem R_161_mem_idempotents_iff (prm : R_161.Param) (x : R_161 prm) :
    x ∈ idempotents (R_161 prm) ↔ R_161.N prm x + R_161.N prm (1 - x) = 1 := by
  change IsIdempotentElem x ↔ _
  have h : IsIdempotentElem x ↔ IsIdempotentElem (MulOpposite.unop x) := by
    simp only [IsIdempotentElem, ← MulOpposite.unop_mul, MulOpposite.unop_inj]
  rw [h]
  exact PseudoRankFunction.isIdempotentElem_iff (RankCompletion.NCRank_isRankFunction prm.k prm.D)
    (RankCompletion.isVonNeumannRegular_RC prm.k prm.D) _

/-- `idempotents (R_161 prm)` as a set (`R_161_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_161_idempotents_eq (prm : R_161.Param) :
    (idempotents (R_161 prm) : Set (R_161 prm)) =
      {x : R_161 prm | R_161.N prm x + R_161.N prm (1 - x) = 1} :=
  Set.ext fun y => R_161_mem_idempotents_iff (x := y)

/-- The stage images `ι_v (M_{n_v}(D)ᵐᵒᵖ)` are dense in `R_161 prm` for the rank metric. -/
theorem R_161.exists_ι_near (prm : R_161.Param) (x : R_161 prm) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ℕ) (A : RankCompletion.Mat prm.k prm.D v),
      R_161.N prm (x - R_161.ι prm v (MulOpposite.op A)) < ε := by
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe
    (α := RankCompletion.Lim prm.k prm.D)).exists_dist_lt (MulOpposite.unop x) hε
  obtain ⟨v, A, rfl⟩ := RankCompletion.exists_ιL prm.k prm.D y
  refine ⟨v, A, ?_⟩
  rw [RankCompletion.dist_eq_NC] at hy
  exact hy

/-- **Nilpotents** of `R_161`: `x` is nilpotent iff, for one fixed exponent `m > 0`, it is a
rank-metric limit of finite-stage matrices `B ∈ M_{n_v}(D)` with `B ^ m = 0`.  (Telescoping gives
`N (x ^ m - y ^ m) ≤ m N (x - y)`; conversely a stage approximant `A` is truncated to
`A (1 - C A ^ m)`, `A ^ m C A ^ m = A ^ m`, at rank cost `≤ N (A ^ m)`;
`PseudoRankFunction.isNilpotent_iff_forall_near`.)  The exponent must be fixed: rank limits of
finite-stage nilpotents of unbounded index need not be nilpotent. -/
@[dart_ring_fact]
theorem R_161_nilpotents_eq (prm : R_161.Param) :
    nilpotents (R_161 prm) =
      {x | ∃ m : ℕ, 0 < m ∧ ∀ ε : ℝ, 0 < ε →
        ∃ (v : ℕ) (B : RankCompletion.Mat prm.k prm.D v),
          B ^ m = 0 ∧ R_161.N prm (x - R_161.ι prm v (MulOpposite.op B)) < ε} := by
  ext x
  have key := (RankCompletion.NCRank prm.k prm.D).op.isNilpotent_iff_forall_near
    (S := fun v ↦ (RankCompletion.Mat prm.k prm.D v)ᵐᵒᵖ)
    (RankCompletion.NCRank_isRankFunction prm.k prm.D).op (R_161.ι prm)
    (fun v ↦ PseudoRankFunction.isVonNeumannRegular_op
      (RankCompletion.isVonNeumannRegular_Mat prm.k prm.D v))
    (fun x ε hε ↦ by
      obtain ⟨v, A, h⟩ := R_161.exists_ι_near prm x hε
      exact ⟨v, MulOpposite.op A, h⟩) x
  refine key.trans ?_
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦
    exists_congr fun v ↦ ⟨fun ⟨b, hb, h⟩ ↦ ⟨b.unop, ?_, h⟩, fun ⟨B, hB, h⟩ ↦ ⟨.op B, ?_, h⟩⟩
  · rw [← MulOpposite.unop_pow, hb, MulOpposite.unop_zero]
  · rw [← MulOpposite.op_pow, hB, MulOpposite.op_zero]

end DartLean
