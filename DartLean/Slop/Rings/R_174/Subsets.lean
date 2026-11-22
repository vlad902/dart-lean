module

public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_174.P_162
public import DartLean.Slop.Socle.SocleSingularConstructions

@[expose] public section

namespace DartLean

open EndFinsupp

/-- `SUBSET_000001`: the Jacobson radical of `R_174` is `{0}`. -/
@[dart_ring_fact]
theorem R_174_jacobson_eq : Ring.jacobson R_174 = ⊥ :=
  jacobson_eq_bot_of_rankOne R_174.toEnd R_174.toEnd_injective R_174.rankOne_mem_range

/-- `SUBSET_000006`: the left singular ideal of `R_174` is `{0}`. -/
@[dart_ring_fact]
theorem R_174_singularIdeal_eq : singularIdeal R_174 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp R_174_isLeftNonsingular

/-- `SUBSET_000005`: the right singular ideal of `R_174` is `{0}`. -/
@[dart_ring_fact]
theorem R_174_singularIdeal_op_eq : singularIdeal R_174ᵐᵒᵖ = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp R_174_isLeftNonsingular_mop

/-- **Idempotents**: the elements acting on `ℚ^(ℕ)` as the projection onto a subspace along a
complement. -/
theorem R_174_mem_idempotents_iff (x : R_174) :
    x ∈ idempotents R_174 ↔
      ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), R_174.toEnd x = p.projection q h :=
  isIdempotentElem_iff_exists_projection_of_injective R_174.toEnd_injective x

/-- `idempotents R_174` as a set (`R_174_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_174_idempotents_eq :
    (idempotents R_174 : Set R_174) =
      {x : R_174 | ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), R_174.toEnd x = p.projection q
        h} :=
  Set.ext fun y => R_174_mem_idempotents_iff (x := y)

open EndFinsupp in
/-- In `RCFM_ω(ℚ)`, `z` kills a nonzero element on the right iff `z` is not injective (a kernel
vector `v` gives the rank-one `e₀* ⊗ v`). -/
theorem R_174_exists_mul_eq_zero_iff (z : R_174) :
    (∃ y : R_174, y ≠ 0 ∧ z * y = 0) ↔ ¬ Function.Injective (R_174.toEnd z) := by
  constructor
  · rintro ⟨y, hy, hzy⟩ hinj
    apply hy
    apply R_174.toEnd_injective
    rw [map_zero]
    refine LinearMap.ext fun v => hinj ?_
    have := LinearMap.congr_fun (congrArg R_174.toEnd hzy) v
    rw [map_mul, map_zero] at this
    rw [LinearMap.zero_apply, map_zero]
    exact this
  · intro hinj
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, R_174.toEnd z a = R_174.toEnd z b ∧ a ≠ b := by
      by_contra h
      push Not at h
      exact hinj fun a b hab => h a b hab
    set v := a - b with hv
    have hv0 : v ≠ 0 := sub_ne_zero.mpr hne
    have hzv : R_174.toEnd z v = 0 := by rw [hv, map_sub, hab, sub_self]
    refine ⟨⟨rankOne 0 v, rankOne_mem_R_174Sub 0 v⟩, fun h => hv0 ?_, ?_⟩
    · have := LinearMap.congr_fun (congrArg R_174.toEnd h) (Finsupp.single 0 1)
      change rankOne 0 v (Finsupp.single 0 1) = R_174.toEnd 0 (Finsupp.single 0 1) at this
      rw [rankOne_single_self, map_zero, LinearMap.zero_apply] at this
      exact this
    · apply R_174.toEnd_injective
      rw [map_mul, map_zero]
      refine LinearMap.ext fun u => ?_
      change R_174.toEnd z (rankOne 0 v u) = 0
      rw [rankOne_apply, map_smul, hzv, smul_zero]

/-- **Zero divisors** of `RCFM_ω(ℚ)`: the matrices `x` with `x` or its transpose `xᵀ` not injective
on `ℚ^(ℕ)`.  (A left annihilator of `x` transposes to a right annihilator of `xᵀ`.) -/
theorem R_174_mem_zeroDivisors_iff (x : R_174) :
    x ∈ zeroDivisors R_174 ↔
      ¬ Function.Injective (R_174.toEnd x) ∨ ¬ Function.Injective (R_174.toEnd (star x)) := by
  rw [← R_174_exists_mul_eq_zero_iff, ← R_174_exists_mul_eq_zero_iff]
  change x ∉ nonZeroDivisors R_174 ↔ _
  rw [mem_nonZeroDivisors_iff, not_and_or]
  refine or_congr ?_ ?_
  · push Not
    exact exists_congr fun y => and_comm
  · push Not
    constructor
    · rintro ⟨y, hyx, hy⟩
      refine ⟨star y, (star_ne_zero).mpr hy, ?_⟩
      rw [← star_mul, hyx, star_zero]
    · rintro ⟨y, hy, hxy⟩
      refine ⟨star y, ?_, (star_ne_zero).mpr hy⟩
      rw [← star_star x, ← star_mul, hxy, star_zero]

/-- `zeroDivisors R_174` as a set (`R_174_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_174_zeroDivisors_eq :
    (zeroDivisors R_174 : Set R_174) =
      {x : R_174 | ¬ Function.Injective (R_174.toEnd x) ∨ ¬ Function.Injective
        (R_174.toEnd (star x))} :=
  Set.ext fun y => R_174_mem_zeroDivisors_iff (x := y)

/-- Row `i` of the inverse: if `xᵀ w = eᵢ` then `Σₖ wₖ (x u)ₖ = uᵢ` for every `u`. -/
theorem R_174.sum_mul_toEnd_apply {x : R_174} {w : ℕ →₀ ℚ} {i : ℕ}
    (hw : R_174.toEnd (star x) w = Finsupp.single i 1) (u : ℕ →₀ ℚ) :
    (w.sum fun k c => c * R_174.toEnd x u k) = u i := by
  let φ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ := w.sum fun k c => c • Finsupp.lapply k
  have hφ : ∀ u, φ u = w.sum fun k c => c * u k := fun u => by
    simp [φ, Finsupp.sum, LinearMap.sum_apply]
  have key : φ ∘ₗ R_174.toEnd x = Finsupp.lapply i := by
    ext l
    simp only [LinearMap.comp_apply, Finsupp.lapply_apply, hφ]
    have h : (R_174.toEnd (star x) w) l = (Finsupp.single i (1 : ℚ)) l := by rw [hw]
    rw [apply_eq_sum, Finsupp.sum, Finset.sum_apply'] at h
    rw [Finsupp.sum, show (Finsupp.lsingle l (1 : ℚ)) i = (Finsupp.single i (1 : ℚ)) l by
      simp [Finsupp.single_apply, eq_comm], ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = (w k • R_174.toEnd (star x) (Finsupp.single k 1)) l
    rw [Finsupp.smul_apply, smul_eq_mul]
    congr 1
    change entry (R_174.toEnd x) k l = entry (R_174.toEnd (star x)) l k
    exact (entry_transpose _ _ l k).symm
  rw [← hφ]
  exact LinearMap.congr_fun key u

/-- **Units** of `RCFM_ω(ℚ)`: the matrices `x` such that both `x` and its transpose `xᵀ` act
bijectively on `ℚ^(ℕ)`.  (Neither condition suffices alone: `1 - S` for the shift
`S eⱼ = eⱼ₋₁` is bijective, with column-finite inverse `Σₙ Sⁿ`, while `(1 - S)ᵀ` is not
surjective.)  The inverse of `x` in `End(ℚ^(ℕ))` is row-finite because row `i` of it is the
preimage of `eᵢ` under `xᵀ`. -/
theorem R_174_mem_units_iff (x : R_174) :
    x ∈ units R_174 ↔
      Function.Bijective (R_174.toEnd x) ∧ Function.Bijective (R_174.toEnd (star x)) := by
  constructor
  · intro h
    exact ⟨(Module.End.isUnit_iff _).mp (h.map R_174.toEnd),
      (Module.End.isUnit_iff _).mp ((IsUnit.star h).map R_174.toEnd)⟩
  · rintro ⟨hb, hsb⟩
    let e := LinearEquiv.ofBijective (R_174.toEnd x) hb
    let g : Module.End ℚ (ℕ →₀ ℚ) := e.symm.toLinearMap
    have hxg : ∀ u, R_174.toEnd x (g u) = u := fun u => e.apply_symm_apply u
    have hgx : ∀ u, g (R_174.toEnd x u) = u := fun u => e.symm_apply_apply u
    have hg : g ∈ R_174Sub := by
      intro i
      obtain ⟨w, hw⟩ := hsb.2 (Finsupp.single i 1)
      refine w.support.finite_toSet.subset fun j hj => ?_
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      have := R_174.sum_mul_toEnd_apply hw (g (Finsupp.single j 1))
      rw [hxg] at this
      have hw' : (w.sum fun k c => c * (Finsupp.single j (1 : ℚ)) k) = w j := by
        rw [Finsupp.sum, Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Finsupp.single_eq_of_ne hb]
        · intro hj'; simp [Finsupp.notMem_support_iff.mp hj']
      rw [hw'] at this
      rw [this]
      exact hj
    refine ⟨⟨x, ⟨g, hg⟩, ?_, ?_⟩, rfl⟩
    · exact R_174.toEnd_injective (LinearMap.ext fun u => by
        rw [map_mul, map_one, mul_apply_eq_comp, one_apply_eq_self]
        exact hxg u)
    · exact R_174.toEnd_injective (LinearMap.ext fun u => by
        rw [map_mul, map_one, mul_apply_eq_comp, one_apply_eq_self]
        exact hgx u)

/-- `units R_174` as a set (`R_174_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_174_units_eq :
    (units R_174 : Set R_174) =
      {x : R_174 | Function.Bijective (R_174.toEnd x) ∧ Function.Bijective (R_174.toEnd (star x))}
        :=
  Set.ext fun y => R_174_mem_units_iff (x := y)

/-! ### The socle: `FM_ω(ℚ)`, on both sides -/

/-- The elements of `RCFM_ω(ℚ)` with finitely many nonzero columns (equivalently, as every column
is finite, finitely many nonzero entries): the two-sided ideal `FM_ω(ℚ)`.  Right multiplication
preserves it because the rows of an element of `R_174` are finite. -/
noncomputable def R_174.finColsIdeal : TwoSidedIdeal R_174 :=
  TwoSidedIdeal.mk' {x | {j : ℕ | R_174.toEnd x (Finsupp.single j 1) ≠ 0}.Finite}
    (by simp)
    (fun {x y} hx hy => (hx.union hy).subset fun j hj => by
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hj (by rw [map_add, LinearMap.add_apply, hc.1, hc.2, add_zero]))
    (fun {x} hx => by simpa using hx)
    (fun {x y} hy => hy.subset fun j hj h0 => hj (by
      rw [map_mul, mul_apply_eq_comp, h0, map_zero]))
    (fun {x y} hx => by
      refine (hx.biUnion fun i _ => (mem_R_174Sub.mp y.property) i).subset fun k hk => ?_
      by_contra hc
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hc
      refine hk ?_
      rw [map_mul, mul_apply_eq_comp]
      refine apply_eq_zero_of_forall_column _ _ fun i hi => ?_
      by_contra hxi
      exact Finsupp.mem_support_iff.mp hi (hc i hxi))

theorem R_174.mem_finColsIdeal {x : R_174} :
    x ∈ R_174.finColsIdeal ↔ {j : ℕ | R_174.toEnd x (Finsupp.single j 1) ≠ 0}.Finite :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- A rank-one map whose row is a row of an element of `R_174` has finitely many nonzero columns. -/
theorem R_174.finCols_of_rowRankOne {r f : R_174} {j : ℕ} {u : ℕ →₀ ℚ}
    (hr : R_174.toEnd r = ((Finsupp.lapply j).comp (R_174.toEnd f)).smulRight u) :
    {k : ℕ | R_174.toEnd r (Finsupp.single k 1) ≠ 0}.Finite :=
  ((mem_R_174Sub.mp f.property) j).subset fun k hk h0 => hk (by
    rw [hr, LinearMap.smulRight_apply, LinearMap.comp_apply]
    change entry (R_174.toEnd f) j k • u = 0
    rw [show entry (R_174.toEnd f) j k = 0 from h0, zero_smul])

/-- **`SUB_8`**: the left socle of `RCFM_ω(ℚ)` is `FM_ω(ℚ)`.  A minimal left ideal is generated by
`(row j of f) ⊗ e_j`, which has finitely many nonzero columns because rows of `R_174` are finite;
conversely `FM` is a sum of matrix units, each generating a minimal left ideal. -/
theorem R_174_mem_socle_iff (x : R_174) :
    x ∈ Ring.socle R_174 ↔ {j : ℕ | R_174.toEnd x (Finsupp.single j 1) ≠ 0}.Finite := by
  refine ⟨fun hx => ?_, mem_socle_of_finite_columns R_174.toEnd R_174.toEnd_injective
    R_174.rankOne_mem_range⟩
  have := socle_le_of_rowRankOne R_174.toEnd R_174.toEnd_injective R_174.rankOne_mem_range
    R_174.finColsIdeal.asIdeal (fun r f j u hr => by
      rw [TwoSidedIdeal.mem_asIdeal, R_174.mem_finColsIdeal]
      exact R_174.finCols_of_rowRankOne hr) hx
  rwa [TwoSidedIdeal.mem_asIdeal, R_174.mem_finColsIdeal] at this

/-- `Ring.socle R_174` as a set (`R_174_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_174_socle_eq :
    (Ring.socle R_174 : Set R_174) =
      {x : R_174 | {j : ℕ | R_174.toEnd x (Finsupp.single j 1) ≠ 0}.Finite} :=
  Set.ext fun y => R_174_mem_socle_iff (x := y)

/-- **`SUB_7`**: the right socle of `RCFM_ω(ℚ)` is also `FM_ω(ℚ)`. -/
theorem R_174_mem_socle_op_iff (x : R_174ᵐᵒᵖ) :
    x ∈ Ring.socle R_174ᵐᵒᵖ ↔
      {j : ℕ | R_174.toEnd x.unop (Finsupp.single j 1) ≠ 0}.Finite := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  refine ⟨fun hx => ?_, op_mem_socle_of_finite_columns R_174.toEnd R_174.toEnd_injective
    R_174.rankOne_mem_range⟩
  have := socle_op_le_of_rowRankOne R_174.toEnd R_174.toEnd_injective R_174.rankOne_mem_range
    (TwoSidedIdeal.asIdealOpposite R_174.finColsIdeal) (fun r f j u hr => by
      rw [TwoSidedIdeal.mem_asIdealOpposite, MulOpposite.unop_op, R_174.mem_finColsIdeal]
      exact R_174.finCols_of_rowRankOne hr) hx
  rwa [TwoSidedIdeal.mem_asIdealOpposite, MulOpposite.unop_op, R_174.mem_finColsIdeal] at this

/-- `Ring.socle R_174ᵐᵒᵖ` as a set (`R_174_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_174_socle_op_eq :
    (Ring.socle R_174ᵐᵒᵖ : Set R_174ᵐᵒᵖ) =
      {x : R_174ᵐᵒᵖ | {j : ℕ | R_174.toEnd x.unop (Finsupp.single j 1) ≠ 0}.Finite} :=
  Set.ext fun y => R_174_mem_socle_op_iff (x := y)

end DartLean
