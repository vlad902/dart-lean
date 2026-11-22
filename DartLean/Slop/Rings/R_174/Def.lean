module

public import DartLean.Slop.Endomorphism.EndFinsupp
public import DartLean.Attributes

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `RING_000174` — `RCFM_ω(ℚ)`

DART: *the collection of row-and-column finite matrices over `ℚ` indexed by `ω`; each column and
each row only has finitely many nonzero entries in it.*

The ambient object is `R_15 = Module.End ℚ (ℕ →₀ ℚ)`, which **is** the ring `CFM_ω(ℚ)` of
column-finite `ω × ω` matrices: an endomorphism of `V = ℕ →₀ ℚ` is exactly a matrix whose columns
`f (single j 1)` are finitely supported, and composition of endomorphisms is the matrix product
`(fg)_{ij} = ∑_k f_{ik} g_{kj}` (a finite sum: column `j` of `g` is finitely supported).  So
column-finiteness comes for free here, and `RCFM_ω(ℚ)` is cut out of `R_15` by the *row*-finiteness
condition alone: `R_174Sub` below is `{f | ∀ i, row i of f is finitely supported}`.

That this is a subring is the one genuinely two-sided point of the construction: row `i` of `fg`
is supported inside `⋃ {row k of g : k ∈ row i of f}`, a finite union of finite sets — the argument
uses row-finiteness of both factors, and would fail for the (larger) ring of merely row-finite or
merely column-finite matrices.  (This is the classical reason `R_174` is a ring with an involution,
namely transposition, while `CFM` is not: Lam, *A First Course in Noncommutative Rings*, §3.)

`R_174` contains every rank-one map `v ↦ v i • w` (one nonzero column, one nonzero entry per row),
which gives DART's three recorded subsets for this ring — zero Jacobson radical and zero left and
right singular ideals — from the generic machinery in `DartLean/Slop/Endomorphism/EndFinsupp.lean`. -/

/-- `RCFM_ω(ℚ)`: the row-finite elements of `R_15 = CFM_ω(ℚ)`, as a `ℚ`-subalgebra. -/
noncomputable def R_174Sub : Subalgebra ℚ (Module.End ℚ (ℕ →₀ ℚ)) where
  carrier := {f | ∀ i : ℕ, {j : ℕ | entry f i j ≠ 0}.Finite}
  mul_mem' := by
    intro f g hf hg i
    refine Set.Finite.subset (Set.Finite.biUnion (hf i) fun k _ => hg k) ?_
    intro j hj
    by_contra hcon
    refine hj ?_
    rw [entry_def, mul_apply_eq_comp]
    refine apply_eq_zero_of_forall f _ i fun k hk => ?_
    by_contra hfk
    refine hcon (Set.mem_biUnion hfk ?_)
    have : entry g k j ≠ 0 := by
      rw [entry_def]
      exact Finsupp.mem_support_iff.mp hk
    exact this
  add_mem' := by
    intro f g hf hg i
    refine Set.Finite.subset ((hf i).union (hg i)) ?_
    intro j hj
    by_contra hcon
    refine hj ?_
    rw [entry_def, LinearMap.add_apply, Finsupp.add_apply,
      show f (Finsupp.single j (1 : ℚ)) i = 0 from not_not.mp fun h => hcon (Or.inl h),
      show g (Finsupp.single j (1 : ℚ)) i = 0 from not_not.mp fun h => hcon (Or.inr h), add_zero]
  algebraMap_mem' := by
    intro q i
    refine Set.Finite.subset (Set.finite_singleton i) ?_
    intro j hj
    by_contra hne
    refine hj ?_
    rw [entry_def, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne' hne, smul_zero]

theorem mem_R_174Sub {f : Module.End ℚ (ℕ →₀ ℚ)} :
    f ∈ R_174Sub ↔ ∀ i : ℕ, {j : ℕ | entry f i j ≠ 0}.Finite := Iff.rfl

/-- Every rank-one map lies in `R_174`: its only nonzero column is column `i`, and each of its rows
is supported in `{i}`. -/
theorem rankOne_mem_R_174Sub (i : ℕ) (w : ℕ →₀ ℚ) : rankOne i w ∈ R_174Sub := by
  intro k
  refine Set.Finite.subset (Set.finite_singleton i) ?_
  intro j hj
  by_contra hne
  exact hj (entry_rankOne_of_ne hne k w)

/-- `RING_000174`: the ring of row-and-column-finite `ω × ω` matrices over `ℚ`. -/
@[implicit_reducible]
noncomputable def R_174 := ↥R_174Sub

noncomputable instance : Ring R_174 := inferInstanceAs (Ring ↥R_174Sub)

noncomputable instance : Algebra ℚ R_174 := inferInstanceAs (Algebra ℚ ↥R_174Sub)

instance : Nontrivial R_174 := inferInstanceAs (Nontrivial ↥R_174Sub)

/-- `R_174` as a ring of endomorphisms of `V = ℕ →₀ ℚ`, i.e. as a subring of `R_15`. -/
noncomputable def R_174.toEnd : R_174 →+* Module.End ℚ (ℕ →₀ ℚ) :=
  (R_174Sub.val : R_174Sub →ₐ[ℚ] Module.End ℚ (ℕ →₀ ℚ)).toRingHom

theorem R_174.toEnd_injective : Function.Injective R_174.toEnd := fun _ _ h => Subtype.ext h

theorem R_174.rankOne_mem_range (i : ℕ) (w : ℕ →₀ ℚ) : rankOne i w ∈ Set.range R_174.toEnd :=
  ⟨⟨rankOne i w, rankOne_mem_R_174Sub i w⟩, rfl⟩

/-! ## DART's recorded subsets -/

/-- `R_174` is left nonsingular. -/
theorem R_174_isLeftNonsingular : IsLeftNonsingular R_174 :=
  isLeftNonsingular_of_rankOne R_174.toEnd R_174.toEnd_injective fun i =>
    ⟨Finsupp.single i (1 : ℚ), Finsupp.single_ne_zero.mpr one_ne_zero,
      R_174.rankOne_mem_range i _⟩

/-- `R_174` is right nonsingular. -/
theorem R_174_isLeftNonsingular_mop : IsLeftNonsingular R_174ᵐᵒᵖ :=
  isLeftNonsingular_mop_of_rankOne R_174.toEnd R_174.toEnd_injective fun w =>
    ⟨0, R_174.rankOne_mem_range 0 w⟩

/-- `is_commutative: false` — `E₀₀ E₀₁ = E₀₁` but `E₀₁ E₀₀ = 0`. -/
theorem R_174_not_commutative : ∃ x y : R_174, x * y ≠ y * x := by
  refine ⟨⟨rankOne 0 (Finsupp.single 0 (1 : ℚ)), rankOne_mem_R_174Sub 0 _⟩,
    ⟨rankOne 1 (Finsupp.single 0 (1 : ℚ)), rankOne_mem_R_174Sub 1 _⟩, fun h => ?_⟩
  have h' := congrArg R_174.toEnd h
  rw [map_mul, map_mul] at h'
  rw [show R_174.toEnd ⟨rankOne 0 (Finsupp.single 0 (1 : ℚ)), _⟩ =
      rankOne 0 (Finsupp.single 0 (1 : ℚ)) from rfl,
    show R_174.toEnd ⟨rankOne 1 (Finsupp.single 0 (1 : ℚ)), _⟩ =
      rankOne 1 (Finsupp.single 0 (1 : ℚ)) from rfl,
    rankOne_mul, rankOne_mul, Finsupp.single_eq_same, one_smul,
    Finsupp.single_eq_of_ne' zero_ne_one, zero_smul] at h'
  have hz : rankOne (K := ℚ) 1 (Finsupp.single 0 (1 : ℚ)) = 0 := by
    rw [h']
    exact rankOne_eq_zero_iff.mpr rfl
  exact Finsupp.single_ne_zero.mpr one_ne_zero (rankOne_eq_zero_iff.mp hz)

attribute [dart_ring] R_174

end DartLean
