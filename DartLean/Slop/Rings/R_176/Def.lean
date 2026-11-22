module

public import DartLean.Slop.Endomorphism.EndFinsupp
public import DartLean.Attributes
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `RING_000176` — `T_ω(ℚ)`

DART: *the ring of infinite, upper triangular matrices over `ℚ` indexed by `ω`.*

An upper triangular `ω × ω` matrix (`a_{ij} = 0` for `i > j`) is automatically **column-finite**:
column `j` is supported in `{0, …, j}`.  So `T_ω(ℚ)` sits inside `R_15 = Module.End ℚ (ℕ →₀ ℚ)`,
the ring of column-finite matrices, as the subalgebra `R_176Sub` cut out by the upper-triangularity
condition on entries; the ring operations are the matrix ones (each entry of a product is the
finite sum `∑_{j ≤ k ≤ i} a_{ik} b_{kj}`), because in `End` they are composition.

Equivalently, `f` is upper triangular iff it preserves the flag `V_j = ⟨e₀, …, e_j⟩`, which is
what makes the condition closed under composition.

DART records two subsets for this ring: the **left singular ideal** is `{0}` (`R_176` contains all
the diagonal idempotents `E_{ii}`, which is all the generic argument of
`DartLean/Slop/Endomorphism/EndFinsupp.lean` needs) and the **right socle** is `{0}` — proved here directly:
for `0 ≠ x` with a nonzero column `j₀`, the right ideal `xT` properly contains the nonzero right
ideal `(x E_{j₀,j₀+1})T`, whose members all have vanishing column `j₀`, so `xT` is never minimal.
(The *left* socle of `T_ω(ℚ)` is nonzero — `T` does have minimal left ideals — which is why DART
records the two sides differently.) -/

/-- `T_ω(ℚ)`: the upper triangular elements of `R_15`, as a `ℚ`-subalgebra. -/
noncomputable def R_176Sub : Subalgebra ℚ (Module.End ℚ (ℕ →₀ ℚ)) where
  carrier := {f | ∀ i j : ℕ, j < i → entry f i j = 0}
  mul_mem' := by
    intro f g hf hg i j hji
    rw [entry_def, mul_apply_eq_comp]
    refine apply_eq_zero_of_forall f _ i fun k hk => ?_
    have hkj : ¬ j < k := fun hjk => Finsupp.mem_support_iff.mp hk (hg k j hjk)
    exact hf i k (lt_of_le_of_lt (not_lt.mp hkj) hji)
  add_mem' := by
    intro f g hf hg i j hji
    rw [entry_def, LinearMap.add_apply, Finsupp.add_apply, ← entry_def, ← entry_def,
      hf i j hji, hg i j hji, add_zero]
  algebraMap_mem' := by
    intro q i j hji
    rw [entry_def, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne' hji.ne, smul_zero]

theorem mem_R_176Sub {f : Module.End ℚ (ℕ →₀ ℚ)} :
    f ∈ R_176Sub ↔ ∀ i j : ℕ, j < i → entry f i j = 0 := Iff.rfl

/-- The column of an upper triangular matrix is supported below its index. -/
theorem R_176Sub.column_apply_eq_zero {f : Module.End ℚ (ℕ →₀ ℚ)} (hf : f ∈ R_176Sub) {i j : ℕ}
    (hji : j < i) : f (Finsupp.single j (1 : ℚ)) i = 0 := hf i j hji

/-- A rank-one map `w ⊗ e_i*` is upper triangular as soon as `w` is supported in `{0, …, i}`. -/
theorem rankOne_mem_R_176Sub {i : ℕ} {w : ℕ →₀ ℚ} (hw : ∀ k, i < k → w k = 0) :
    rankOne i w ∈ R_176Sub := by
  intro k j hjk
  by_cases hj : j = i
  · subst hj
    rw [entry_rankOne_self]
    exact hw k hjk
  · exact entry_rankOne_of_ne hj k w

/-- The diagonal idempotent `E_{ii}`. -/
theorem rankOne_single_mem_R_176Sub (i : ℕ) : rankOne i (Finsupp.single i (1 : ℚ)) ∈ R_176Sub :=
  rankOne_mem_R_176Sub fun _k hk => Finsupp.single_eq_of_ne' hk.ne

/-- The matrix unit `E_{j,i}` for `j ≤ i`. -/
theorem rankOne_single_mem_R_176Sub' {i j : ℕ} (hji : j ≤ i) :
    rankOne i (Finsupp.single j (1 : ℚ)) ∈ R_176Sub :=
  rankOne_mem_R_176Sub fun k hk => Finsupp.single_eq_of_ne' (show j ≠ k by omega)

/-- `RING_000176`: the ring of upper triangular `ω × ω` matrices over `ℚ`. -/
@[implicit_reducible]
noncomputable def R_176 := ↥R_176Sub

noncomputable instance : Ring R_176 := inferInstanceAs (Ring ↥R_176Sub)

noncomputable instance : Algebra ℚ R_176 := inferInstanceAs (Algebra ℚ ↥R_176Sub)

instance : Nontrivial R_176 := inferInstanceAs (Nontrivial ↥R_176Sub)

/-- `R_176` as a ring of endomorphisms of `V = ℕ →₀ ℚ`, i.e. as a subring of `R_15`. -/
noncomputable def R_176.toEnd : R_176 →+* Module.End ℚ (ℕ →₀ ℚ) :=
  (R_176Sub.val : R_176Sub →ₐ[ℚ] Module.End ℚ (ℕ →₀ ℚ)).toRingHom

theorem R_176.toEnd_injective : Function.Injective R_176.toEnd := fun _ _ h => Subtype.ext h

theorem R_176.toEnd_mem (x : R_176) : R_176.toEnd x ∈ R_176Sub := x.property

/-! ## DART's recorded subsets -/

/-- `R_176` is left nonsingular. -/
theorem R_176_isLeftNonsingular : IsLeftNonsingular R_176 :=
  isLeftNonsingular_of_rankOne R_176.toEnd R_176.toEnd_injective fun i =>
    ⟨Finsupp.single i (1 : ℚ), Finsupp.single_ne_zero.mpr one_ne_zero,
      ⟨⟨rankOne i (Finsupp.single i (1 : ℚ)), rankOne_single_mem_R_176Sub i⟩, rfl⟩⟩

/-- **`T_ω(ℚ)` has no minimal right ideal.**

Let `0 ≠ x` and let `j₀` be an index with column `j₀` of `x` nonzero.  Put `m = j₀ + 1` and
`q = x E_{j₀,m}`, a nonzero element of `xT` whose only nonzero column is column `m`.  Every element
of `qT` has zero column `j₀`: for `t` upper triangular, column `j₀` of `q t` is
`(t e_{j₀})_m • (x e_{j₀})`, and `(t e_{j₀})_m = t_{m j₀} = 0` since `j₀ < m`.  So `x ∉ qT ⊆ xT`,
and `xT` is not minimal. -/
theorem R_176_not_isAtom (p : Ideal R_176ᵐᵒᵖ) : ¬ IsAtom p := by
  intro hp
  obtain ⟨x, hxp, hx0⟩ : ∃ x : R_176, MulOpposite.op x ∈ p ∧ R_176.toEnd x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hp.1 (eq_bot_iff.mpr fun z hz => (Submodule.mem_bot _).mpr ?_)
    have hz0 : R_176.toEnd z.unop = 0 := hcon z.unop (by simpa using hz)
    have : z.unop = 0 := R_176.toEnd_injective (by rw [hz0, map_zero])
    rw [← MulOpposite.op_unop z, this, MulOpposite.op_zero]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, R_176.toEnd x (Finsupp.single j₀ (1 : ℚ)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hx0 (LinearMap.ext fun v => Finsupp.ext fun i => ?_)
    refine apply_eq_zero_of_forall _ v i fun k _ => ?_
    rw [entry_def, hcon k, Finsupp.coe_zero, Pi.zero_apply]
  set E : R_176 := ⟨rankOne (j₀ + 1) (Finsupp.single j₀ (1 : ℚ)),
    rankOne_single_mem_R_176Sub' (Nat.le_succ j₀)⟩ with hE
  set q : R_176 := x * E with hq
  have hqEnd : R_176.toEnd q = rankOne (j₀ + 1) (R_176.toEnd x (Finsupp.single j₀ (1 : ℚ))) := by
    rw [hq, map_mul, hE, show R_176.toEnd ⟨rankOne (j₀ + 1) (Finsupp.single j₀ (1 : ℚ)), _⟩ =
      rankOne (j₀ + 1) (Finsupp.single j₀ (1 : ℚ)) from rfl, mul_rankOne]
  have hq0 : q ≠ 0 := by
    intro h0
    have hz : rankOne (K := ℚ) (j₀ + 1) (R_176.toEnd x (Finsupp.single j₀ (1 : ℚ))) = 0 := by
      rw [← hqEnd, h0, map_zero]
    exact hj₀ (rankOne_eq_zero_iff.mp hz)
  have hqne : (MulOpposite.op q : R_176ᵐᵒᵖ) ≠ 0 := fun h =>
    hq0 (by simpa using congrArg MulOpposite.unop h)
  have hspan_le : Ideal.span {(MulOpposite.op q : R_176ᵐᵒᵖ)} ≤ p := by
    refine Submodule.span_le.mpr ?_
    rintro _ rfl
    have hop : (MulOpposite.op q : R_176ᵐᵒᵖ) = MulOpposite.op E * MulOpposite.op x := rfl
    rw [hop]
    exact Ideal.mul_mem_left _ _ hxp
  have hspan_ne : Ideal.span {(MulOpposite.op q : R_176ᵐᵒᵖ)} ≠ ⊥ := fun hbot => hqne (by
    have : (MulOpposite.op q : R_176ᵐᵒᵖ) ∈ (⊥ : Ideal R_176ᵐᵒᵖ) :=
      hbot ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using this)
  have hspan_eq : Ideal.span {(MulOpposite.op q : R_176ᵐᵒᵖ)} = p := by
    rcases lt_or_eq_of_le hspan_le with hlt | heq
    · exact absurd (hp.2 _ hlt) hspan_ne
    · exact heq
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hspan_eq ▸ hxp)
  have hxq : x = q * t.unop := by
    have h1 := congrArg MulOpposite.unop ht
    simpa [smul_eq_mul] using h1.symm
  refine hj₀ ?_
  rw [hxq, map_mul, mul_apply_eq_comp, hqEnd, rankOne_apply,
    show R_176.toEnd t.unop (Finsupp.single j₀ (1 : ℚ)) (j₀ + 1) = 0 from
      R_176Sub.column_apply_eq_zero (R_176.toEnd_mem t.unop) (Nat.lt_succ_self j₀),
    zero_smul]

/-- `is_commutative: false` — `E₀₀ E₀₁ = E₀₁` but `E₀₁ E₀₀ = 0`, and both matrix units are upper
triangular. -/
theorem R_176_not_commutative : ∃ x y : R_176, x * y ≠ y * x := by
  refine ⟨⟨rankOne 0 (Finsupp.single 0 (1 : ℚ)), rankOne_single_mem_R_176Sub 0⟩,
    ⟨rankOne 1 (Finsupp.single 0 (1 : ℚ)), rankOne_single_mem_R_176Sub' (Nat.zero_le 1)⟩,
    fun h => ?_⟩
  have h' := congrArg R_176.toEnd h
  rw [map_mul, map_mul] at h'
  rw [show R_176.toEnd ⟨rankOne 0 (Finsupp.single 0 (1 : ℚ)), _⟩ =
      rankOne 0 (Finsupp.single 0 (1 : ℚ)) from rfl,
    show R_176.toEnd ⟨rankOne 1 (Finsupp.single 0 (1 : ℚ)), _⟩ =
      rankOne 1 (Finsupp.single 0 (1 : ℚ)) from rfl,
    rankOne_mul, rankOne_mul, Finsupp.single_eq_same, one_smul,
    Finsupp.single_eq_of_ne' zero_ne_one, zero_smul] at h'
  have hz : rankOne (K := ℚ) 1 (Finsupp.single 0 (1 : ℚ)) = 0 := by
    rw [h']
    exact rankOne_eq_zero_iff.mpr rfl
  exact Finsupp.single_ne_zero.mpr one_ne_zero (rankOne_eq_zero_iff.mp hz)

attribute [dart_ring] R_176

end DartLean
