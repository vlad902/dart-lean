module

public import DartLean.Slop.Triangular.TriangularRightCS
public import DartLean.Slop.Rings.R_20.Def
public import DartLean.Slop.Triangular.TriangularRefutations
public import Mathlib.NumberTheory.Real.Irrational
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_17.Dimension
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Triangular.TriangularCommCorners
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.Triangular.TriangularChain
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.Triangular.TriangularSerial

@[expose] public section

/-! # `R_20`: ring-property facts

Proofs of `P_m` facts about `R_20` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000034` (2-primal) for `RING_000020`** (`[[ℚ, k], [0, k]]`), DART's
`has_on_left = true`, with reason *"there are two minimal primes, both completely prime"* (the
kernels of the two corner projections).  Proved in the stronger form supplied by
`Triangular.P_34`: *every* prime two-sided ideal of a triangular ring with commutative corners is
completely prime, since such a ring is commutative modulo the square-zero off-diagonal ideal, and
that ideal is swallowed by every prime. -/
@[dart_ring_property]
theorem P_34_R_20 : P_34 R_20 :=
  Triangular.P_34 (A := ℚ) (B := R_17) (N := R_17) (fun _ _ => mul_comm _ _)
    (fun _ _ => mul_comm _ _)

end

section

/-- **`PROP_000051` for `RING_000020`** (`[[ℚ, k], [0, k]]`, `k` the constructible numbers),
DART's `has_on_left = true`, with reason *"satisfies `(xy-yx)²`"*: both corners are fields, so a
commutator is off-diagonal and the product of two off-diagonal matrices is `0`. -/
@[dart_ring_property]
theorem P_51_R_20 : P_51 R_20 :=
  Triangular.P_51 (A := ℚ) (B := R_17) (N := R_17) (fun _ _ => mul_comm _ _)
    (fun _ _ => mul_comm _ _)

end

section

/-- **`PROP_000063` (Artinian) holds on the right for `RING_000020`** (`[[ℚ, k], [0, k]]`, `k` the
constructible numbers), the only cell DART records as directly input (`has_on_right = true`; Lam,
*A First Course in Noncommutative Rings*, p. 20 — DART also records right composition length `3`).

As a *right* module over its diagonal `ℚ × k`, the ring is `(ℚ × k) ⊕ k`, with `ℚ × k` Artinian (a
product of two fields) and the off-diagonal `k` simple as a right `k`-module.  Every right ideal is
in particular a right `(ℚ × k)`-submodule, so the lattice of right ideals order-embeds into a
well-founded one — `isArtinianRing_op_trivSqZeroExt`, fed by `TriBimod.isSimpleModule_diagOp`.
(Note that the *left* side is genuinely different: `k` is infinite-dimensional over `ℚ`.) -/
@[dart_ring_property]
theorem P_63_right_R_20 : P_63.right R_20 := by
  have hart : IsArtinianRing (ℚ × R_17)ᵐᵒᵖ :=
    Function.Surjective.isArtinianRing
      (f := (RingEquiv.toOpposite (ℚ × R_17)).toRingHom)
      (RingEquiv.toOpposite (ℚ × R_17)).surjective
  have hsimpleB : IsSimpleModule R_17ᵐᵒᵖ (TriBimod ℚ R_17 R_17) := isSimpleModule_op_self R_17
  have hsimple : IsSimpleModule (ℚ × R_17)ᵐᵒᵖ (TriBimod ℚ R_17 R_17) :=
    TriBimod.isSimpleModule_diagOp hsimpleB
  exact isArtinianRing_op_trivSqZeroExt hsimple

end

section

open Triangular

/-! ### `RING_000020` is right serial (`PROP_000077`)

`R = [[ℚ, k], [0, k]]`.  The Peirce decomposition `R_R = e₁₁R ⊕ e₂₂R` (`rowOne ⊕ rowTwo`) has
uniserial summands: `rowTwo ≅ k_k` has a chain of right ideals because `k` is a field, and
`rowOne = [[ℚ, k], [0, 0]]` is uniserial by `Triangular.le_total_of_le_rowOne`: `k` is
divisible as a left `ℚ`-module, `ℚ` is a field, and the right `k`-submodules of `k` form a chain
(`k_k` is one-dimensional). -/

namespace R_20

theorem field_ideal_le_total {K : Type*} [Field K] (I J : Ideal K) : I ≤ J ∨ J ≤ I := by
  rcases Ideal.eq_bot_or_top I with rfl | rfl
  · exact Or.inl bot_le
  · exact Or.inr le_top

theorem submodule_le_total (X Y : Submodule R_17ᵐᵒᵖ R_17) : X ≤ Y ∨ Y ≤ X := by
  have key : ∀ Z : Submodule R_17ᵐᵒᵖ R_17, Z = ⊥ ∨ Z = ⊤ := by
    intro Z
    by_cases h : Z = ⊥
    · exact Or.inl h
    · right
      obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff Z).1 h
      rw [eq_top_iff]
      intro m _
      have : m = (MulOpposite.op (n⁻¹ * m) : R_17ᵐᵒᵖ) • n := by
        rw [op_smul_eq_mul]
        field_simp
      rw [this]
      exact Z.smul_mem _ hn
  rcases key X with rfl | rfl
  · exact Or.inl bot_le
  · exact Or.inr le_top

theorem divA (a : ℚ) (ha : a ≠ 0) (n : R_17) : ∃ n' : R_17, a • n' = n :=
  ⟨a⁻¹ • n, smul_inv_smul₀ ha n⟩

end R_20

/-- **`RING_000020` is right serial** (`PROP_000077`, `has_on_right`): `R_R = e₁₁R ⊕ e₂₂R` with
both summands uniserial. -/
@[dart_ring_property]
theorem P_77_right_R_20 : P_77.right R_20 := by
  refine ⟨Bool, fun i => cond i (rowTwo : Ideal (Triangular ℚ R_17 R_17)ᵐᵒᵖ) rowOne,
    ?_, ?_, ?_⟩
  · rw [iSupIndep_pair (i := true) (j := false) (by decide) (by decide)]
    exact disjoint_iff.mpr (by rw [inf_comm]; exact rowOne_inf_rowTwo)
  · rw [iSup_bool_eq]
    rw [sup_comm]
    exact rowOne_sup_rowTwo
  · rintro (_ | _) J K hJ hK
    · exact le_total_of_le_rowOne R_20.divA (ideal_le_total_op R_20.field_ideal_le_total)
        R_20.submodule_le_total hJ hK
    · exact le_total_of_le_rowTwo (ideal_le_total_op R_20.field_ideal_le_total) hJ hK

end

section

open MulOpposite

/-- **`RING_000020` is right CS (`PROP_000110`).** `[[ℚ, k], [0, k]]`: the off-diagonal `k` is a
simple right `k`-module on which `ℚ` acts faithfully (`TriangularRightCS.P_110_right`). -/
@[dart_ring_property]
theorem P_110_right_R_20 : P_110.right R_20 :=
  TriangularRightCS.P_110_right (A := ℚ) (B := R_17) (N := R_17)
    (fun n m hn => ⟨n⁻¹ * m, by
      rw [op_smul_eq_mul, mul_inv_cancel_left₀ hn]⟩)
    (fun a ha => ⟨1, by
      rw [Rat.smul_def, mul_one]
      exact_mod_cast ha⟩)

end

section

/-! ### `RING_000020` is not compressible

DART records `PROP_000144` for `[[ℚ, k], [0, k]]` as `has_on_left = false` with reason
*"check `e = [[0,0],[0,1]]`"*.

For that idempotent the corner ring `eRe` is the whole lower corner `k` — commutative, so it is
its own centre — whereas `e Z(R) e` only sees the `(2,2)` entries of central elements, and a
central `[[a, m], [0, b]]` has `b = a` (commuting with `[[0,1],[0,0]]` forces the two actions on
the bimodule to agree, and here they are `ℚ ↪ k` and multiplication by `b`).  So
`e Z(R) e = ℚ ⊊ k = Z(eRe)`, the gap being witnessed by any irrational constructible number —
`√2`, which is constructible because `k` is closed under square roots.
-/

/-- `√2` is a constructible number. -/
theorem R_17_sqrt_two_mem : Real.sqrt 2 ∈ R_17_subfield := by
  refine R_17_subfield_mem_constructibleSubfields 2 ?_ (by norm_num)
  have h1 : (1 : ℝ) ∈ R_17_subfield := one_mem _
  have h2 : (1 : ℝ) + 1 ∈ R_17_subfield := add_mem h1 h1
  rwa [show (1 : ℝ) + 1 = 2 from by norm_num] at h2

/-- `√2`, as an element of `RING_000017`. -/
noncomputable def R_17_sqrtTwo : R_17 := (⟨Real.sqrt 2, R_17_sqrt_two_mem⟩ : R_17_subfield)

theorem R_17_sqrtTwo_ne_ratCast (q : ℚ) : (q : R_17) ≠ R_17_sqrtTwo := by
  intro h
  have hval : ((q : R_17_subfield) : ℝ) = Real.sqrt 2 := congrArg Subtype.val h
  rw [SubfieldClass.coe_ratCast] at hval
  exact irrational_sqrt_two ⟨q, hval⟩

@[dart_ring_property]
theorem not_P_144_R_20 : ¬ P_144 R_20 := by
  refine Triangular.not_P_144_of_notMem_center_snd (A := ℚ) (B := R_17) (N := R_17)
    (fun _ _ => mul_comm _ _) R_17_sqrtTwo fun z hz hzs => ?_
  -- A central element acts the same way from both sides on the bimodule `k`.
  have h := Triangular.fst_smul_eq_op_snd_smul_of_mem_center (A := ℚ) (B := R_17) (N := R_17)
    hz 1
  have h1 : (z.fst.1 : R_17) = z.fst.2 := by
    have hl : z.fst.1 • (1 : R_17) = (z.fst.1 : R_17) := by
      rw [Rat.smul_def, mul_one]
    have hr : (MulOpposite.op z.fst.2 : R_17ᵐᵒᵖ) • (1 : R_17) = z.fst.2 := by
      change (1 : R_17) * z.fst.2 = z.fst.2
      rw [one_mul]
    rw [hl, hr] at h
    exact h
  exact R_17_sqrtTwo_ne_ratCast z.fst.1 (by rw [h1, hzs])

end

section

/-- `RING_000020` is **countable** (`PROP_000149`), because the field of constructible numbers
is (`R_17_card_eq`, `Rings/R_17/Dimension.lean`). -/
@[dart_ring_property]
theorem P_149_R_20 : P_149 R_20 := by
  dsimp [P_149]
  have : Countable R_17 := Cardinal.mk_le_aleph0_iff.mp (le_of_eq R_17_card_eq)
  exact inferInstanceAs (Countable ((ℚ × R_17) × R_17))

end

section

/-! ### `RING_000020 = [[ℚ, k], [0, k]]` is subdirectly irreducible (`PROP_000178`)

The monolith is `M = [[0, k], [0, 0]]`, the two-sided ideal generated by `mk 0 0 1`.  A nonzero
`x = [[a, n], [0, b]]` yields `mk 0 0 1`: if `a ≠ 0`, `x · mk 0 0 (1/a)`; if `a = 0 ≠ b`,
`mk 0 0 b⁻¹ · x`; if `a = b = 0` then `n ≠ 0` and `x · mk 0 n⁻¹ 0`. -/

/-- `PROP_000178` (subdirectly irreducible) holds for `RING_000020`. -/
@[dart_ring_property]
theorem P_178_R_20 : P_178 R_20 := by
  have h01 : (R_20.mk 0 0 1 : R_20) ≠ 0 := by
    rw [← R_20.mk_zero]
    intro h
    have := (R_20.mk_eq_mk_iff.1 h).2.2
    norm_num at this
  refine ⟨TwoSidedIdeal.span {R_20.mk 0 0 1}, ?_, fun J hJ => ?_⟩
  · intro h
    have hmem := TwoSidedIdeal.subset_span (R := R_20) (s := {R_20.mk 0 0 1})
      (Set.mem_singleton _)
    rw [h] at hmem
    exact h01 ((TwoSidedIdeal.mem_bot _).1 hmem)
  · rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff]
    obtain ⟨x, hxJ, hx0⟩ : ∃ x ∈ J, x ≠ 0 := by
      by_contra h
      push Not at h
      exact hJ (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot _).2 (h x hx))
    obtain ⟨a, b, m, rfl⟩ := R_20.exists_mk x
    change R_20.mk 0 0 1 ∈ J
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · have hm : m ≠ 0 := by
          rintro rfl
          apply hx0
          rw [ha, hb, ← R_20.mk_zero]
        have key : R_20.mk 0 0 1 = R_20.mk a b m * R_20.mk 0 m⁻¹ 0 := by
          rw [ha, hb, R_20.mk_mul_mk, R_20.mk_eq_mk_iff]
          refine ⟨by simp, by simp, ?_⟩
          simp [hm]
        rw [key]
        exact J.mul_mem_right _ _ hxJ
      · have key : R_20.mk 0 0 1 = R_20.mk 0 0 b⁻¹ * R_20.mk a b m := by
          rw [ha, R_20.mk_mul_mk, R_20.mk_eq_mk_iff]
          refine ⟨by simp, by simp, ?_⟩
          simp [hb]
        rw [key]
        exact J.mul_mem_left _ _ hxJ
    · have ha' : (a : R_17) ≠ 0 := by exact_mod_cast ha
      have key : R_20.mk 0 0 1 = R_20.mk a b m * R_20.mk 0 0 (a : R_17)⁻¹ := by
        rw [R_20.mk_mul_mk, R_20.mk_eq_mk_iff]
        refine ⟨by simp, by simp, ?_⟩
        simp [ha']
      rw [key]
      exact J.mul_mem_right _ _ hxJ

end

end DartLean
