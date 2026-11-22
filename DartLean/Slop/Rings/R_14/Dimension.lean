module

public import DartLean.Slop.Rings.R_14.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Triangular.UpperTriLoewy
public import DartLean.Slop.Triangular.UpperTriUniform
public import Mathlib.Data.Rat.Encodable

@[expose] public section

namespace DartLean

/-- **DART's recorded cardinality `ℵ₀` for `RING_000014`.**  `T_n(ℚ)` is countable, being a
subtype of the countable `M_n(ℚ)`, and infinite (embed `ℚ` into a fixed diagonal entry, which is
on the boundary of the upper-triangular band). -/
@[dart_ring_fact]
theorem R_14_card_eq (prm : R_14.Param) : Cardinal.mk (R_14 prm) = Cardinal.aleph0 := by
  have hc : Countable (R_14 prm) := by
    change Countable (UpperTri.UT prm.n ℚ)
    have : Countable (Matrix (Fin prm.n) (Fin prm.n) ℚ) := by
      change Countable (Fin prm.n → Fin prm.n → ℚ); infer_instance
    infer_instance
  have hi : Infinite (R_14 prm) := by
    change Infinite (UpperTri.UT prm.n ℚ)
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin prm.n))
    refine Infinite.of_injective (fun q : ℚ =>
      (⟨Matrix.of (fun a b => if a = i ∧ b = i then q else 0), ?_⟩ : UpperTri.UT prm.n ℚ)) ?_
    · rw [UpperTri.mem_UT_iff]
      intro a b hab
      simp only [Matrix.of_apply]
      rw [ite_eq_right]
      rintro ⟨rfl, rfl⟩
      omega
    · intro q q' h
      have h2 := congrArg Subtype.val h
      simpa using congrFun (congrFun h2 i) i
  exact Cardinal.mk_eq_aleph0 _

/-- **`RING_000014` has classical Krull dimension `0`** (`DIM_000001`).  `T_n(ℚ)` is Artinian
(`UpperTri.isArtinianRing_UT`), and every nontrivial Artinian ring has classical Krull
dimension `0`. -/
@[dart_ring_fact]
theorem R_14_krullDim_eq (prm : R_14.Param) :
    ringClassicalKrullDim (R_14 prm) = 0 := by
  have h : IsArtinianRing (R_14 prm) := UpperTri.isArtinianRing_UT prm.n ℚ
  exact @ringClassicalKrullDim_eq_zero_of_isArtinianRing (R_14 prm) _ _ h

/-! ## `DIM_000002` (composition length) `= n(n+1)/2`, both sides

DaRT records `left_dimension = right_dimension = $n(n+1)/2$` for `RING_000014`.  Both come from
`UpperTri.length_UT_eq` / `UpperTri.length_op_UT_eq`: the left ideal lattice of `T_n(K)` contains
the strict staircase chain `UpperTri.headSeries` of length `n(n+1)/2`, and — since every left
ideal is in particular a `K`-subspace — it embeds into the `K`-subspace lattice, whose Krull
dimension is `dim_K T_n(K) = n(n+1)/2`.  The right-hand value is the left one transported along
the antidiagonal reflection `UpperTri.antiEquivOp`. -/

/-- **`RING_000014` has composition length `n(n+1)/2` on the left** (`DIM_000002`). -/
@[dart_ring_fact]
theorem R_14_length_eq (prm : R_14.Param) :
    Module.length (R_14 prm) (R_14 prm) = ((prm.n * (prm.n + 1) / 2 : ℕ) : ℕ∞) :=
  UpperTri.length_UT_eq prm.n ℚ

/-- **`RING_000014` has composition length `n(n+1)/2` on the right** (`DIM_000002`). -/
@[dart_ring_fact]
theorem R_14_length_op_eq (prm : R_14.Param) :
    Module.length (R_14 prm)ᵐᵒᵖ (R_14 prm)ᵐᵒᵖ = ((prm.n * (prm.n + 1) / 2 : ℕ) : ℕ∞) :=
  UpperTri.length_op_UT_eq prm.n ℚ

/-! ## `DIM_000007` (Loewy length) `= n`, both sides -/

/-- **`RING_000014` has Loewy length `n` on the left** (`DIM_000007`): `J(T_n)^n = 0 ≠ J(T_n)^(n-1)`
and `T_n / J` is semisimple. -/
@[dart_ring_fact]
theorem R_14_loewyLength_eq (prm : R_14.Param) :
    loewyLengthLeft (R_14 prm) = ((prm.n : ℕ) : WithTop Ordinal.{0}) := by
  have key : ∀ m d : ℕ, m = d + 1 →
      loewyLengthLeft (UpperTri.UT m ℚ) = ((m : ℕ) : WithTop Ordinal.{0}) := by
    rintro m d rfl
    exact UpperTri.loewyLengthLeft_eq (K := ℚ) d
  exact key prm.n (prm.n - 1) (by have := prm.one_lt_n; omega)

/-- **`RING_000014` has Loewy length `n` on the right** (`DIM_000007`). -/
@[dart_ring_fact]
theorem R_14_loewyLength_op_eq (prm : R_14.Param) :
    loewyLengthLeft (R_14 prm)ᵐᵒᵖ = ((prm.n : ℕ) : WithTop Ordinal.{0}) := by
  rw [← loewyLengthRight_eq_loewyLengthLeft_op]
  have key : ∀ m d : ℕ, m = d + 1 →
      loewyLengthRight (UpperTri.UT m ℚ) = ((m : ℕ) : WithTop Ordinal.{0}) := by
    rintro m d rfl
    exact UpperTri.loewyLengthRight_eq (K := ℚ) d
  exact key prm.n (prm.n - 1) (by have := prm.one_lt_n; omega)

/-! ## `DIM_000006` (uniform dimension) `= n`, both sides -/

/-- **`RING_000014` has uniform dimension `n` on the left** (`DIM_000006`): `T_n` is the sum of its
`n` uniform columns `T_n · Eᵢᵢ`. -/
@[dart_ring_fact]
theorem R_14_udim_eq (prm : R_14.Param) : udim (R_14 prm) (R_14 prm) = prm.n :=
  UpperTri.udim_UT_eq (K := ℚ) (by have := prm.one_lt_n; omega)

/-- **`RING_000014` has uniform dimension `n` on the right** (`DIM_000006`). -/
@[dart_ring_fact]
theorem R_14_udim_op_eq (prm : R_14.Param) : udim (R_14 prm)ᵐᵒᵖ (R_14 prm)ᵐᵒᵖ = prm.n :=
  UpperTri.udim_op_UT_eq (K := ℚ) (by have := prm.one_lt_n; omega)

end DartLean
