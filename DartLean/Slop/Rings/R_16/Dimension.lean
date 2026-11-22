module

public import DartLean.Slop.Rings.R_16.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Triangular.UpperTriLoewy
public import DartLean.Slop.Triangular.UpperTriUniform

@[expose] public section

namespace DartLean

/-- **`RING_000016` has classical Krull dimension `0`** (`DIM_000001`).  `T_n(F_2)` is Artinian
(`UpperTri.isArtinianRing_UT`, from the finite-dimensionality `UpperTri.entryEquiv` supplies), and
every nontrivial Artinian ring has classical Krull dimension `0`. -/
@[dart_ring_fact]
theorem R_16_krullDim_eq (prm : R_16.Param) :
    ringClassicalKrullDim (R_16 prm) = 0 := by
  have h : IsArtinianRing (R_16 prm) := UpperTri.isArtinianRing_UT prm.n (ZMod 2)
  exact @ringClassicalKrullDim_eq_zero_of_isArtinianRing (R_16 prm) _ _ h

/-- **DART's recorded cardinality `2^{n(n+1)/2}` for `RING_000016`** (`DIM_000003`). -/
@[dart_ring_fact]
theorem R_16_card_eq (prm : R_16.Param) :
    Cardinal.mk (R_16 prm) = 2 ^ (prm.n * (prm.n + 1) / 2) := by
  have h2 : Cardinal.mk (ZMod 2) = 2 := by
    rw [← Nat.cast_card, Nat.card_eq_fintype_card, ZMod.card]
    norm_num
  change Cardinal.mk (UpperTri.UT prm.n (ZMod 2)) = 2 ^ (prm.n * (prm.n + 1) / 2)
  rw [UpperTri.card_UT_eq prm.n, h2]

/-! ## `DIM_000002` (composition length) `= n(n+1)/2`, both sides

DaRT records `left_dimension = right_dimension = $n(n+1)/2$` for `RING_000016`.  Both come from
`UpperTri.length_UT_eq` / `UpperTri.length_op_UT_eq`: the left ideal lattice of `T_n(K)` contains
the strict staircase chain `UpperTri.headSeries` of length `n(n+1)/2`, and — since every left
ideal is in particular a `K`-subspace — it embeds into the `K`-subspace lattice, whose Krull
dimension is `dim_K T_n(K) = n(n+1)/2`.  The right-hand value is the left one transported along
the antidiagonal reflection `UpperTri.antiEquivOp`. -/

/-- **`RING_000016` has composition length `n(n+1)/2` on the left** (`DIM_000002`). -/
@[dart_ring_fact]
theorem R_16_length_eq (prm : R_16.Param) :
    Module.length (R_16 prm) (R_16 prm) = ((prm.n * (prm.n + 1) / 2 : ℕ) : ℕ∞) :=
  UpperTri.length_UT_eq prm.n (ZMod 2)

/-- **`RING_000016` has composition length `n(n+1)/2` on the right** (`DIM_000002`). -/
@[dart_ring_fact]
theorem R_16_length_op_eq (prm : R_16.Param) :
    Module.length (R_16 prm)ᵐᵒᵖ (R_16 prm)ᵐᵒᵖ = ((prm.n * (prm.n + 1) / 2 : ℕ) : ℕ∞) :=
  UpperTri.length_op_UT_eq prm.n (ZMod 2)

/-! ## `DIM_000007` (Loewy length) `= n`, both sides -/

/-- **`RING_000016` has Loewy length `n` on the left** (`DIM_000007`): `J(T_n)^n = 0 ≠ J(T_n)^(n-1)`
and `T_n / J` is semisimple. -/
@[dart_ring_fact]
theorem R_16_loewyLength_eq (prm : R_16.Param) :
    loewyLengthLeft (R_16 prm) = ((prm.n : ℕ) : WithTop Ordinal.{0}) := by
  have key : ∀ m d : ℕ, m = d + 1 →
      loewyLengthLeft (UpperTri.UT m (ZMod 2)) = ((m : ℕ) : WithTop Ordinal.{0}) := by
    rintro m d rfl
    exact UpperTri.loewyLengthLeft_eq (K := (ZMod 2)) d
  exact key prm.n (prm.n - 1) (by have := prm.one_lt_n; omega)

/-- **`RING_000016` has Loewy length `n` on the right** (`DIM_000007`). -/
@[dart_ring_fact]
theorem R_16_loewyLength_op_eq (prm : R_16.Param) :
    loewyLengthLeft (R_16 prm)ᵐᵒᵖ = ((prm.n : ℕ) : WithTop Ordinal.{0}) := by
  rw [← loewyLengthRight_eq_loewyLengthLeft_op]
  have key : ∀ m d : ℕ, m = d + 1 →
      loewyLengthRight (UpperTri.UT m (ZMod 2)) = ((m : ℕ) : WithTop Ordinal.{0}) := by
    rintro m d rfl
    exact UpperTri.loewyLengthRight_eq (K := (ZMod 2)) d
  exact key prm.n (prm.n - 1) (by have := prm.one_lt_n; omega)

/-! ## `DIM_000006` (uniform dimension) `= n`, both sides -/

/-- **`RING_000016` has uniform dimension `n` on the left** (`DIM_000006`): `T_n` is the sum of its
`n` uniform columns `T_n · Eᵢᵢ`. -/
@[dart_ring_fact]
theorem R_16_udim_eq (prm : R_16.Param) : udim (R_16 prm) (R_16 prm) = prm.n :=
  UpperTri.udim_UT_eq (K := (ZMod 2)) (by have := prm.one_lt_n; omega)

/-- **`RING_000016` has uniform dimension `n` on the right** (`DIM_000006`). -/
@[dart_ring_fact]
theorem R_16_udim_op_eq (prm : R_16.Param) : udim (R_16 prm)ᵐᵒᵖ (R_16 prm)ᵐᵒᵖ = prm.n :=
  UpperTri.udim_op_UT_eq (K := (ZMod 2)) (by have := prm.one_lt_n; omega)

end DartLean
