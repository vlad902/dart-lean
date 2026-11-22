module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_181.P_70
public import DartLean.Slop.Rings.R_181.P_71
public import DartLean.Slop.Rings.R_181.Krull
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Radicals.PrimeRadical

@[expose] public section

namespace DartLean

section DiagonalCharacters

namespace BlockDoubling

/-! # The two diagonal characters of `⟵lim T_{2^n}(ℚ)`

On an upper-triangular ring a diagonal entry is multiplicative, so each index `i ∈ I n` gives a
ring hom `T_{2^n}(ℚ) → ℚ`.  The doubling `A ↦ [[A,0],[0,A]]` repeats each diagonal entry twice,
so a *compatible* choice of indices — always take the same block digit `b ∈ {0,1}` — gives a ring
hom on the direct limit.  The two choices `b = 0` and `b = 1` already differ at level `1`. -/

/-- The `i`-th diagonal entry, as a ring hom `T_{2^n}(ℚ) →+* ℚ`. -/
def diagHom (n : ℕ) (i : I n) : Tri n →+* ℚ where
  toFun A := (A : Mat n) i i
  map_one' := Matrix.one_apply_eq i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' A B := DartLean.R_181.diag_mul A B i

@[simp] theorem diagHom_apply (n : ℕ) (i : I n) (A : Tri n) :
    diagHom n i A = (A : Mat n) i i := rfl

/-- The compatible index sequence with constant block digit `b`. -/
def ptb (b : Fin 2) : ∀ n, I n
  | 0 => PUnit.unit
  | n + 1 => (ptb b n, b)

@[simp] theorem ptb_succ (b : Fin 2) (n : ℕ) : ptb b (n + 1) = (ptb b n, b) := rfl

theorem diagHom_dblUT (n : ℕ) (i : I n) (k : Fin 2) (A : Tri n) :
    diagHom (n + 1) (i, k) (dblUT n A) = diagHom n i A := by
  change dbl n (A : Mat n) ((i, k) : I (n + 1)) ((i, k) : I (n + 1)) = _
  rw [dbl_apply, ite_eq_left rfl]
  rfl

theorem diagHom_triHom (b : Fin 2) (n m : ℕ) (h : n ≤ m) (A : Tri n) :
    diagHom m (ptb b m) (triHom n m h A) = diagHom n (ptb b n) A := by
  induction m, h using Nat.le_induction with
  | base => rw [triHom, tower_self]; rfl
  | succ m hm ih =>
      rw [triHom, tower_succ dblUT n m hm, RingHom.comp_apply, ptb_succ, diagHom_dblUT]
      exact ih

end BlockDoubling

open BlockDoubling

/-- The `b`-diagonal character of `R_181`. -/
noncomputable def diagLimit (b : Fin 2) : R_181 →+* ℚ :=
  DirectLimit.Ring.lift Tri (fun i j h => triHom i j h) ℚ (fun n => diagHom n (ptb b n))
    (fun i j hij x => diagHom_triHom b i j hij x)

@[simp] theorem diagLimit_ι (b : Fin 2) (n : ℕ) (x : Tri n) :
    diagLimit b (R_181.ι n x) = diagHom n (ptb b n) x := rfl

end DiagonalCharacters

namespace R_181

open BlockDoubling

/-- The strictly upper triangular part of `T_{2^n}(ℚ)`, as a single matrix: `1` above the
diagonal, `0` elsewhere.  For `n = 1` this is the matrix unit `[[0,1],[0,0]]`. -/
def sutMat (n : ℕ) : Mat n := fun i j => if rk n i < rk n j then 1 else 0

theorem sutMat_mem_UT (n : ℕ) : sutMat n ∈ UT n := by
  intro i j h
  rw [sutMat, ite_eq_right (by omega)]

theorem sut_sutMat (n : ℕ) : SUT n (sutMat n) := by
  intro i j h
  rw [sutMat, ite_eq_right (by omega)]

/-- The `2 × 2` matrix unit `[[0,1],[0,0]]`, as an element of `T_2(ℚ)`. -/
def sutWitness : Tri 1 := ⟨sutMat 1, sutMat_mem_UT 1⟩

theorem sutWitness_ne_zero : sutWitness ≠ 0 := by
  intro h
  have hval : sutMat 1 = 0 := congrArg Subtype.val h
  have h1 : sutMat 1 ((default : I 0), (0 : Fin 2)) ((default : I 0), (1 : Fin 2)) = 1 := by
    rw [sutMat, ite_eq_left]
    change (0 : ℕ) * 2 ^ 0 + rk 0 default < 1 * 2 ^ 0 + rk 0 default
    simp [rk]
  rw [hval] at h1
  exact absurd h1 (by norm_num)

/-- The nonzero radical element of `RING_000181`. -/
noncomputable def jacWitness : R_181 := ι 1 sutWitness

theorem jacWitness_ne_zero : jacWitness ≠ 0 := by
  intro h
  refine sutWitness_ne_zero (ι_injective 1 ?_)
  rw [map_zero]
  exact h

end R_181

/-- **`#R_181 = ℵ₀`** (DART `DIM_000003`): countable and of characteristic zero (the canonical map from `T_1(ℚ)` is injective). -/
@[dart_ring_fact]
theorem R_181_card_eq : Cardinal.mk R_181 = Cardinal.aleph0 := by
  have : Countable R_181 := R_181_countable
  exact mk_eq_aleph0_of_ratHom ((R_181.ι 0).comp (algebraMap ℚ (BlockDoubling.Tri 0)))

/-- **`DIM_000004` (left) for `RING_000181`: global dimension `2`.**  `R_181` is countable and
left semihereditary (so `gl.dim ≤ 2` by Auslander's filtration argument) but not left hereditary. -/
@[dart_ring_fact]
theorem R_181_globalDimension_eq : globalDimension.{0} R_181 = 2 := by
  have : Countable R_181 := P_149_R_181
  exact DartLean.globalDimension_eq_two_of_countable_of_P_71_left P_71_left_R_181
    not_P_70_left_R_181

/-- **`DIM_000004` (right) for `RING_000181`: global dimension `2`** (the same argument on
`R_181ᵐᵒᵖ`, which is countable, left semihereditary and not left hereditary). -/
@[dart_ring_fact]
theorem R_181_globalDimension_op_eq : globalDimension.{0} R_181ᵐᵒᵖ = 2 := by
  have : Countable R_181 := P_149_R_181
  have : Countable R_181ᵐᵒᵖ := Function.Injective.countable MulOpposite.unop_injective
  exact DartLean.globalDimension_eq_two_of_countable_of_P_71_left P_71_right_R_181
    not_P_70_right_R_181

/-- **`DIM_000001` for `RING_000181`: classical Krull dimension `1`.**  `0` is prime
(`P_9_R_181`), every nonzero prime contains the radical and is then maximal among proper ideals
(`R_181.eq_of_le`), and the kernel of a diagonal character is a nonzero prime. -/
@[dart_ring_fact]
theorem R_181_krullDim_eq : ringClassicalKrullDim R_181 = 1 := by
  have hbot : IsPrimeIdeal (⊥ : TwoSidedIdeal R_181) := isPrimeIdeal_bot_of_P_9 P_9_R_181
  refine le_antisymm (ringClassicalKrullDim_le_one_of fun P Q hP hb hQ hPQ =>
    R_181.eq_of_le hP hb hQ hPQ) ?_
  refine one_le_ringClassicalKrullDim_of_lt hbot (isPrimeIdeal_ker (diagLimit 0))
    (lt_of_le_of_ne bot_le fun h => R_181.jacWitness_ne_zero ?_)
  have hmem : R_181.jacWitness ∈ TwoSidedIdeal.ker (diagLimit 0) := by
    rw [TwoSidedIdeal.mem_ker, R_181.jacWitness, diagLimit_ι, BlockDoubling.diagHom_apply]
    exact ite_eq_right (t := (1 : ℚ)) (lt_irrefl (BlockDoubling.rk 1 (BlockDoubling.ptb 0 1)))
  rw [← h] at hmem
  exact (TwoSidedIdeal.mem_bot _).mp hmem

@[dart_ring_fact]
theorem R_181_krullDim_op_eq : ringClassicalKrullDim R_181ᵐᵒᵖ = 1 := by
  rw [ringClassicalKrullDim_op]
  exact R_181_krullDim_eq

end DartLean
