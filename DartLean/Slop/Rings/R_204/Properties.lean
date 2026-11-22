module

public import DartLean.Slop.Matrix.MatrixColumnIdeal
public import DartLean.Slop.Matrix.MatrixTwoConnected
public import DartLean.Slop.Rings.R_169.P_107
public import DartLean.Slop.Rings.R_204.Def
public import DartLean.Slop.Rings.R_169.P_37
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.Rings.R_169.GradedSummand

@[expose] public section

/-! # `R_204`: ring-property facts

Proofs of `P_m` facts about `R_204` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- The involution `u = e₀₁ + e₁₀ = !![0, 1; 1, 0]` of `M₂(R_169)`. -/
noncomputable def R_204_swap : R_204 := !![0, 1; 1, 0]

theorem R_204_swap_sq : R_204_swap * R_204_swap = 1 := by
  change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R_169) * !![0, 1; 1, 0]
      = (1 : Matrix (Fin 2) (Fin 2) R_169)
  rw [Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem R_204_swap_not_isNilpotent : ¬ IsNilpotent R_204_swap := by
  rintro ⟨n, hn⟩
  have hpow : R_204_swap ^ n * R_204_swap ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, pow_two, R_204_swap_sq, one_pow]
  rw [hn, mul_zero] at hpow
  exact one_ne_zero hpow.symm

theorem R_204_e10_sq : R_204_e10 * R_204_e10 = 0 := by
  change (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R_169) * !![0, 0; 1, 0]
      = (0 : Matrix (Fin 2) (Fin 2) R_169)
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem R_204_e01_add_e10 : R_204_e01 + R_204_e10 = R_204_swap := by
  change (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R_169) + !![0, 0; 1, 0]
      = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R_169)
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- DART records `PROP_000033` (NI ring) as **false** for `RING_000204`: `e₀₁` and `e₁₀` are
nilpotent but their sum, the involution `!![0, 1; 1, 0]`, is a unit, hence not nilpotent — so the
nilpotents of `M₂(R_169)` are not closed under addition. -/
@[dart_ring_property]
theorem not_P_33_R_204 : ¬ P_33 R_204 := by
  dsimp [P_33]
  rintro ⟨hadd, -, -⟩
  refine R_204_swap_not_isNilpotent ?_
  rw [← R_204_e01_add_e10]
  exact hadd _ _ ⟨2, by rw [pow_two]; exact R_204_e01_sq⟩ ⟨2, by rw [pow_two]; exact R_204_e10_sq⟩

end

section

/-- DART records `PROP_000040` (Abelian) as **false** for `RING_000204`: the diagonal idempotent
`e₀₀` of `M₂(R_169)` is not central, since `e₀₀ e₀₁ = e₀₁` but `e₀₁ e₀₀ = 0`. -/
@[dart_ring_property]
theorem not_P_40_R_204 : ¬ P_40 R_204 := by
  dsimp [P_40]
  intro h
  have hidem : IsIdempotentElem R_204_e00 := by
    change (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_169) * !![1, 0; 0, 0]
        = (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_169)
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h01 := h R_204_e00 hidem R_204_e01
  have h01' : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_169) * !![0, 1; 0, 0]
      = !![0, 1; 0, 0] * !![1, 0; 0, 0] := h01
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at h01'
  have := congrFun (congrFun h01' 0) 1
  simp at this

end

section

/-- **`RING_000204 = M₂(R_169)` has ACC on principal left ideals** (`PROP_000088`).  The left
ideal `M₂(C)·a` is determined by the row span of `a`, so it suffices that `C²` has ACC on
`2`-generated submodules (`R_169.P_88_left_of_twoAcc`).  For `C = R_169` this holds
because `C/ℚγ` is the degree-`0` part of a `ℤ`-graded polynomial ring `E` (a direct summand), and
`E²` has ACC on `2`-generated submodules (Heinzer–Lantz, `MvPolyTwoAcc`); see
`R_169.twoAcc`. -/
@[dart_ring_property]
theorem P_88_left_R_204 : P_88.left R_204 :=
  R_169.P_88_left_of_twoAcc R_169.twoAcc

/-- **`RING_000204` has ACC on principal right ideals**, by transposition (`R_169` is
commutative). -/
@[dart_ring_property]
theorem P_88_right_R_204 : P_88.right R_204 :=
  (MatrixTwoConn.left_iff_right (C := R_169) (n := Fin 2) P_88).mp P_88_left_R_204

end

section

/-- **`RING_000204 = M₂(R_169)` is left Ore** (`PROP_000094`): a regular `s ∈ M₂(C)` (`C`
commutative) has regular determinant, and `r · adj s · s = (det s · 1) · r`
(`MatrixTwoConn.P_94_left`). -/
@[dart_ring_property]
theorem P_94_left_R_204 : P_94.left R_204 := MatrixTwoConn.P_94_left (C := R_169)

/-- **`RING_000204` is right Ore**, by transposition (`R_169` is commutative). -/
@[dart_ring_property]
theorem P_94_right_R_204 : P_94.right R_204 :=
  (MatrixTwoConn.left_iff_right (C := R_169) (n := Fin 2) P_94).mp P_94_left_R_204

end

section

/-- **`RING_000204 = M₂(R_169)` does not have a simple left socle** (`PROP_000098`).  `ℚγ` is a
minimal ideal of `R_169` (`R_169.isAtom_span_γ`), so the two columns `(ℚγ)²` of `M₂(R_169)` are
independent minimal left ideals inside the socle (`MatrixColumn.not_P_98_left_of_isAtom`). -/
@[dart_ring_property]
theorem not_P_98_left_R_204 : ¬ P_98.left R_204 :=
  MatrixColumn.not_P_98_left_of_isAtom (C := R_169) R_169.isAtom_span_γ

/-- **`RING_000204` does not have a simple right socle**, by transposition. -/
@[dart_ring_property]
theorem not_P_98_right_R_204 : ¬ P_98.right R_204 := fun h =>
  not_P_98_left_R_204 ((MatrixTwoConn.left_iff_right (C := R_169) (n := Fin 2) P_98).mpr h)

end

section

/-- **`RING_000204 = M₂(R_169)` is not left simple-injective** (`PROP_000107`).  Left
simple-injectivity descends from `Mₙ(C)` to `C` (lift a bad map `φ : J → C` column-wise,
`MatrixColumn.P_107_left_of_matrix`), and `R_169` is not left simple-injective
(`not_P_107_left_R_169`: `r b₁ ↦ r γ`). -/
@[dart_ring_property]
theorem not_P_107_left_R_204 : ¬ P_107.left R_204 := fun h =>
  not_P_107_left_R_169 (MatrixColumn.P_107_left_of_matrix (C := R_169) (n := Fin 2) 0 h)

/-- **`RING_000204` is not right simple-injective**, by transposition. -/
@[dart_ring_property]
theorem not_P_107_right_R_204 : ¬ P_107.right R_204 := fun h =>
  not_P_107_left_R_204 ((MatrixTwoConn.left_iff_right (C := R_169) (n := Fin 2) P_107).mpr h)

end

section

/-- **`RING_000204 = M₂(R_169)` is compressible** (`PROP_000144`).  `R_169` is commutative with
only the idempotents `0`, `1` (`P_37_R_169`), so every nonzero idempotent of `M₂(R_169)` is `1` or
has trace `1`, and `∑ Eᵢⱼ e Eⱼᵢ = tr(e) · 1` shows it is full (`MatrixTwoConn.p144`). -/
@[dart_ring_property]
theorem P_144_R_204 : P_144 R_204 := MatrixTwoConn.p144 (C := R_169) P_37_R_169

end

section

/-- **`RING_000204 = M₂(R_169)` is not left McCoy** (`PROP_000156`): a `2 × 2` matrix ring over a
nonzero ring never is (Camillo–Nielsen Prop. 10.2; `MatrixTwoConn.not_P_156_left`). -/
@[dart_ring_property]
theorem not_P_156_left_R_204 : ¬ P_156.left R_204 := MatrixTwoConn.not_P_156_left (C := R_169)

/-- **`RING_000204` is not right McCoy**, by transposition. -/
@[dart_ring_property]
theorem not_P_156_right_R_204 : ¬ P_156.right R_204 := fun h =>
  not_P_156_left_R_204 ((MatrixTwoConn.left_iff_right (C := R_169) (n := Fin 2) P_156).mpr h)

end

section

/-- **`RING_000204 = M₂(R_169)` is IC** (`PROP_000158`).  `R_169` is commutative and connected
(`P_37_R_169`), so a regular `x = x y x` with `e = x y` of rank one has `adj e = 1 - e`, and the
adjugates of `x`, `y` identify the complements `1 - xy`, `1 - yx`, giving a unit `u` with
`x u x = x` (`MatrixTwoConn.ic`). -/
@[dart_ring_property]
theorem P_158_R_204 : P_158 R_204 := MatrixTwoConn.ic (C := R_169) P_37_R_169

end

end DartLean
