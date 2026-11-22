module

public import DartLean.Slop.RingProperties.P_158.Meta
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Matrix.CompressibleRules
public import DartLean.Slop.Distributive.McCoyRules
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace DartLean

/-! # `2 × 2` matrices over a connected commutative ring

`C` is a commutative ring whose only idempotents are `0` and `1`.  Then every idempotent of
`M₂(C)` is `0`, `1`, or of "rank one" (`tr e = 1`, `det e = 0`, so `adj e = 1 - e`).  From this:

* `MatrixTwoConn.regUReg` / `ic`: `M₂(C)` has internal cancellation (`PROP_000158`) — the
  adjugate identifies the complements of two isomorphic rank-one summands;
* `MatrixTwoConn.p144`: `M₂(C)` is compressible (`PROP_000144`) — every nonzero idempotent is
  full, as `∑ Eᵢⱼ e Eⱼᵢ = tr(e) · 1`.

Valid for any commutative `C` (no connectedness):
* `MatrixTwoConn.P_94_left`: `M₂(C)` is left Ore (`PROP_000094`): a regular `s` has regular
  determinant (`2 × 2` McCoy), and `r · adj s · s = (det s · 1) · r`;
* `MatrixTwoConn.not_P_156_left`: `M₂(C)` is not left McCoy (`PROP_000156`) for nontrivial `C`;
* `MatrixTwoConn.left_iff_right`: transposition moves every one-sided property across.
-/

namespace MatrixTwoConn

open _root_.Matrix

universe u

variable {C : Type u} [CommRing C]

/-- Transposition identifies `M₂(C)` with its opposite, so left and right versions of any ring
property agree. -/
theorem left_iff_right {n : Type u} [Fintype n] [DecidableEq n] (P : RingProperty) :
    P.left (Matrix n n C) ↔ P.right (Matrix n n C) :=
  ⟨P.well_defined (Matrix.transposeRingEquiv n C),
    P.well_defined (Matrix.transposeRingEquiv n C).symm⟩

/-- Cayley–Hamilton for `2 × 2` matrices. -/
theorem mul_self_eq (e : Matrix (Fin 2) (Fin 2) C) : e * e = e.trace • e - e.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      ] <;> ring

/-- **Idempotents of `M₂(C)`**, `C` connected: `0`, `1`, or trace one and determinant zero. -/
theorem idem_cases (hC : ∀ c : C, IsIdempotentElem c → c = 0 ∨ c = 1)
    {e : Matrix (Fin 2) (Fin 2) C} (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 ∨ (e.trace = 1 ∧ e.det = 0) := by
  have hd : IsIdempotentElem e.det := by
    unfold IsIdempotentElem
    rw [← Matrix.det_mul, he.eq]
  rcases hC _ hd with h0 | h1
  · have hte : e = e.trace • e := by
      have := mul_self_eq e
      rw [he.eq, h0, zero_smul, sub_zero] at this
      exact this
    have ht : IsIdempotentElem e.trace := by
      have := congrArg Matrix.trace hte
      rw [Matrix.trace_smul, smul_eq_mul] at this
      exact this.symm
    rcases hC _ ht with h | h
    · left
      rw [hte, h, zero_smul]
    · exact Or.inr (Or.inr ⟨h, h0⟩)
  · right; left
    have hu : IsUnit e := (Matrix.isUnit_iff_isUnit_det e).mpr (h1 ▸ isUnit_one)
    exact hu.mul_left_cancel (by rw [he.eq, mul_one])

/-- For a trace-one `2 × 2` matrix, `adj e = 1 - e`. -/
theorem adjugate_eq_one_sub {e : Matrix (Fin 2) (Fin 2) C} (h : e.trace = 1) :
    adjugate e = 1 - e := by
  rw [Matrix.trace_fin_two] at h
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linear_combination h

/-- **`M₂(C)` has internal cancellation** (elementwise form: regular elements are unit-regular). -/
theorem regUReg [Nontrivial C] (hC : ∀ c : C, IsIdempotentElem c → c = 0 ∨ c = 1) :
    P158.RegUReg (Matrix (Fin 2) (Fin 2) C) := by
  rintro x ⟨y0, hxy0⟩
  obtain ⟨y, hy⟩ : ∃ y, y = y0 * x * y0 := ⟨_, rfl⟩
  have hxyx : x * y * x = x := by
    calc x * y * x = (x * y0 * x) * y0 * x := by rw [hy]; simp only [mul_assoc]
      _ = x := by rw [hxy0, hxy0]
  have hyxy : y * x * y = y := by
    have h' : ∀ z, y0 * (x * y0 * x) * z = y0 * x * z := fun z => by rw [hxy0]
    calc y * x * y = y0 * (x * y0 * x) * (y0 * x * y0) := by rw [hy]; simp only [mul_assoc]
      _ = y0 * (x * y0 * x) * y0 := by rw [h']; simp only [mul_assoc]
      _ = y := by rw [h', hy]
  have he : IsIdempotentElem (x * y) := by
    change x * y * (x * y) = x * y
    rw [← mul_assoc, hxyx]
  have hf : IsIdempotentElem (y * x) := by
    change y * x * (y * x) = y * x
    rw [← mul_assoc, hyxy]
  have htr : (x * y).trace = (y * x).trace := _root_.Matrix.trace_mul_comm x y
  rcases idem_cases hC he with h0 | h1 | ⟨het, -⟩
  · refine ⟨1, ?_⟩
    have : x = 0 := by rw [← hxyx, h0, zero_mul]
    simp [this]
  · have hyx : y * x = 1 := mul_eq_one_comm.mp h1
    exact ⟨⟨y, x, hyx, h1⟩, hxyx⟩
  · have hf1 : (y * x).trace = 1 := htr ▸ het
    obtain ⟨a, ha⟩ : ∃ a, a = adjugate x := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = adjugate y := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, P = 1 - x * y := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 - y * x := ⟨_, rfl⟩
    have hab : a * b = Q := by
      rw [ha, hb, hQ, ← _root_.Matrix.adjugate_mul_distrib, adjugate_eq_one_sub hf1]
    have hba : b * a = P := by
      rw [ha, hb, hP, ← _root_.Matrix.adjugate_mul_distrib, adjugate_eq_one_sub het]
    have hPP : P * P = P := hP ▸ he.one_sub.eq
    have hQQ : Q * Q = Q := hQ ▸ hf.one_sub.eq
    obtain ⟨v, hv⟩ : ∃ v, v = Q * a * P := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = P * b * Q := ⟨_, rfl⟩
    have hvw : v * w = Q := by
      calc v * w = Q * (a * (P * P) * b) * Q := by rw [hv, hw]; simp only [mul_assoc]
        _ = Q * ((a * b) * (a * b)) * Q := by rw [hPP, ← hba]; simp only [mul_assoc]
        _ = Q := by rw [hab, hQQ, hQQ, hQQ]
    have hwv : w * v = P := by
      calc w * v = P * (b * (Q * Q) * a) * P := by rw [hv, hw]; simp only [mul_assoc]
        _ = P * ((b * a) * (b * a)) * P := by rw [hQQ, ← hab]; simp only [mul_assoc]
        _ = P := by rw [hba, hPP, hPP, hPP]
    have hyP : y * P = 0 := by
      rw [hP, mul_sub, mul_one, ← mul_assoc, hyxy, sub_self]
    have hPx : P * x = 0 := by
      rw [hP, sub_mul, one_mul, hxyx, sub_self]
    have hxQ : x * Q = 0 := by
      rw [hQ, mul_sub, mul_one, ← mul_assoc, hxyx, sub_self]
    have hQy : Q * y = 0 := by
      rw [hQ, sub_mul, one_mul, hyxy, sub_self]
    have hyw : y * w = 0 := by rw [hw, ← mul_assoc, ← mul_assoc, hyP, zero_mul, zero_mul]
    have hvx : v * x = 0 := by rw [hv, mul_assoc, hPx, mul_zero]
    have hxv : x * v = 0 := by rw [hv, ← mul_assoc, ← mul_assoc, hxQ, zero_mul, zero_mul]
    have hwy : w * y = 0 := by rw [hw, mul_assoc, hQy, mul_zero]
    have h1 : (y + v) * (x + w) = 1 := by
      rw [add_mul, mul_add, mul_add, hyw, hvx, hvw, add_zero, zero_add, hQ]
      abel
    have h2 : (x + w) * (y + v) = 1 := by
      rw [add_mul, mul_add, mul_add, hxv, hwy, hwv, add_zero, zero_add, hP]
      abel
    refine ⟨⟨y + v, x + w, h1, h2⟩, ?_⟩
    change x * (y + v) * x = x
    rw [mul_add, hxv, add_zero, hxyx]

/-- **`M₂(C)` is IC** (`PROP_000158`) for a connected commutative ring `C`. -/
theorem ic [Nontrivial C] (hC : ∀ c : C, IsIdempotentElem c → c = 0 ∨ c = 1) :
    P158.IC (Matrix (Fin 2) (Fin 2) C) :=
  ic_iff_regUReg.mpr (regUReg hC)

/-- `∑ Eᵢⱼ e Eⱼᵢ = tr(e) · 1` for `2 × 2` matrices. -/
theorem sum_single_mul_single (e : Matrix (Fin 2) (Fin 2) C) :
    (single 0 0 1 * e * single 0 0 1 + single 0 1 1 * e * single 1 0 1 +
      (single 1 0 1 * e * single 0 1 1 + single 1 1 1 * e * single 1 1 1) :
      Matrix (Fin 2) (Fin 2) C) = e.trace • (1 : Matrix (Fin 2) (Fin 2) C) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two]

/-- **`M₂(C)` is compressible** (`PROP_000144`) for a connected commutative ring `C`: every
nonzero idempotent is full. -/
theorem p144 [Nontrivial C] (hC : ∀ c : C, IsIdempotentElem c → c = 0 ∨ c = 1) :
    P_144 (Matrix (Fin 2) (Fin 2) C) := by
  refine p144_of_forall_full fun e he he0 => ?_
  rcases idem_cases hC he with h0 | h1 | ⟨het, -⟩
  · exact absurd h0 he0
  · exact ⟨1, fun _ => 1, fun _ => 1, by simp [h1]⟩
  · refine ⟨4, ![single 0 0 1, single 0 1 1, single 1 0 1, single 1 1 1],
      ![single 0 0 1, single 1 0 1, single 0 1 1, single 1 1 1], ?_⟩
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [add_assoc, sum_single_mul_single, het, one_smul]

/-- A scalar matrix with regular scalar is regular. -/
theorem smul_one_mem_nonZeroDivisors {n : Type*} [Fintype n] [DecidableEq n] {c : C}
    (hc : c ∈ nonZeroDivisors C) :
    (c • (1 : Matrix n n C)) ∈ nonZeroDivisors (Matrix n n C) := by
  have key : ∀ X : Matrix n n C, c • X = 0 → X = 0 := fun X hX => by
    ext i j
    have := congrFun (congrFun hX i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
    exact (mem_nonZeroDivisors_iff_left.mp hc) _ (by simpa [mul_comm] using this)
  refine mem_nonZeroDivisors_iff.mpr ⟨fun X hX => key X ?_, fun X hX => key X ?_⟩
  · rwa [smul_mul_assoc, one_mul] at hX
  · rwa [mul_smul_comm, mul_one] at hX

/-- **`2 × 2` McCoy**: a regular matrix has regular determinant. -/
theorem det_mem_nonZeroDivisors {s : Matrix (Fin 2) (Fin 2) C}
    (hs : s ∈ nonZeroDivisors (Matrix (Fin 2) (Fin 2) C)) : s.det ∈ nonZeroDivisors C := by
  refine mem_nonZeroDivisors_iff_right.mpr fun c hc => ?_
  have h1 : c • adjugate s = 0 := by
    apply (mem_nonZeroDivisors_iff.mp hs).2
    rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, hc, zero_smul]
  have hent : ∀ i j, c * s i j = 0 := by
    intro i j
    have h := fun i j => congrFun (congrFun h1 i) j
    rw [Matrix.adjugate_fin_two] at h
    fin_cases i <;> fin_cases j
    · simpa using h 1 1
    · simpa using h 0 1
    · simpa using h 1 0
    · simpa using h 0 0
  have h2 : c • (1 : Matrix (Fin 2) (Fin 2) C) = 0 := by
    apply (mem_nonZeroDivisors_iff.mp hs).2
    rw [smul_mul_assoc, one_mul]
    ext i j
    simp [hent]
  simpa using congrFun (congrFun h2 0) 0

/-- **`M₂(C)` is left Ore** (`PROP_000094`) for every commutative ring `C`. -/
theorem P_94_left : P_94.left (Matrix (Fin 2) (Fin 2) C) := by
  refine OreLocalization.nonempty_oreSet_iff.mpr ⟨fun r₁ r₂ s h => ⟨1, ?_⟩, fun r s => ?_⟩
  · have : (r₁ - r₂) * (s : Matrix (Fin 2) (Fin 2) C) = 0 := by rw [sub_mul, h, sub_self]
    have := (mem_nonZeroDivisors_iff.mp s.property).2 _ this
    rw [sub_eq_zero.mp this]
  · refine ⟨r * adjugate (s : Matrix (Fin 2) (Fin 2) C),
      ⟨_, smul_one_mem_nonZeroDivisors (det_mem_nonZeroDivisors s.property)⟩, ?_⟩
    change (s : Matrix (Fin 2) (Fin 2) C).det • (1 : Matrix (Fin 2) (Fin 2) C) * r = _
    rw [mul_assoc, Matrix.adjugate_mul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]

/-- **`Mₙ(C)` is not left McCoy** (`PROP_000156`), `n = 2`, `C` nontrivial (Camillo–Nielsen
Prop. 10.2), via the matrix units `E₀₀`, `E₀₁`, `E₁₀`. -/
theorem not_P_156_left [Nontrivial C] : ¬ P_156.left (Matrix (Fin 2) (Fin 2) C) := by
  refine ExchangeMcCoy.not_P_156_left_of_matrixUnit (E := single 0 0 1) (u := single 0 1 1)
    (v := single 1 0 1) ?_ ?_ ?_ ?_ ?_
  · change single 0 0 (1 : C) * single 0 0 1 = single 0 0 1
    rw [Matrix.single_mul_single_same, mul_one]
  · rw [Matrix.single_mul_single_same, mul_one]
  · simp
  · rw [Matrix.single_mul_single_same, mul_one]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this

end MatrixTwoConn

end DartLean
