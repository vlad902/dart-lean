module

public import DartLean.Slop.Rings.R_70.RowPiece
public import DartLean.Slop.Rings.R_70.P_74
public import DartLean.Slop.RingTheorems.T_68
public import DartLean.Slop.Socle.SocleDivisionQuotient
public import DartLean.Slop.Endomorphism.EndSmulRightAtom

@[expose] public section

namespace DartLean

/-! # The finite-rank ideal of `RING_000070` as `SocleDiv` data

`R70.FinRk x` — the matrix of `x` has only finitely many nonzero rows — is the two-sided ideal `I`
of finite-rank elements.  This file checks the hypotheses of `DartLean/Slop/Socle/SocleDivisionQuotient.lean`
for it, on both sides:

* `I` lies in the left socle and (read in `R_70ᵐᵒᵖ`) in the right socle — a finite-rank matrix is a
  finite sum of rank-one rows `θ ⊗ eₘ`, each generating a minimal left and a minimal right ideal;
* an element outside `I` has a left and a right inverse modulo `I` (`exists_left_quasiInverse`,
  `exists_right_quasiInverse`: this is "`R_70 / I = ℚ((t))` is a field");
* `I` is a proper two-sided ideal, and `R_70` is prime (it is left primitive, `T_68`).
-/

namespace R70

open Finsupp

/-- Finite rank: only finitely many nonzero rows. -/
def FinRk (x : R_70) : Prop := ∃ n, RowsVanish n (val70 x)

theorem finRk_add {x y : R_70} (hx : FinRk x) (hy : FinRk y) : FinRk (x + y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨max n m, hn.add hm⟩

theorem finRk_mul_left (a : R_70) {x : R_70} (hx : FinRk x) : FinRk (a * x) := by
  obtain ⟨n, hn⟩ := hx
  exact exists_rowsVanish_mul (val70 a) hn

theorem finRk_mul_right {x : R_70} (a : R_70) (hx : FinRk x) : FinRk (x * a) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, hn.mul_right (val70 a)⟩

theorem not_finRk_one : ¬ FinRk 1 := fun ⟨n, hn⟩ => not_rowsVanish_one n hn

theorem rowPiece_eq_zero {F : E_70 ℚ} {m : ℕ}
    (hθ : (FunLike.evalLinearMap ℚ (V_70 ℚ) m).comp (F : V_70 ℚ →ₗ[ℚ] V_70 ℚ) = 0) :
    rowPiece F m = 0 := by
  refine Subtype.ext ?_
  change LinearMap.smulRight ((FunLike.evalLinearMap ℚ (V_70 ℚ) m).comp
    (F : V_70 ℚ →ₗ[ℚ] V_70 ℚ)) (e_70 m) = 0
  rw [hθ]
  exact LinearMap.ext fun v => by simp

theorem rowPiece_mem_soc (F : E_70 ℚ) (m : ℕ) : rowPiece F m ∈ SocleDiv.soc R_70 := by
  by_cases hθ : (FunLike.evalLinearMap ℚ (V_70 ℚ) m).comp (F : V_70 ℚ →ₗ[ℚ] V_70 ℚ) = 0
  · rw [rowPiece_eq_zero hθ]; exact Submodule.zero_mem _
  · exact SocleDiv.le_soc (EndFinsupp.isAtom_span_smulRight_sub (R_70sub ℚ).subtype
      Subtype.val_injective smulRight_mem_range_70 hθ (e_70_ne_zero m) rfl)
      (Ideal.mem_span_singleton_self _)

theorem rowPiece_op_mem_soc (F : E_70 ℚ) (m : ℕ) :
    MulOpposite.op (rowPiece F m) ∈ SocleDiv.soc R_70ᵐᵒᵖ := by
  by_cases hθ : (FunLike.evalLinearMap ℚ (V_70 ℚ) m).comp (F : V_70 ℚ →ₗ[ℚ] V_70 ℚ) = 0
  · rw [rowPiece_eq_zero hθ, MulOpposite.op_zero]; exact Submodule.zero_mem _
  · exact SocleDiv.le_soc (EndFinsupp.isAtom_span_smulRight_sub_op (R_70sub ℚ).subtype
      Subtype.val_injective smulRight_mem_range_70 hθ (e_70_ne_zero m) rfl)
      (Ideal.mem_span_singleton_self _)

/-- Finite-rank elements lie in the left socle. -/
theorem mem_soc {x : R_70} (hx : FinRk x) : x ∈ SocleDiv.soc R_70 := by
  obtain ⟨n, hn⟩ := hx
  induction n generalizing x with
  | zero =>
      rw [show x = 0 from Subtype.ext (eq_zero_of_rowsVanish_zero hn)]
      exact Submodule.zero_mem _
  | succ m ih =>
      have hsub := ih (x := x - rowPiece (val70 x) m) (rowsVanish_sub_rowPiece hn)
      rw [show x = (x - rowPiece (val70 x) m) + rowPiece (val70 x) m by abel]
      exact Submodule.add_mem _ hsub (rowPiece_mem_soc _ m)

/-- Finite-rank elements lie in the right socle. -/
theorem mem_soc_op {x : R_70ᵐᵒᵖ} (hx : FinRk x.unop) : x ∈ SocleDiv.soc R_70ᵐᵒᵖ := by
  obtain ⟨n, hn⟩ := hx
  induction n generalizing x with
  | zero =>
      rw [show x = 0 from MulOpposite.unop_injective
        (Subtype.ext (eq_zero_of_rowsVanish_zero hn))]
      exact Submodule.zero_mem _
  | succ m ih =>
      have hsub := ih (x := MulOpposite.op (x.unop - rowPiece (val70 x.unop) m))
        (rowsVanish_sub_rowPiece hn)
      have hEq : x = MulOpposite.op (x.unop - rowPiece (val70 x.unop) m)
          + MulOpposite.op (rowPiece (val70 x.unop) m) := by
        rw [← MulOpposite.op_add]
        refine MulOpposite.unop_injective ?_
        simp
      rw [hEq]
      exact Submodule.add_mem _ hsub (rowPiece_op_mem_soc _ m)

theorem exists_left_inv {x : R_70} (hx : ¬ FinRk x) : ∃ y : R_70, FinRk (y * x - 1) := by
  have hxnf : ∀ n, ¬ RowsVanish n (val70 x) := fun n hn => hx ⟨n, hn⟩
  obtain ⟨W, hW, nq, hq⟩ := exists_left_quasiInverse (x : ↥(R_70sub ℚ)).property hxnf
  exact ⟨⟨W, hW⟩, nq, hq⟩

theorem exists_right_inv {x : R_70} (hx : ¬ FinRk x) : ∃ y : R_70, FinRk (x * y - 1) := by
  have hxnf : ∀ n, ¬ RowsVanish n (val70 x) := fun n hn => hx ⟨n, hn⟩
  obtain ⟨W, hW, nq, hq⟩ := exists_right_quasiInverse (x : ↥(R_70sub ℚ)).property hxnf
  exact ⟨⟨W, hW⟩, nq, hq⟩

theorem prime : ∀ a b : R_70, (∀ r : R_70, a * r * b = 0) → a = 0 ∨ b = 0 :=
  T_68 (Or.inl P_74_left_R_70)

/-! ### The data, on `R_70ᵐᵒᵖ` -/

theorem op_hinv {x : R_70ᵐᵒᵖ} (hx : ¬ FinRk x.unop) :
    ∃ y : R_70ᵐᵒᵖ, FinRk (y * x - 1).unop := by
  obtain ⟨y, hy⟩ := exists_right_inv hx
  exact ⟨MulOpposite.op y, by simpa using hy⟩

end R70

end DartLean
