module

public import DartLean.Slop.FPF.FPFBoundedIndex
public import DartLean.Slop.Matrix.MatrixColumnLength
public import DartLean.Slop.Regular.GoodearlBergmanRegular
public import DartLean.Slop.RingProperties.P_42.Meta
public import DartLean.Slop.RingTheorems.T_100089
public import DartLean.Slop.RingTheorems.T_40

@[expose] public section

namespace DartLean.FPFHullInvariant

variable {R : Type*} [Ring R]

attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- A regular ring with a full abelian idempotent is stably finite. -/
theorem isStablyFiniteRing_of_full_abelian (hreg : IsVonNeumannRegular R)
    {e : R} (he : IsIdempotentElem e) (hab : IsAbelianIdem e)
    (hfull : TwoSidedIdeal.span {e} = ⊤) : IsStablyFiniteRing R := by
  have hC : IsStablyFiniteRing he.Corner :=
    P_42_of_P_96_left (P_96_left_of_P_84_left
      (T_40 (P_12_corner_of_isAbelianIdem hreg he hab)).1)
  obtain ⟨n, d, hd, hn, -, ⟨φ⟩⟩ :=
    Morita.exists_fullIdempotent_corner_equiv (IsMoritaEquivalent.symm ℤ
      (Corner.corner_isMoritaEquivalent he hfull))
  exact P_42.well_defined φ.symm (MP_7_P_42 hd (MP_2_P_42 n hn hC))

private theorem val_pow_of_pos {d : R} (hd : IsIdempotentElem d) (x : hd.Corner)
    {n : ℕ} (hn : 0 < n) : (x ^ n : hd.Corner).val = x.val ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ x m.succ, pow_succ x.val m.succ]
    exact congrArg (· * x.val) (ih (Nat.succ_pos _))

private theorem matrix_pow_eq_zero_of_nilpotent {S : Type*} [Ring S] (hS : P_12 S)
    {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) S} (hA : IsNilpotent A) : A ^ n = 0 := by
  ext i j
  have hbot : (A ^ n) i j ∈ (⊥ : Ideal S) := by
    rw [← jacobson_eq_bot_of_isVonNeumannRegular hS.1, Ring.jacobson_eq_sInf_isMaximal,
      Submodule.mem_sInf]
    intro M hM
    have : Ideal.IsTwoSided (M : Ideal S) := (T_40 hS).1 M
    let := (isDivisionRing_quotient_of_isMaximal M hM).toDivisionRing
    let π : Matrix (Fin n) (Fin n) S →+* Matrix (Fin n) (Fin n) (S ⧸ M) :=
      (Ideal.Quotient.mk M).mapMatrix
    have hlen : Module.length (Matrix (Fin n) (Fin n) (S ⧸ M))
        (Matrix (Fin n) (Fin n) (S ⧸ M)) ≤ n := length_matrix_eq_of_divisionRing.le
    have hzero := FPFBoundedIndex.pow_eq_zero_of_length_le hlen (hA.map π)
    rw [← map_pow] at hzero
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrFun hzero i) j)
  exact (Submodule.mem_bot _).mp hbot

attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- A regular ring with a full abelian idempotent has a uniform bound on the indices of
its nilpotent elements, by embedding in a corner of matrices over a strongly regular ring. -/
theorem exists_pow_eq_zero_of_full_abelian (hreg : IsVonNeumannRegular R)
    {e : R} (he : IsIdempotentElem e) (hab : IsAbelianIdem e)
    (hfull : TwoSidedIdeal.span {e} = ⊤) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : R, IsNilpotent x → x ^ n = 0 := by
  have hC := P_12_corner_of_isAbelianIdem hreg he hab
  obtain ⟨n, d, hd, hn, -, ⟨φ⟩⟩ :=
    Morita.exists_fullIdempotent_corner_equiv (IsMoritaEquivalent.symm ℤ
      (Corner.corner_isMoritaEquivalent he hfull))
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨n, hn, fun x hx => φ.injective ?_⟩
  rw [map_pow, map_zero]
  apply Subtype.ext
  rw [val_pow_of_pos hd _ hn]
  apply matrix_pow_eq_zero_of_nilpotent hC
  obtain ⟨k, hk⟩ := hx
  have hφk : φ x ^ k = 0 := by rw [← map_pow, hk, map_zero]
  refine ⟨k + 1, ?_⟩
  rw [← val_pow_of_pos hd _ (Nat.succ_pos k), pow_succ, hφk, zero_mul]
  rfl

end DartLean.FPFHullInvariant
