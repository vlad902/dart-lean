module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Rings.R_26.Iso
public import DartLean.Slop.Rings.R_30.ToInt

@[expose] public section

namespace DartLean

/-! # `RING_000026` (`≅ RING_000030`) is a left and right UGP ring (`PROP_000157`)

Work in `R_30 = [[ℤ, F₂], [0, F₂]]`, writing `x = [[a, n], [0, β]]`, `y = [[a', n'], [0, β']]`.

**Left.**  If `Rx = Ry` then `x = s y` and `y = t x`.  Hence `a = ±a'` (`ℤ` has units `±1`),
`β = β'` and, if `β' = 0`, `n = n'` (from `n = s̄₁₁ n'`, `n' = t̄₁₁ n` in `F₂`).  The unit
`w = [[±1, n + n'], [0, 1]]` gives `x = w y`.

**Right.**  If `xR = yR` then `x = y s`, `y = x t`.  Again `a = ±a'`, `β = β'`, and if `ā' = 0`
then `n = n'` (from `n = n' s₂₂`, `n' = n t₂₂`).  The same unit `w` gives `x = y w`.

Both are transported to `R_26` along `R_26_ringEquiv_R_30`. -/

namespace R_30

/-- `[[±1, m], [0, 1]]` is a unit (its own inverse). -/
theorem isUnit_mk_of_sq {w : ℤ} (hw : w * w = 1) (m : ZMod 2) : IsUnit (mk w 1 m) := by
  have hw2 : ((w : ℤ) : ZMod 2) = 1 := by
    have : ((w * w : ℤ) : ZMod 2) = 1 := by rw [hw]; simp
    push_cast at this
    revert this
    generalize ((w : ℤ) : ZMod 2) = c
    decide +revert
  have h : mk w 1 m * mk w 1 m = 1 := by
    rw [mk_mul_mk, hw2, ← mk_one, mk_eq_mk_iff]
    refine ⟨hw, by ring, ?_⟩
    have : ∀ c : ZMod 2, c + c = 0 := by decide
    rw [one_mul, mul_one, this]
  exact ⟨⟨_, _, h, h⟩, rfl⟩

/-- From `a = s a'` and `a' = t a` in `ℤ`, `a = w a'` for some `w = ±1`. -/
theorem exists_sign {a a' s t : ℤ} (h1 : a = s * a') (h2 : a' = t * a) :
    ∃ w : ℤ, w * w = 1 ∧ a = w * a' := by
  by_cases ha : a = 0
  · refine ⟨1, by ring, ?_⟩
    rw [h2, ha]; ring
  · have hst : s * t = 1 := by
      have : a * (s * t - 1) = 0 := by
        have : a = s * t * a := calc
          a = s * a' := h1
          _ = s * t * a := by rw [h2]; ring
        linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h ha
      · linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hst with hs | hs
    · exact ⟨1, by ring, by rw [h1, hs]⟩
    · exact ⟨-1, by ring, by rw [h1, hs]⟩

theorem cast_sign {w : ℤ} (hw : w * w = 1) : ((w : ℤ) : ZMod 2) = 1 := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hw with rfl | rfl <;> decide

end R_30

theorem P_157_left_R_30_aux : P_157.left R_30 := by
  intro x y hxy
  have hx : x ∈ {z : R_30 | ∃ r : R_30, z = r * x} := ⟨1, (one_mul x).symm⟩
  have hy : y ∈ {z : R_30 | ∃ r : R_30, z = r * y} := ⟨1, (one_mul y).symm⟩
  rw [hxy] at hx
  rw [← hxy] at hy
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  clear hxy
  obtain ⟨a, β, n, rfl⟩ := R_30.exists_mk x
  obtain ⟨a', β', n', rfl⟩ := R_30.exists_mk y
  rw [R_30.mul_mk, R_30.mk_eq_mk_iff] at hs ht
  obtain ⟨hs1, hs2, hs3⟩ := hs
  obtain ⟨ht1, ht2, ht3⟩ := ht
  obtain ⟨w, hw, haw⟩ := R_30.exists_sign hs1 ht1
  refine ⟨R_30.mk w 1 (n + n'), R_30.isUnit_mk_of_sq hw _, ?_⟩
  rw [R_30.mk_mul_mk, R_30.mk_eq_mk_iff, R_30.cast_sign hw]
  refine ⟨haw, ?_, ?_⟩
  · -- `β = β'`
    clear hs3 ht3
    revert hs2 ht2
    generalize s.fst.2 = σ
    generalize t.fst.2 = τ
    revert β β' σ τ
    decide
  · revert hs2 ht2 hs3 ht3
    generalize s.fst.2 = σ
    generalize t.fst.2 = τ
    generalize s.entry = σn
    generalize t.entry = τn
    generalize ((s.fst.1 : ℤ) : ZMod 2) = σa
    generalize ((t.fst.1 : ℤ) : ZMod 2) = τa
    revert β β' n n' σ τ σn τn σa τa
    decide

theorem P_157_right_R_30_aux : P_157.right R_30 := by
  intro X Y hXY
  have hx : X ∈ {z : R_30ᵐᵒᵖ | ∃ r : R_30ᵐᵒᵖ, z = r * X} := ⟨1, (one_mul X).symm⟩
  have hy : Y ∈ {z : R_30ᵐᵒᵖ | ∃ r : R_30ᵐᵒᵖ, z = r * Y} := ⟨1, (one_mul Y).symm⟩
  rw [hXY] at hx
  rw [← hXY] at hy
  obtain ⟨S, hs⟩ := hx
  obtain ⟨T, ht⟩ := hy
  clear hXY
  obtain ⟨x, rfl⟩ : ∃ x : R_30, X = MulOpposite.op x := ⟨X.unop, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y : R_30, Y = MulOpposite.op y := ⟨Y.unop, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s : R_30, S = MulOpposite.op s := ⟨S.unop, rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t : R_30, T = MulOpposite.op t := ⟨T.unop, rfl⟩
  rw [← MulOpposite.op_mul, MulOpposite.op_inj] at hs ht
  obtain ⟨a, β, n, rfl⟩ := R_30.exists_mk x
  obtain ⟨a', β', n', rfl⟩ := R_30.exists_mk y
  rw [R_30.mk_mul, R_30.mk_eq_mk_iff] at hs ht
  obtain ⟨hs1, hs2, hs3⟩ := hs
  obtain ⟨ht1, ht2, ht3⟩ := ht
  obtain ⟨w, hw, haw⟩ := R_30.exists_sign (hs1.trans (mul_comm _ _)) (ht1.trans (mul_comm _ _))
  have hcast : ((a : ℤ) : ZMod 2) = ((a' : ℤ) : ZMod 2) := by
    rw [haw]; push_cast; rw [R_30.cast_sign hw, one_mul]
  refine ⟨MulOpposite.op (R_30.mk w 1 (n + n')), (R_30.isUnit_mk_of_sq hw _).op, ?_⟩
  · rw [← MulOpposite.op_mul, MulOpposite.op_inj, R_30.mk_mul_mk, R_30.mk_eq_mk_iff]
    refine ⟨by rw [haw]; ring, ?_, ?_⟩
    · revert hs2 ht2
      generalize s.fst.2 = σ
      generalize t.fst.2 = τ
      revert β β' σ τ
      decide
    · rw [hcast] at ht3
      revert hs2 ht2 hs3 ht3
      generalize s.fst.2 = σ
      generalize t.fst.2 = τ
      generalize s.entry = σn
      generalize t.entry = τn
      generalize ((a' : ℤ) : ZMod 2) = α
      revert β β' n n' σ τ σn τn α
      decide

/-- **`RING_000026` is a left UGP ring** (`PROP_000157`), via `R_26 ≅ R_30`. -/
@[dart_ring_property]
theorem P_157_left_R_26 : P_157.left R_26 :=
  P_157.well_defined R_26_ringEquiv_R_30.symm P_157_left_R_30_aux

/-- **`RING_000026` is a right UGP ring** (`PROP_000157`), via `R_26 ≅ R_30`. -/
@[dart_ring_property]
theorem P_157_right_R_26 : P_157.right R_26 :=
  P_157.well_defined (RingEquiv.op R_26_ringEquiv_R_30.symm) P_157_right_R_30_aux

end DartLean
