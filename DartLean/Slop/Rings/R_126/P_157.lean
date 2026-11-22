module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Rings.R_126.Basic
public import DartLean.Slop.Rings.R_66.P_27

@[expose] public section

namespace DartLean

namespace R_126

open Polynomial

/-- `N = S/M` is not a line over `ℚ`: some `v s` (`s ∈ {x, y}`) is not a rational multiple of
`v = 1 + M`, since otherwise `v = v (xy - yx)` would vanish. -/
theorem exists_not_rat_mul (prm : R_126.Param) :
    ∃ s : R_66, ∀ c : ℚ, (MulOpposite.op s : R_66op) • v1 prm ≠ c • v1 prm := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc⟩ := hcon R_66.x
  obtain ⟨d, hd⟩ := hcon R_66.y
  have key : (MulOpposite.op (R_66.x * R_66.y - R_66.y * R_66.x) : R_66op) • v1 prm = 0 := by
    rw [MulOpposite.op_sub, sub_smul, MulOpposite.op_mul, MulOpposite.op_mul, mul_smul, mul_smul,
      hc, hd, smul_rat_comm, smul_rat_comm, hc, hd, smul_smul, smul_smul, mul_comm, sub_self]
  rw [R_66.rel, MulOpposite.op_one, one_smul] at key
  exact v1_ne_zero prm key

end R_126

/-- **`RING_000126` is not right UGP** (`PROP_000157`): with `v = 1 + M` and `v' = v s ∉ ℚ v`,
`x = v' E₁₂` and `y = v E₁₂` generate the same right ideal (`x = y (1, s)`, `y = x (1, s')` for
`v = v' s'`, `N` simple), but a unit `u` of `R` has `u₂₂ ∈ ℚ*` (units of `A₁(ℚ)`), so
`y u = u₂₂ v E₁₂ ≠ x`. -/
@[dart_ring_property]
theorem not_P_157_right_R_126 (prm : R_126.Param) : ¬ P_157.right (R_126 prm) := by
  intro h
  obtain ⟨s, hs⟩ := R_126.exists_not_rat_mul prm
  set v' : R_126N prm := (MulOpposite.op s : R_66op) • R_126.v1 prm with hv'
  have hv'0 : v' ≠ 0 := fun h0 => hs 0 (by rw [h0, zero_smul])
  obtain ⟨t, ht⟩ := R_126.exists_smul_eq prm hv'0 (R_126.v1 prm)
  set a : (R_126 prm)ᵐᵒᵖ := MulOpposite.op (R_126.inr prm v') with ha
  set b : (R_126 prm)ᵐᵒᵖ := MulOpposite.op (R_126.inr prm (R_126.v1 prm)) with hb
  have hab : a = MulOpposite.op (R_126.inl prm ((1 : ℤ), s)) * b := by
    rw [ha, hb, ← MulOpposite.op_mul, R_126.inr_mul_inl]
  have hba : b = MulOpposite.op (R_126.inl prm ((1 : ℤ), t.unop)) * a := by
    rw [ha, hb, ← MulOpposite.op_mul, R_126.inr_mul_inl, MulOpposite.op_unop, ht]
  have hset : {z : (R_126 prm)ᵐᵒᵖ | ∃ r, z = r * a} = {z | ∃ r, z = r * b} := by
    ext z
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * MulOpposite.op (R_126.inl prm ((1 : ℤ), s)), by rw [hab, mul_assoc]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * MulOpposite.op (R_126.inl prm ((1 : ℤ), t.unop)), by rw [hba, mul_assoc]⟩
  obtain ⟨u, hu, hau⟩ := h a b hset
  have hu' : IsUnit u.unop.fst.2 :=
    ((hu.unop).map (TrivSqZeroExt.fstHom ℤ (ℤ × R_66) (R_126N prm)).toRingHom).map
      (RingHom.snd ℤ R_66)
  obtain ⟨p, hp, hpu⟩ := R_66.exists_isUnit_of_isUnit hu'
  obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.mp hp
  have h2 := congrArg (fun z : (R_126 prm)ᵐᵒᵖ => z.unop.snd) hau
  simp only [ha, hb, MulOpposite.unop_mul, MulOpposite.unop_op, R_126.mul_eq,
    R_126.snd_add', R_126.snd_inl', R_126.snd_inr', R_126.fst_inr', zero_smul, zero_add,
    R_126.op_diag_smul, hpu, R_66.Ymap, Polynomial.aeval_C, R_126.algebraMap_op_smul] at h2
  exact hs c h2

/-- **`RING_000126` is left UGP** (`PROP_000157`).  From `a = c b`, `b = d a` (`Ra = Rb`):
the `S`-entries give `a₂₂ = c₂₂ b₂₂` with `c₂₂` a unit when `a₂₂ ≠ 0` (`S` a domain), and modulo
the `ℚ`-subspace `W = N b₂₂` one has `n ≡ c₁₁ m`, `m ≡ d₁₁ n` (`n = a₁₂`, `m = b₁₂`), so
`(1 - c₁₁ d₁₁) n ∈ W`.  Either `c₁₁ d₁₁ = 1` (`c₁₁ = ±1`), or `a₁₁ = b₁₁ = 0` and `n, m ∈ W`; in
both cases some `u = (±1, w, u₂₂)` with `u₂₂` a unit has `a = u b`. -/
@[dart_ring_property]
theorem P_157_left_R_126 (prm : R_126.Param) : P_157.left (R_126 prm) := by
  have : IsDomain R_66 := R_66_isDomain
  intro a b hab
  obtain ⟨c, hc⟩ : ∃ c, a = c * b := by
    have : a ∈ {x : R_126 prm | ∃ r, x = r * a} := ⟨1, (one_mul a).symm⟩
    rw [hab] at this; exact this
  obtain ⟨d, hd⟩ : ∃ d, b = d * a := by
    have : b ∈ {x : R_126 prm | ∃ r, x = r * b} := ⟨1, (one_mul b).symm⟩
    rw [← hab] at this; exact this
  -- componentwise
  have hc1 : a.fst.1 = c.fst.1 * b.fst.1 := by rw [hc, R_126.fst_mul]; rfl
  have hc2 : a.fst.2 = c.fst.2 * b.fst.2 := by rw [hc, R_126.fst_mul]; rfl
  have hd1 : b.fst.1 = d.fst.1 * a.fst.1 := by rw [hd, R_126.fst_mul]; rfl
  have hd2 : b.fst.2 = d.fst.2 * a.fst.2 := by rw [hd, R_126.fst_mul]; rfl
  have hcs : a.snd = c.fst.1 • b.snd + (MulOpposite.op b.fst.2 : R_66op) • c.snd := by
    rw [hc, R_126.snd_mul, R_126.smul_def]; rfl
  have hds : b.snd = d.fst.1 • a.snd + (MulOpposite.op a.fst.2 : R_66op) • d.snd := by
    rw [hd, R_126.snd_mul, R_126.smul_def]; rfl
  -- the subspace `W = N b₂₂`
  set W : Set (R_126N prm) := {z | ∃ v, z = (MulOpposite.op b.fst.2 : R_66op) • v} with hW
  have hWadd : ∀ z z', z ∈ W → z' ∈ W → z + z' ∈ W := fun z z' ⟨v, hv⟩ ⟨v', hv'⟩ =>
    ⟨v + v', by rw [hv, hv', smul_add]⟩
  have hWq : ∀ (q : ℚ) z, z ∈ W → q • z ∈ W := fun q z ⟨v, hv⟩ =>
    ⟨q • v, by rw [hv, R_126.smul_rat_comm]⟩
  have hWz : ∀ (k : ℤ) z, z ∈ W → k • z ∈ W := fun k z hz => by
    rw [← Int.cast_smul_eq_zsmul ℚ]; exact hWq _ _ hz
  have hWneg : ∀ z, z ∈ W → -z ∈ W := fun z hz => by
    rw [← neg_one_zsmul]; exact hWz _ _ hz
  have h1 : a.snd - c.fst.1 • b.snd ∈ W := ⟨c.snd, by rw [hcs, add_sub_cancel_left]⟩
  have h2 : b.snd - d.fst.1 • a.snd ∈ W := ⟨(MulOpposite.op c.fst.2 : R_66op) • d.snd, by
    rw [hds, add_sub_cancel_left, hc2, MulOpposite.op_mul, mul_smul]⟩
  -- the `S`-entry of the unit
  obtain ⟨u₂, hu₂, hu₂b⟩ : ∃ u₂ : R_66, IsUnit u₂ ∧ a.fst.2 = u₂ * b.fst.2 := by
    by_cases ha2 : a.fst.2 = 0
    · refine ⟨1, isUnit_one, ?_⟩
      rw [one_mul, hd2, ha2, mul_zero]
    · have hcd : c.fst.2 * d.fst.2 = 1 := by
        refine mul_right_cancel₀ ha2 ?_
        rw [one_mul, mul_assoc, ← hd2, ← hc2]
      have hd0 : d.fst.2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hcd; exact zero_ne_one hcd
      have hdc : d.fst.2 * c.fst.2 = 1 := by
        refine mul_right_cancel₀ hd0 ?_
        rw [one_mul, mul_assoc, hcd, mul_one]
      exact ⟨c.fst.2, ⟨⟨c.fst.2, d.fst.2, hcd, hdc⟩, rfl⟩, hc2⟩
  -- the `ℤ`-entry of the unit
  obtain ⟨u₁, hu₁, hu₁a, hu₁n⟩ : ∃ u₁ : ℤ, IsUnit u₁ ∧ a.fst.1 = u₁ * b.fst.1 ∧
      a.snd - u₁ • b.snd ∈ W := by
    by_cases hk : c.fst.1 * d.fst.1 = 1
    · exact ⟨c.fst.1, Int.isUnit_iff.mpr (Int.eq_one_or_neg_one_of_mul_eq_one hk), hc1, h1⟩
    · have hkn : a.snd - (c.fst.1 * d.fst.1) • a.snd ∈ W := by
        have := hWadd _ _ h1 (hWz c.fst.1 _ h2)
        convert this using 1
        rw [smul_sub, mul_smul]; abel
      have hnW : a.snd ∈ W := by
        have h1k : ((1 - c.fst.1 * d.fst.1 : ℤ) : ℚ) ≠ 0 := by
          have : (1 - c.fst.1 * d.fst.1 : ℤ) ≠ 0 := by omega
          exact_mod_cast this
        have := hWq ((((1 - c.fst.1 * d.fst.1 : ℤ) : ℚ))⁻¹) _ hkn
        have e : a.snd - (c.fst.1 * d.fst.1) • a.snd =
            ((1 - c.fst.1 * d.fst.1 : ℤ) : ℚ) • a.snd := by
          rw [Int.cast_smul_eq_zsmul, sub_smul, one_smul]
        rwa [e, smul_smul, inv_mul_cancel₀ h1k, one_smul] at this
      have ha1 : a.fst.1 = 0 := by
        have h' : a.fst.1 = c.fst.1 * d.fst.1 * a.fst.1 := by rw [mul_assoc, ← hd1, ← hc1]
        have : (1 - c.fst.1 * d.fst.1) * a.fst.1 = 0 := by rw [sub_mul, one_mul, ← h', sub_self]
        exact (mul_eq_zero.mp this).resolve_left (by omega)
      have hmW : b.snd ∈ W := by
        have := hWadd _ _ h2 (hWz d.fst.1 _ hnW)
        rwa [sub_add_cancel] at this
      refine ⟨1, isUnit_one, by rw [hd1, ha1, mul_zero, mul_zero], ?_⟩
      rw [one_smul, sub_eq_add_neg]
      exact hWadd _ _ hnW (hWneg _ hmW)
  obtain ⟨w, hw⟩ := hu₁n
  refine ⟨R_126.inl prm (u₁, u₂) + R_126.inr prm w, ?_, ?_⟩
  · have hfst : IsUnit ((u₁, u₂) + (0 : ℤ × R_66)) := by
      rw [add_zero, Prod.isUnit_iff]
      exact ⟨hu₁, hu₂⟩
    exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hfst
  · refine R_126.ext' prm ?_ ?_
    · rw [R_126.fst_mul, R_126.fst_add', R_126.fst_inl', R_126.fst_inr', add_zero]
      exact Prod.ext hu₁a hu₂b
    · rw [R_126.snd_mul, R_126.fst_add', R_126.fst_inl', R_126.fst_inr', add_zero,
        R_126.snd_add', R_126.snd_inl', R_126.snd_inr', zero_add, R_126.op_diag_smul, ← hw,
        R_126.smul_def, add_sub_cancel]

end DartLean
