module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Rings.R_31.Units

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000031` lacks UGP on both sides (`PROP_000157`)

The witness: `τ = bump` (`x ↦ x + (1 + cos 2πx)/7`, so
`τ ≥ id` with fixed points `ℤ + ½`), `σ = c τ⁻² ∈ T`, `a = σ(1 - τ) = (1 - τ)σ`, `b = σ`.

* `Ra = Rb` and `aR = bR`: `(1 + τ)(1 - τ)σ = σ - τ²σ = σ`, since `τ²σ = c = 0` in `R`.
* `a = u b` forces `(u - 1 + τ) σ = 0`, so the coefficient of `τ` in `u` is `-1`
  (`Tcoeff_mul_basisElem_mul`); symmetrically for `a = b u`.  But `τ ≠ 1` has a fixed point in
  `(p, p + 1)`, so `u` is not a unit (`R_31.not_isUnit_of_fixedPoint`).
-/

namespace R_31

open AnalyticTrans MulOpposite

variable (prm : Param.{u})

theorem bump_ne_one : bump ≠ 1 := by
  intro h
  have := congrArg (fun f : AnalyticTrans => f 0) h
  simp [bumpFun] at this

theorem bump_apply_p_ne : bump prm.p ≠ prm.p := fun h =>
  bump_ne_one (by
    by_contra hne
    exact prm.hp _ bump_mem_bergmanG _ (one_mem _) hne (by simpa using h))

theorem bump_fixed (k : ℤ) : bump (1 / 2 + k) = 1 / 2 + k := by
  rw [bump_apply, bumpFun_eq_zero_iff.2 ⟨k, rfl⟩, add_zero]

/-- The fixed point of `bump` in `(p, p + 1)`. -/
noncomputable def fixPt : ℝ := 1 / 2 + ((⌊prm.p - 1 / 2⌋ + 1 : ℤ) : ℝ)

theorem bump_fixPt : bump (fixPt prm) = fixPt prm := bump_fixed _

theorem bump_fixPt_sub_one : bump (fixPt prm - 1) = fixPt prm - 1 := by
  rw [map_sub_one, bump_fixPt]

theorem p_lt_fixPt : prm.p < fixPt prm := by
  have := Int.lt_floor_add_one (prm.p - 1 / 2)
  simp only [fixPt]
  push_cast
  linarith

theorem fixPt_lt : fixPt prm < prm.p + 1 := by
  have h1 := Int.floor_le (prm.p - 1 / 2)
  have hle : fixPt prm ≤ prm.p + 1 := by
    simp only [fixPt]; push_cast; linarith
  refine lt_of_le_of_ne hle fun he => bump_apply_p_ne prm ?_
  have := bump_fixPt_sub_one prm
  rwa [he, add_sub_cancel_right] at this

theorem p_lt_bump : prm.p < bump prm.p :=
  lt_of_le_of_ne (le_bump _) (Ne.symm (bump_apply_p_ne prm))

/-- `τ = bump` as an element of `S`. -/
noncomputable def tau : S prm := ⟨bump, mem_S_of (le_bump _) bump_mem_bergmanG⟩

/-- `σ = c τ⁻²` as an element of `S`. -/
noncomputable def sig : S prm :=
  ⟨c * (bump ^ 2)⁻¹, by
    refine mem_S_of ?_ (mul_mem c_mem_bergmanG (inv_mem (pow_mem bump_mem_bergmanG 2)))
    have h : fixPt prm - 1 < ((bump ^ 2)⁻¹) prm.p := by
      refine (AnalyticTrans.lt_iff_lt (f := bump ^ 2)).1 ?_
      rw [apply_inv_apply]
      have h2 : (bump ^ 2) (fixPt prm - 1) = fixPt prm - 1 := by
        rw [pow_two, mul_apply, bump_fixPt_sub_one, bump_fixPt_sub_one]
      rw [h2]
      have := fixPt_lt prm
      linarith
    rw [mul_apply, c_apply]
    have := p_lt_fixPt prm
    linarith⟩

@[simp] theorem coe_tau : (tau prm : AnalyticTrans) = bump := rfl

@[simp] theorem coe_sig : (sig prm : AnalyticTrans) = c * (bump ^ 2)⁻¹ := rfl

theorem tau_ne_one : tau prm ≠ 1 := fun h => bump_ne_one (congrArg Subtype.val h)

theorem sig_mul_tau : sig prm * tau prm = tau prm * sig prm := Subtype.ext (by
  change c * (bump ^ 2)⁻¹ * bump = bump * (c * (bump ^ 2)⁻¹)
  rw [← mul_assoc bump c, ← c_mul]
  group)

theorem tau_mul_tau_mul_sig : tau prm * tau prm * sig prm = cS prm := Subtype.ext (by
  change bump * bump * (c * (bump ^ 2)⁻¹) = c
  rw [← mul_assoc, ← c_mul]
  group)

theorem sig_mul_tau_mem_T : sig prm * tau prm ∈ T prm := by
  rw [mem_T_iff_valP, valP_mul]
  change (c * (bump ^ 2)⁻¹) (bump prm.p) < prm.p + 1
  rw [mul_apply, c_apply, pow_two, mul_inv_rev, mul_apply, inv_apply_apply]
  have : (bump⁻¹) prm.p < prm.p := by
    refine (AnalyticTrans.lt_iff_lt (f := bump)).1 ?_
    rw [apply_inv_apply]
    exact p_lt_bump prm
  linarith

theorem tau_mul_sig_mem_T : tau prm * sig prm ∈ T prm := by
  rw [← sig_mul_tau]; exact sig_mul_tau_mem_T prm

theorem tau_mem_T : tau prm ∈ T prm := by
  rw [mem_T_iff_valP]
  change bump prm.p < prm.p + 1
  have := pow_apply_lt (w := bump) (bump_fixPt prm) (p_lt_fixPt prm) 1
  rw [pow_one] at this
  linarith [fixPt_lt prm]

/-- An element in whose expansion `τ` occurs is not a unit (`τ` fixes `fixPt ∈ (p, p + 1)`). -/
theorem not_isUnit_of_Tcoeff_tau {u : R_31 prm} (h : Tcoeff (tau prm) u ≠ 0) : ¬ IsUnit u :=
  not_isUnit_of_fixedPoint (tau_ne_one prm) h (p_lt_fixPt prm) (fixPt_lt prm) (bump_fixPt prm)

/-- The ring elements. -/
noncomputable abbrev eT : R_31 prm := basisElem prm (tau prm)
noncomputable abbrev eS : R_31 prm := basisElem prm (sig prm)

theorem eT_eT_eS : eT prm * eT prm * eS prm = 0 := by
  rw [basisElem_mul_eq, basisElem_mul_eq, tau_mul_tau_mul_sig]
  exact basisElem_eq_zero_of_notMem_T cS_notMem_T

theorem eS_eT : eS prm * eT prm = eT prm * eS prm := by
  rw [basisElem_mul_eq, basisElem_mul_eq, sig_mul_tau]

theorem eS_eT_eT : eS prm * eT prm * eT prm = 0 := by
  rw [eS_eT, mul_assoc, eS_eT, ← mul_assoc]
  exact eT_eT_eS prm

theorem Tcoeff_tau_one : Tcoeff (tau prm) (1 : R_31 prm) = 0 := by
  rw [← basisElem_one]
  exact Tcoeff_basisElem_of_ne (tau_mem_T prm) (Ne.symm (tau_ne_one prm))

theorem Tcoeff_tau_of_vanish {u : R_31 prm} (h : Tcoeff (tau prm) (u - 1 + eT prm) = 0) :
    Tcoeff (tau prm) u ≠ 0 := by
  have hT := tau_mem_T prm
  rw [Tcoeff_add hT, Tcoeff_sub hT, Tcoeff_tau_one, Tcoeff_basisElem_self hT] at h
  intro h0
  rw [h0] at h
  norm_num at h

end R_31

open R_31 in
/-- **`RING_000031` lacks left UGP** (`PROP_000157`, `lacks:2`): `Ra = Rb` for `a = (1 - τ)σ`,
`b = σ`, but `a = u b` forces `u` to contain `τ`, which has a fixed point. -/
@[dart_ring_property]
theorem not_P_157_left_R_31 (prm : R_31.Param.{u}) : ¬ P_157.left (R_31 prm) := by
  intro hP
  have hset : {x : R_31 prm | ∃ r, x = r * ((1 - eT prm) * eS prm)}
      = {x : R_31 prm | ∃ r, x = r * eS prm} := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * (1 - eT prm), by rw [mul_assoc]⟩
    · rintro ⟨r, rfl⟩
      refine ⟨r * (1 + eT prm), ?_⟩
      have : (1 + eT prm) * ((1 - eT prm) * eS prm) = eS prm := by
        have h := eT_eT_eS prm
        calc (1 + eT prm) * ((1 - eT prm) * eS prm)
            = eS prm - eT prm * eT prm * eS prm := by noncomm_ring
          _ = eS prm := by rw [h, sub_zero]
      rw [mul_assoc, this]
  obtain ⟨w, hw, heq⟩ := hP _ _ hset
  refine not_isUnit_of_Tcoeff_tau prm (Tcoeff_tau_of_vanish prm ?_) hw
  have h0 : (w - 1 + eT prm) * eS prm = 0 := by
    have : (w - 1 + eT prm) * eS prm = w * eS prm - (1 - eT prm) * eS prm := by noncomm_ring
    rw [this, ← heq, sub_self]
  have := Tcoeff_mul_basisElem_mul (tau_mul_sig_mem_T prm) (w - 1 + eT prm)
  rw [h0, Tcoeff_zero (tau_mul_sig_mem_T prm)] at this
  exact this.symm

open R_31 in
/-- **`RING_000031` lacks right UGP** (`PROP_000157`, `lacks:3`): `aR = bR` for `a = σ(1 - τ)`,
`b = σ`, but `a = b u` forces `u` to contain `τ`. -/
@[dart_ring_property]
theorem not_P_157_right_R_31 (prm : R_31.Param.{u}) : ¬ P_157.right (R_31 prm) := by
  intro hP
  have hset : {x : (R_31 prm)ᵐᵒᵖ | ∃ r, x = r * MulOpposite.op (eS prm * (1 - eT prm))}
      = {x : (R_31 prm)ᵐᵒᵖ | ∃ r, x = r * MulOpposite.op (eS prm)} := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨MulOpposite.op ((1 - eT prm) * r.unop), ?_⟩
      apply MulOpposite.unop_injective
      simp [mul_assoc]
    · rintro ⟨r, rfl⟩
      refine ⟨MulOpposite.op ((1 + eT prm) * r.unop), ?_⟩
      apply MulOpposite.unop_injective
      have : eS prm * (1 - eT prm) * (1 + eT prm) = eS prm := by
        have h := eS_eT_eT prm
        calc eS prm * (1 - eT prm) * (1 + eT prm)
            = eS prm - eS prm * eT prm * eT prm := by noncomm_ring
          _ = eS prm := by rw [h, sub_zero]
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
      rw [← mul_assoc, this]
  obtain ⟨w, hw, heq⟩ := hP _ _ hset
  have heq' : eS prm * (1 - eT prm) = eS prm * w.unop := by
    have := congrArg MulOpposite.unop heq
    simpa using this
  refine not_isUnit_of_Tcoeff_tau prm (Tcoeff_tau_of_vanish prm ?_) (hw.unop)
  have h0 : eS prm * (w.unop - 1 + eT prm) = 0 := by
    have : eS prm * (w.unop - 1 + eT prm) = eS prm * w.unop - eS prm * (1 - eT prm) := by
      noncomm_ring
    rw [this, ← heq', sub_self]
  have := Tcoeff_basisElem_mul_mul (sig_mul_tau_mem_T prm) (w.unop - 1 + eT prm)
  rw [h0, Tcoeff_zero (sig_mul_tau_mem_T prm)] at this
  exact this.symm

end DartLean
