module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.Products.PiIndicatorBaer

@[expose] public section

/-! # `T_102399` — left Rickart ∧ right Bézout ∧ left co-Hopfian ⟹ von Neumann regular

**Statement.** *"ring is Rickart on the left AND ring is Bézout on the right AND ring is
co-Hopfian on the left ===> ring is von Neumann regular"* (`T_102399/LOG.yaml`).

**Proof.**  No published source is known; the argument is elementary.  Let `R` be left
Rickart (`72L+`), right Bézout (`67R+`) and left co-Hopfian (`83L+`), and fix `a ∈ R`.

1. Left Rickart gives an idempotent `e` with `ℓ_R(a) = R e`; in particular `e a = 0`.
2. Right Bézout makes the 2-generated right ideal `a R + e R` principal, say `a R + e R = d R`;
   thus `a = d u` and `e = d v`.
3. `ℓ_R(d) = 0`: if `z d = 0`, then `z a = 0`, so `z ∈ ℓ_R(a) = R e` and `z = z e`, while
   `z e = z d v = 0`.
4. Left co-Hopfianity makes `d` a unit, so `1 ∈ a R + e R`: choose `r s` with `a r + e s = 1`.
5. Left-multiplying by `e` gives `e = e s`, hence `a r = 1 - e`, and then
   `a r a = (1 - e) a = a` since `e a = 0`.
-/

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- **`T_102399`** (side codes `2:72 ∧ 3:67 ∧ 2:83 ⟹ 0:14`): a left Rickart, right Bézout,
left co-Hopfian ring is von Neumann regular. -/
@[dart_ring_theorem]
theorem T_102399 : P_72.left R ∧ P_67.right R ∧ P_83.left R → P_14 R := by
  rintro ⟨h72, h67, h83⟩
  intro a
  obtain ⟨e, he, hann⟩ := P_72_left_iff_exists_isIdempotentElem.mp h72 a
  have hea : e * a = 0 := by
    have hmem : e ∈ leftAnnihilator ({a} : Set R) := by
      rw [hann]
      exact Ideal.mem_span_singleton_self e
    simpa using mem_leftAnnihilator_singleton.mp hmem
  have hae : ∀ z : R, z * a = 0 → z * e = z := by
    intro z hz
    have hmem : z ∈ leftAnnihilator ({a} : Set R) := mem_leftAnnihilator_singleton.mpr hz
    rw [hann] at hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    rw [← hr, mul_assoc, he.eq]
  -- Right Bézout: `a R + e R = d R` in `R`, read in `Rᵐᵒᵖ`.
  have hprinc : (Ideal.span ({MulOpposite.op a, MulOpposite.op e} : Set Rᵐᵒᵖ)).IsPrincipal :=
    @IsBezout.span_pair_isPrincipal Rᵐᵒᵖ _ h67 (MulOpposite.op a) (MulOpposite.op e)
  obtain ⟨d', hd'⟩ := hprinc.principal
  have hd_span : Ideal.span ({d'} : Set Rᵐᵒᵖ) = Ideal.span
      ({MulOpposite.op a, MulOpposite.op e} : Set Rᵐᵒᵖ) := by
    rw [show Ideal.span ({d'} : Set Rᵐᵒᵖ) = Rᵐᵒᵖ ∙ d' from rfl]
    exact hd'.symm
  have ha_mem : MulOpposite.op a ∈ Ideal.span ({d'} : Set Rᵐᵒᵖ) := by
    rw [hd_span]
    exact Ideal.subset_span (by simp)
  have he_mem : MulOpposite.op e ∈ Ideal.span ({d'} : Set Rᵐᵒᵖ) := by
    rw [hd_span]
    exact Ideal.subset_span (by simp)
  obtain ⟨u', hu'⟩ := Ideal.mem_span_singleton'.mp ha_mem
  obtain ⟨v', hv'⟩ := Ideal.mem_span_singleton'.mp he_mem
  set d : R := d'.unop with hd_def
  set u : R := u'.unop with hu_def
  set v : R := v'.unop with hv_def
  have hdu : d * u = a := by
    have := congrArg MulOpposite.unop hu'
    simpa [d, u, hd_def, hu_def] using this
  have hdv : d * v = e := by
    have := congrArg MulOpposite.unop hv'
    simpa [d, v, hd_def, hv_def] using this
  have hd_zero : ∀ z : R, z * d = 0 → z = 0 := by
    intro z hzd
    have hza : z * a = 0 := by rw [← hdu, ← mul_assoc, hzd, zero_mul]
    have hze : z * e = z := hae z hza
    have hze0 : z * e = 0 := by rw [← hdv, ← mul_assoc, hzd, zero_mul]
    exact hze.symm.trans hze0
  have hd_unit : IsUnit d := h83 d hd_zero
  -- Since `d` is a unit, `1 ∈ a R + e R`.
  have h1mem : (1 : Rᵐᵒᵖ) ∈ Ideal.span
      ({MulOpposite.op a, MulOpposite.op e} : Set Rᵐᵒᵖ) := by
    rw [← hd_span]
    obtain ⟨w, hw⟩ := hd_unit
    refine Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op (↑w⁻¹), ?_⟩
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_one]
    rw [← hd_def, ← hw]
    exact Units.mul_inv w
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp h1mem
  set r : R := p.unop with hr_def
  set s : R := q.unop with hs_def
  have hrs : a * r + e * s = 1 := by
    have := congrArg MulOpposite.unop hpq
    simpa [r, s, hr_def, hs_def] using this
  have he_eq_es : e = e * s := by
    calc e = e * 1 := (mul_one e).symm
      _ = e * (a * r + e * s) := by rw [hrs]
      _ = (e * a) * r + (e * e) * s := by noncomm_ring
      _ = e * s := by rw [hea, he.eq, zero_mul, zero_add]
  have hes : e * s = e := he_eq_es.symm
  have har : a * r = 1 - e := by
    have h : a * r + e = 1 := by rwa [hes] at hrs
    exact eq_sub_of_add_eq h
  refine ⟨r, ?_⟩
  rw [har, sub_mul, one_mul, hea, sub_zero]

end DartLean
