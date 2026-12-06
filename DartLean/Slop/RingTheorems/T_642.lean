module

public import DartLean.Slop.RingTheorems.T_101181
public import DartLean.Slop.RingProperties.P_6.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_642` — semiprimitive right quasi-duo ⟹ reduced

**Citation** (DaRT `CITE_000747`, for `LOG_000642`): C. Huh, S. H. Jang, C. O. Kim and Y. Lee,
*Rings whose maximal one-sided ideals are two-sided*, Bull. Korean Math. Soc. **39** (2002)
411–422, Corollary 2, p. 413.

**Sidedness.**  `0:6 ∧ 3:96 ⟹ 0:10`; the row is not symmetric, so the engine also applies the
left mirror `T_642_mirror`.

**Proof** (left-handed).  In a left quasi-duo ring every `R/𝔪`, `𝔪` a maximal left ideal, is a
division ring (`SPFPFQD.mem_of_mul_mem_left`), so `b² = 0 ∈ 𝔪` forces `b ∈ 𝔪`.  Hence `b` lies in
every maximal left ideal, i.e. in `J(R) = 0`.  No strengthening. -/

variable {R : Type u} [Ring R]

/-- Mirror of **T_642** (left): semiprimitive ∧ left quasi-duo ⟹ reduced. -/
theorem T_642_mirror (h : P_6 R ∧ P_96.left R) : P_10 R := by
  obtain ⟨h6, h96⟩ := h
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun b hb2 => ?_
  have hbb : b * b = 0 := by rw [← pow_two]; exact hb2
  have hJ : b ∈ Ring.jacobson R := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    refine Submodule.mem_sInf.mpr fun (I : Ideal R) hI => ?_
    by_contra hb
    exact hb (SPFPFQD.mem_of_mul_mem_left h96 hI (by rw [hbb]; exact I.zero_mem) hb)
  have h6' : Ring.jacobson R = ⊥ := h6
  rwa [h6', Submodule.mem_bot] at hJ

/-- **T_642**: semiprimitive ∧ right quasi-duo ⟹ reduced. -/
@[dart_ring_theorem]
theorem T_642 (h : P_6 R ∧ P_96.right R) : P_10 R :=
  (SymmetricRingProperty.symmetric_iff' R P_10).mpr
    (T_642_mirror (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_6).mp h.1,
      h.2⟩)

end DartLean
