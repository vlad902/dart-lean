module

public import DartLean.Slop.Rings.R_122.Properties
public import DartLean.Slop.Divisibility.ChainRingBezout
public import DartLean.Slop.Divisibility.BezoutCoherent

@[expose] public section

open TrivSqZeroExt

namespace DartLean

/-! # `RING_000122` is coherent (`PROP_000087`)

`R_122 = T(ℤ_[2], ℚ_[2]/ℤ_[2])` is a chain ring (`R_122.preValuationRing`), hence Bézout, and the
annihilator of every element is principal:

* `ann (a, m) = R · (0, 1/a)` for `a ≠ 0` (`(b, n)(a, m) = 0` forces `b = 0` and `a n = 0`);
* `ann (0, m) = R · (1/q, 0)` for `m = [q]` with `‖q‖ > 1` (divisibility of `ℚ_[2]/ℤ_[2]` absorbs
  the second coordinate), and `ann 0 = R`.

So `coherent_of_isBezout_of_fg_annihilator` applies. -/

namespace R_122

/-- Local shorthand: the underlying `TrivSqZeroExt` type of `R_122` (definitionally `R_122`). -/
local notation "T" => TrivSqZeroExt ℤ_[2] Zpinf

theorem fst_mul_eq (x y : T) : (x * y).fst = x.fst * y.fst := fst_mul _ _

theorem leftAnnihilator_eq_span {g gen : T} (hgen : gen * g = 0)
    (h : ∀ r : T, r * g = 0 → ∃ b : T, b * gen = r) :
    leftAnnihilator ({g} : Set T) = Ideal.span {gen} := by
  refine le_antisymm (fun r hr => ?_) ?_
  · obtain ⟨b, rfl⟩ := h r (hr g rfl)
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    rintro x rfl
    exact hgen

/-- **Every element of `R_122` has a principal annihilator.** -/
theorem fg_leftAnnihilator (g : T) : (leftAnnihilator ({g} : Set T)).FG := by
  by_cases hg : g.fst = 0
  · obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ g.snd
    by_cases hq1 : ‖q‖ ≤ 1
    · -- `g = 0`
      have hg0 : g = 0 := by
        refine TrivSqZeroExt.ext hg ?_
        rw [← hq, snd_zero]
        exact Zpinf.mk_eq_zero_iff.mpr hq1
      refine ⟨{1}, ?_⟩
      rw [Finset.coe_singleton, Ideal.span_singleton_one, eq_comm, eq_top_iff]
      intro r _ x hx
      rw [Set.mem_singleton_iff.mp hx, hg0, mul_zero]
    · push Not at hq1
      have hq0 : q ≠ 0 := by rintro rfl; rw [norm_zero] at hq1; linarith
      have hdn : ‖q⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ hq1.le
      set d : ℤ_[2] := ⟨q⁻¹, hdn⟩ with hd
      have hdq : ((d : ℚ_[2])) * q = 1 := inv_mul_cancel₀ hq0
      have hgeq : g = inr (Zpinf.mk q) := by
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [hg, fst_inr]
        · rw [snd_inr, ← hq]
      refine ⟨{inl d}, ?_⟩
      rw [Finset.coe_singleton]
      refine (leftAnnihilator_eq_span ?_ fun r hr => ?_).symm
      · rw [hgeq]
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · rw [R_122.snd_mul', fst_inl, snd_inr, fst_inr, zero_smul, add_zero, snd_zero,
            DartLean.Zpinf.smul_mk, hdq, Zpinf.mk_eq_zero_iff, norm_one]
      · have hsnd := congrArg TrivSqZeroExt.snd hr
        rw [hgeq, R_122.snd_mul', snd_inr, fst_inr, zero_smul, add_zero, snd_zero, DartLean.Zpinf.smul_mk,
          Zpinf.mk_eq_zero_iff] at hsnd
        set e : ℤ_[2] := ⟨(r.fst : ℚ_[2]) * q, hsnd⟩ with he
        have hd0 : d ≠ 0 := by
          intro h0
          have : ((d : ℚ_[2])) = 0 := by rw [h0]; rfl
          rw [this, zero_mul] at hdq
          exact zero_ne_one hdq
        obtain ⟨n, hn⟩ := DartLean.Zpinf.exists_smul_eq hd0 r.snd
        refine ⟨inl e + inr n, ?_⟩
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [fst_mul_eq, fst_add, fst_inl, fst_inr, add_zero, fst_inl]
          apply Subtype.ext
          change (e : ℚ_[2]) * (d : ℚ_[2]) = (r.fst : ℚ_[2])
          rw [he]
          change (r.fst : ℚ_[2]) * q * (d : ℚ_[2]) = (r.fst : ℚ_[2])
          rw [mul_assoc, mul_comm q, hdq, mul_one]
        · rw [R_122.snd_mul', fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
            snd_inl, smul_zero, zero_add, fst_inl, zero_add, hn]
  · set a : ℚ_[2] := (g.fst : ℚ_[2]) with ha
    have ha0 : a ≠ 0 := by rwa [ha, Ne, PadicInt.coe_eq_zero]
    refine ⟨{inr (Zpinf.mk a⁻¹)}, ?_⟩
    rw [Finset.coe_singleton]
    refine (leftAnnihilator_eq_span ?_ fun r hr => ?_).symm
    · refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · rw [R_122.snd_mul', fst_inr, zero_smul, zero_add, snd_inr, snd_zero, DartLean.Zpinf.smul_mk,
          ← ha, mul_inv_cancel₀ ha0, Zpinf.mk_eq_zero_iff, norm_one]
    · have hfst := congrArg TrivSqZeroExt.fst hr
      rw [fst_mul_eq, fst_zero] at hfst
      have hr0 : r.fst = 0 := (mul_eq_zero.mp hfst).resolve_right hg
      have hsnd := congrArg TrivSqZeroExt.snd hr
      rw [R_122.snd_mul', hr0, zero_smul, zero_add, snd_zero] at hsnd
      obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ r.snd
      have hq' : Zpinf.mk q = r.snd := hq
      rw [← hq', DartLean.Zpinf.smul_mk, ← ha, Zpinf.mk_eq_zero_iff] at hsnd
      set c : ℤ_[2] := ⟨a * q, hsnd⟩ with hc
      refine ⟨inl c, ?_⟩
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [fst_mul_eq, fst_inl, fst_inr, mul_zero, hr0]
      · rw [R_122.snd_mul', fst_inl, snd_inr, snd_inl, fst_inr, zero_smul, add_zero,
          DartLean.Zpinf.smul_mk, ← hq']
        congr 1
        change a * q * a⁻¹ = q
        rw [mul_comm a q, mul_assoc, mul_inv_cancel₀ ha0, mul_one]

end R_122

/-- **`RING_000122` is coherent** (`PROP_000087`), on the left; commutative, so on both sides. -/
@[dart_ring_property]
theorem P_87_left_R_122 : P_87.left R_122 := by
  have := R_122.preValuationRing
  have := isBezout_of_preValuationRing (R := R_122)
  exact coherent_of_isBezout_of_fg_annihilator R_122.fg_leftAnnihilator

/-- **`RING_000122` is right coherent** (`PROP_000087`, DART side `3`). -/
@[dart_ring_property]
theorem P_87_right_R_122 : P_87.right R_122 :=
  RingProperty.right_of_isMulCommutative ⟨⟨mul_comm⟩⟩ P_87_left_R_122

end DartLean
