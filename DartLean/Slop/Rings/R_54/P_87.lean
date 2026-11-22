module

public import DartLean.Slop.Rings.R_54.RegularLocus
public import DartLean.Slop.Divisibility.ChainRingBezout
public import DartLean.Slop.Divisibility.BezoutCoherent
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

open TrivSqZeroExt

namespace DartLean

/-! # `RING_000054` is coherent (`PROP_000087`)

`R_54 = T(ℤ_(2), ℚ/ℤ_(2))` is a chain ring (`R_54.preValuationRing`), hence Bézout, and the
annihilator of every element is principal:

* `ann (a, m) = R · (0, [1/a])` for `a ≠ 0` (`(b, n)(a, m) = 0` forces `b = 0` and `a n = 0`, and
  then `‖n‖ ≤ ‖1/a‖` in `ℚ_[2]` makes `[n]` a `ℤ_(2)`-multiple of `[1/a]`);
* `ann (0, m) = R · (2ᵏ, 0)` where `ann_{ℤ_(2)}(m) = (2ᵏ)` (divisibility of `ℚ/ℤ_(2)` absorbs the
  second coordinate).

So `coherent_of_isBezout_of_fg_annihilator` applies. -/

namespace R_54

/-- Local shorthand: the underlying `TrivSqZeroExt` type of `R_54` (definitionally `R_54`). -/
local notation "T" => TrivSqZeroExt R_69 Zpinf

/-- If `‖q‖ ≤ ‖p‖` then `[q] ∈ ℤ_(2) · [p]` (in fact `ℤ · [p]`). -/
theorem exists_smul_of_norm_le {p q : ℚ_[2]} (h : ‖q‖ ≤ ‖p‖) :
    ∃ d : R_69, d • Zpinf.mk p = Zpinf.mk q := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hq : q = 0 := norm_le_zero_iff.mp (by simpa using h)
    exact ⟨0, by simp [hq]⟩
  have hp' : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hz : ‖q / p‖ ≤ 1 := by
    rw [norm_div, div_le_one (lt_of_le_of_ne (norm_nonneg _) hp'.symm)]; exact h
  set z : ℤ_[2] := ⟨q / p, hz⟩
  obtain ⟨m, hm⟩ := Zpinf.exists_intCast_smul_eq z (Zpinf.mk p)
  refine ⟨(m : R_69), ?_⟩
  rw [Zpinf.r69_smul_def, Zpinf.r69ToPadic_intCast, hm, DartLean.Zpinf.smul_mk]
  congr 1
  exact div_mul_cancel₀ _ hp

theorem leftAnnihilator_eq_span {g gen : T} (hgen : gen * g = 0)
    (h : ∀ r : T, r * g = 0 → ∃ b : T, b * gen = r) :
    leftAnnihilator ({g} : Set T) = Ideal.span {gen} := by
  refine le_antisymm (fun r hr => ?_) ?_
  · obtain ⟨b, rfl⟩ := h r (hr g rfl)
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    rintro x rfl
    exact hgen

/-- **Every element of `R_54` has a principal annihilator.** -/
theorem fg_leftAnnihilator (g : T) : (leftAnnihilator ({g} : Set T)).FG := by
  by_cases hg : g.fst = 0
  · -- `ann_{ℤ_(2)}(g.snd) = (2ᵏ)`
    let I : Ideal R_69 := LinearMap.ker (LinearMap.toSpanSingleton R_69 Zpinf g.snd)
    have hmemI : ∀ b, b ∈ I ↔ b • g.snd = 0 := fun b ↦ by
      simp [I, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    have hI : I ≠ ⊥ := by
      obtain ⟨N, hN⟩ := exists_two_pow_smul_eq_zero g.snd
      intro h
      have : (2 : R_69) ^ N ∈ I := (hmemI _).mpr hN
      rw [h, Ideal.mem_bot] at this
      exact pow_ne_zero N irreducible_two.ne_zero this
    obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI irreducible_two
    have hgeq : g = inr g.snd := TrivSqZeroExt.ext (by rw [hg, fst_inr]) rfl
    refine ⟨{inl ((2 : R_69) ^ k)}, ?_⟩
    rw [Finset.coe_singleton]
    refine (leftAnnihilator_eq_span ?_ fun r hr => ?_).symm
    · have h2k : (2 : R_69) ^ k • g.snd = 0 :=
        (hmemI _).mp (hk ▸ Ideal.mem_span_singleton_self _)
      rw [hgeq, mul_inr', fst_inl, h2k, inr_zero]
    · rw [hgeq, mul_inr'] at hr
      have hsnd : r.fst ∈ I := (hmemI _).mpr (by simpa using congrArg TrivSqZeroExt.snd hr)
      rw [hk, Ideal.mem_span_singleton] at hsnd
      obtain ⟨e, he⟩ := hsnd
      obtain ⟨n, hn⟩ := Zpinf.exists_r69_smul_eq (pow_ne_zero k irreducible_two.ne_zero) r.snd
      refine ⟨inl e + inr n, ?_⟩
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [fst_mul, fst_add, fst_inl, fst_inr, add_zero, fst_inl, he, mul_comm]
      · rw [snd_mul', fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
          snd_inl, smul_zero, zero_add, fst_inl, zero_add, hn]
  · set a : ℚ_[2] := (R_69ToPadic g.fst : ℚ_[2]) with ha
    have ha0 : a ≠ 0 := by
      rw [ha, Ne, PadicInt.coe_eq_zero]
      exact fun h ↦ hg (Zpinf.R_69ToPadic_injective (h.trans (map_zero _).symm))
    refine ⟨{inr (Zpinf.mk a⁻¹)}, ?_⟩
    rw [Finset.coe_singleton]
    refine (leftAnnihilator_eq_span ?_ fun r hr => ?_).symm
    · refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · rw [snd_mul', fst_inr, zero_smul, zero_add, snd_inr, snd_zero, smul_mk,
          ← ha, mul_inv_cancel₀ ha0, Zpinf.mk_eq_zero_iff, norm_one]
    · have hfst := congrArg TrivSqZeroExt.fst hr
      rw [fst_mul, fst_zero] at hfst
      have hr0 : r.fst = 0 := (mul_eq_zero.mp hfst).resolve_right hg
      have hsnd := congrArg TrivSqZeroExt.snd hr
      rw [snd_mul', hr0, zero_smul, zero_add, snd_zero] at hsnd
      obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ r.snd
      have hq' : Zpinf.mk q = r.snd := hq
      rw [← hq', smul_mk, ← ha, Zpinf.mk_eq_zero_iff, norm_mul] at hsnd
      have hle : ‖q‖ ≤ ‖a⁻¹‖ := by
        have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
        rw [norm_inv]
        calc ‖q‖ = ‖a‖⁻¹ * (‖a‖ * ‖q‖) := by field_simp
          _ ≤ ‖a‖⁻¹ * 1 := by gcongr
          _ = ‖a‖⁻¹ := mul_one _
      obtain ⟨c, hc⟩ := exists_smul_of_norm_le hle
      refine ⟨inl c, ?_⟩
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [fst_mul, fst_inl, fst_inr, mul_zero, hr0]
      · rw [snd_mul', fst_inl, snd_inr, snd_inl, fst_inr, zero_smul, add_zero, hc, hq']

end R_54

/-- **`RING_000054` is coherent** (`PROP_000087`), on the left; commutative, so on both sides. -/
@[dart_ring_property]
theorem P_87_left_R_54 : P_87.left R_54 := by
  have := isBezout_of_preValuationRing (R := R_54)
  exact coherent_of_isBezout_of_fg_annihilator R_54.fg_leftAnnihilator

/-- **`RING_000054` is right coherent** (`PROP_000087`, DART side `3`). -/
@[dart_ring_property]
theorem P_87_right_R_54 : P_87.right R_54 :=
  RingProperty.right_of_isMulCommutative ⟨⟨mul_comm⟩⟩ P_87_left_R_54

end DartLean
