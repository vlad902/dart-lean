module

public import Mathlib.Algebra.Module.Injective
public import DartLean.Slop.Rings.R_54.Def
public import DartLean.Slop.Framework.CountabilityTools
public import DartLean.Slop.Modules.PruferPadicModule

@[expose] public section

open TrivSqZeroExt

namespace DartLean

/-! # `RING_000054` is not self-injective

`D = ℤ_(2)` is not complete, so `End_D(V) = ℤ_[2]` is strictly bigger than `D` (here
`V = ℤ(2^∞) = ℚ_[2]/ℤ_[2]`).  Pick `β ∈ ℤ_[2]` which is not even "`D`-rational"
(`a + c β ≠ 0` for all `a, c ∈ D` with `c ≠ 0` — possible since `ℤ_[2]` is uncountable and `D`
countable).  Then the `R_54`-linear map `0 ⊕ V → R_54`, `(0, v) ↦ (0, β v)` does not extend to
`R_54`: an extension is multiplication by some `c`, which acts on `0 ⊕ V` through `c.fst ∈ D`,
and `ℤ(2^∞)` is a faithful `ℤ_[2]`-module.  (Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP
2003), Example 6.6, state non-self-injectivity for every DVR `D`, but their witness
`γ(d vₘ) = d vₘ₋₁` is multiplication by the uniformizer; the statement holds exactly when `D` is
not complete, as here — for complete `D`, e.g. `RING_000122`, `T(D, Q/D)` is self-injective.)

The non-rational `β` is reused in `DartLean/Slop/Rings/R_40/P_107.lean` to show
that `M₂(R_54)` is not CS. -/

namespace R_54

/-! ### A non-rational `2`-adic integer -/

/-- `2`-adic integers `x` satisfying a relation `a + c x = 0` with `a, c ∈ ℤ_(2)`, `c ≠ 0`. -/
def RatSet : Set ℤ_[2] :=
  {x | ∃ a c : R_69, c ≠ 0 ∧ R_69ToPadic a + R_69ToPadic c * x = 0}

theorem ratSet_countable : Set.Countable RatSet := by
  let g : R_69 × R_69 → ℚ_[2] := fun ac ↦ -(R_69ToPadic ac.1 : ℚ_[2]) / (R_69ToPadic ac.2 : ℚ_[2])
  have hsub : RatSet ⊆ (fun x : ℤ_[2] ↦ (x : ℚ_[2])) ⁻¹' Set.range g := by
    rintro x ⟨a, c, hc, h⟩
    have hc' : ((R_69ToPadic c : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
      rw [Ne, PadicInt.coe_eq_zero]
      exact fun h0 ↦ hc (Zpinf.R_69ToPadic_injective (h0.trans (map_zero _).symm))
    refine ⟨(a, c), ?_⟩
    have h' : ((R_69ToPadic a : ℤ_[2]) : ℚ_[2]) + (R_69ToPadic c : ℚ_[2]) * (x : ℚ_[2]) = 0 := by
      rw [← PadicInt.coe_mul, ← PadicInt.coe_add, h, PadicInt.coe_zero]
    simp only [g]
    field_simp
    linear_combination -h'
  exact ((Set.countable_range g).preimage Subtype.val_injective).mono hsub

theorem exists_not_mem_ratSet : ∃ β : ℤ_[2], β ∉ RatSet := by
  by_contra hc
  push Not at hc
  have h := ratSet_countable
  rw [Set.eq_univ_of_forall hc, Set.countable_univ_iff] at h
  exact not_countable h

/-- The chosen non-rational `2`-adic integer. -/
noncomputable def β : ℤ_[2] := exists_not_mem_ratSet.choose

theorem β_not_mem : β ∉ RatSet := exists_not_mem_ratSet.choose_spec

theorem smul_β_comm (b : R_69) (s : Zpinf) : b • (β • s) = β • (b • s) := by
  simp only [Zpinf.r69_smul_def, smul_smul, mul_comm]

/-- **`β` is independent of `1` over `ℤ_(2)`, as an endomorphism of `ℤ(2^∞)`.** -/
theorem indep {a c : R_69} (h : ∀ v : Zpinf, a • v + c • (β • v) = 0) : a = 0 ∧ c = 0 := by
  have h1 : R_69ToPadic a + R_69ToPadic c * β = 0 := by
    refine Zpinf.eq_zero_of_forall_smul_eq_zero fun v ↦ ?_
    rw [add_smul, mul_smul]
    exact h v
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, zero_mul, add_zero] at h1
    exact ⟨Zpinf.R_69ToPadic_injective (h1.trans (map_zero _).symm), rfl⟩
  · exact absurd ⟨a, c, hc, h1⟩ β_not_mem

/-! ### The non-extendable map -/

/-- `(0, v) ↦ (0, β v)` on the square-zero ideal `0 ⊕ V`. -/
noncomputable def βMap : kerIdeal R_69 Zpinf →ₗ[TrivSqZeroExt R_69 Zpinf] TrivSqZeroExt R_69 Zpinf where
  toFun x := inr (β • (x : TrivSqZeroExt R_69 Zpinf).snd)
  map_add' x y := by simp [smul_add]
  map_smul' r x := by
    have hx : (x : TrivSqZeroExt R_69 Zpinf).fst = 0 := RingHom.mem_ker.mp x.property
    simp only [SetLike.val_smul, smul_eq_mul, RingHom.id_apply, mul_inr']
    rw [snd_mul', hx, zero_smul, add_zero, smul_β_comm]

theorem not_baer : ¬ Module.Baer (TrivSqZeroExt R_69 Zpinf) (TrivSqZeroExt R_69 Zpinf) := by
  intro h
  obtain ⟨g, hg⟩ := h (kerIdeal R_69 Zpinf) βMap
  have key : ∀ v : Zpinf, (g 1).fst • v + (-1 : R_69) • (β • v) = 0 := by
    intro v
    have hmem : (inr v : TrivSqZeroExt R_69 Zpinf) ∈ kerIdeal R_69 Zpinf := RingHom.mem_ker.mpr rfl
    have h1 := hg _ hmem
    have h2 : g (inr v) = inr v * g 1 := by
      rw [← smul_eq_mul, ← g.map_smul, smul_eq_mul, mul_one]
    rw [h2, inr_mul'] at h1
    have h3 := congrArg TrivSqZeroExt.snd h1
    simp only [snd_inr] at h3
    change (g 1).fst • v = β • v at h3
    rw [h3, neg_one_smul, add_neg_cancel]
  exact one_ne_zero (neg_eq_zero.mp (indep key).2)

end R_54

end DartLean
