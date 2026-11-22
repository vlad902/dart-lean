module

public import DartLean.Slop.Rings.R_81.Def
public import DartLean.Slop.Socle.SocleSingularConstructions

@[expose] public section

namespace DartLean

universe u

open GoodearlBergman

/-! # The socles of `RING_000081` (`SUB_7`, `SUB_8`)

Goodearl's `Q = R + J ⊆ End_F(K)`, `K = F((t))`.  Both socles are the ideal of finite-rank
elements of `Q`, which is Goodearl's `J` (a finite-rank element of `R₂` has `ψ = 0`, since
multiplication by `a ≠ 0` is injective on the infinite-dimensional `tⁿT`).  `Q` contains every
rank-one map `θ ⊗ u` whose functional `θ` kills some `tⁿT`; these act transitively on `K ∖ {0}`,
and the coordinate functionals of the range of a finite-rank `x ∈ Q` composed with `x` are of
this kind.  So the general `EndSocle` criteria apply, with "kills some `tⁿT`" as the admissible
functionals. -/

namespace GoodearlBergman

variable {F : Type u} [Field F]

/-- A finite-rank element of `Q` kills some `tⁿT`. -/
theorem exists_kills_Tge_of_fg {x : E F} (hx : x ∈ Qsub F) (hfg : (LinearMap.range x).FG) :
    ∃ n : ℤ, ∀ y ∈ Tge F n, x y = 0 := by
  obtain ⟨a, n, -, hxa, -⟩ := Qsub_le_R2 hx
  by_cases ha : a = 0
  · exact ⟨n, fun y hy => by rw [hxa y hy, ha, zero_mul]⟩
  exfalso
  have : Module.Finite F (LinearMap.range x) := Module.Finite.iff_fg.mpr hfg
  let v : ℕ → LinearMap.range x := fun m =>
    ⟨x (HahnSeries.single (n + m) 1), LinearMap.mem_range_self _ _⟩
  have hmem : ∀ m : ℕ, HahnSeries.single (n + m) (1 : F) ∈ Tge F n := fun m => by
    rw [mem_Tge]
    intro i hi
    rw [HahnSeries.coeff_single_of_ne (by omega)]
  have hli : LinearIndependent F v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 : ∑ j ∈ s, g j • x (HahnSeries.single (n + j) 1) = 0 := by
      have := congrArg Subtype.val hg
      simpa [v] using this
    have hsum : ∑ j ∈ s, g j • HahnSeries.single (n + j) (1 : F) ∈ Tge F n :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
    have h2 : a * ∑ j ∈ s, g j • HahnSeries.single (n + j) (1 : F) = 0 := by
      rw [← hxa _ hsum, map_sum]
      simpa only [map_smul] using h1
    have h3 := (mul_eq_zero.mp h2).resolve_left ha
    have h4 := congrArg (fun z : K F => z.coeff (n + i)) h3
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, HahnSeries.coeff_zero] at h4
    rw [Finset.sum_eq_single i] at h4
    · simpa using h4
    · intro j _ hji
      rw [HahnSeries.coeff_single_of_ne (by omega), smul_zero]
    · intro h
      exact absurd hi h
  have := hli.finite_of_isNoetherian
  exact not_finite ℕ

/-- The admissible functionals: those killing some `tⁿT`. -/
def KillsTge (θ : K F →ₗ[F] F) : Prop := ∃ n : ℤ, ∀ y ∈ Tge F n, θ y = 0

theorem isJ_smulRight {θ : K F →ₗ[F] F} (hθ : KillsTge θ) (u : K F) : IsJ (θ.smulRight u) := by
  obtain ⟨n, hn⟩ := hθ
  refine ⟨?_, max n 1, by omega, fun y hy => ?_⟩
  · have hle : LinearMap.range (θ.smulRight u) ≤ F ∙ u := by
      rintro _ ⟨v, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    exact Submodule.finiteDimensional_of_le hle
  · rw [LinearMap.smulRight_apply, hn y (Tge_antitone (by omega) hy), zero_smul]

theorem smulRight_mem_Qsub {θ : K F →ₗ[F] F} (hθ : KillsTge θ) (u : K F) :
    θ.smulRight u ∈ Qsub F :=
  ⟨0, zero_mem _, _, isJ_smulRight hθ u, by rw [zero_add]⟩

/-- A coordinate functional, normalized at a nonzero vector, is admissible. -/
theorem exists_killsTge_apply_eq_one {w : K F} (hw : w ≠ 0) :
    ∃ θ : K F →ₗ[F] F, KillsTge θ ∧ θ w = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, w.coeff k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hw (HahnSeries.ext (funext hc))
  refine ⟨(w.coeff k)⁻¹ • HahnSeries.coeff.linearMap (R := F) k, ⟨k + 1, fun y hy => ?_⟩, ?_⟩
  · simp [(mem_Tge.mp hy) k (by omega)]
  · simp [inv_mul_cancel₀ hk]

end GoodearlBergman

namespace R_81

variable (prm : R_81.Param.{u})

/-- `R_81` as a ring of endomorphisms of `K = F((t))`. -/
noncomputable def toEnd : R_81 prm →+* E (F_81 prm) := (Qsub (F_81 prm)).subtype

theorem toEnd_injective : Function.Injective (toEnd prm) := Subtype.val_injective

theorem smulRight_mem_range {θ : K (F_81 prm) →ₗ[F_81 prm] F_81 prm} (hθ : KillsTge θ)
    (u : K (F_81 prm)) : θ.smulRight u ∈ Set.range (toEnd prm) :=
  ⟨⟨_, smulRight_mem_Qsub hθ u⟩, rfl⟩

theorem killsTge_comp (x : R_81 prm) (hx : (LinearMap.range (toEnd prm x)).FG)
    (χ : LinearMap.range (toEnd prm x) →ₗ[F_81 prm] F_81 prm) :
    KillsTge (χ.comp (toEnd prm x).rangeRestrict) := by
  obtain ⟨n, hn⟩ := exists_kills_Tge_of_fg x.property hx
  refine ⟨n, fun y hy => ?_⟩
  have : (toEnd prm x).rangeRestrict y = 0 := Subtype.ext (hn y hy)
  rw [LinearMap.comp_apply, this, map_zero]

theorem exists_apply_eq {w : K (F_81 prm)} (hw : w ≠ 0) (t : K (F_81 prm)) :
    ∃ d : R_81 prm, toEnd prm d w = t := by
  obtain ⟨θ, hθ, hθw⟩ := exists_killsTge_apply_eq_one hw
  refine ⟨⟨_, smulRight_mem_Qsub hθ t⟩, ?_⟩
  change θ.smulRight t w = t
  rw [LinearMap.smulRight_apply, hθw, one_smul]

end R_81

open R_81 in
/-- **`SUB_8` (left socle) for `RING_000081`**: the finite-rank elements of `Q` (Goodearl's `J`). -/
theorem R_81_mem_socle_iff (prm : R_81.Param.{u}) (x : R_81 prm) :
    x ∈ Ring.socle (R_81 prm) ↔ (LinearMap.range (toEnd prm x)).FG := by
  refine ⟨fun hx => EndSocle.fg_range_of_mem_socle (toEnd prm) (toEnd_injective prm)
    (fun w hw => ?_) hx, fun hx => EndSocle.mem_socle_of_fg_range' (toEnd prm) KillsTge
    (toEnd_injective prm) (fun _ hθ u => smulRight_mem_range prm hθ u) (killsTge_comp prm)
    (fun _ hw t => exists_apply_eq prm hw t) hx⟩
  obtain ⟨θ, hθ, hθw⟩ := exists_killsTge_apply_eq_one hw
  refine ⟨⟨_, smulRight_mem_Qsub hθ w⟩, ?_, ?_⟩
  · change θ.smulRight w w ≠ 0
    rwa [LinearMap.smulRight_apply, hθw, one_smul]
  · exact (Submodule.fg_span_singleton w).of_le (by
      rintro _ ⟨v, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))

open R_81 in
/-- **`SUB_7` (right socle) for `RING_000081`**: again the finite-rank elements of `Q`. -/
theorem R_81_mem_socle_op_iff (prm : R_81.Param.{u}) (x : (R_81 prm)ᵐᵒᵖ) :
    x ∈ Ring.socle (R_81 prm)ᵐᵒᵖ ↔ (LinearMap.range (toEnd prm x.unop)).FG := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  rw [MulOpposite.unop_op]
  refine ⟨fun hx => EndSocle.fg_range_of_op_mem_socle (toEnd prm) (toEnd_injective prm)
    (fun w => ?_) hx, fun hx => EndSocle.op_mem_socle_of_fg_range' (toEnd prm) KillsTge
    (toEnd_injective prm) (fun _ hθ u => smulRight_mem_range prm hθ u) (killsTge_comp prm) hx⟩
  obtain ⟨θ, hθ, hθ1⟩ := exists_killsTge_apply_eq_one (one_ne_zero (α := K (F_81 prm)))
  refine ⟨⟨_, smulRight_mem_Qsub hθ w⟩, ⟨1, ?_⟩, ?_⟩
  · change θ.smulRight w 1 = w
    rw [LinearMap.smulRight_apply, hθ1, one_smul]
  · exact (Submodule.fg_span_singleton w).of_le (by
      rintro _ ⟨v, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))

end DartLean
