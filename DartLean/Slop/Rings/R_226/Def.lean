module

public import DartLean.Slop.Rings.R_225.Def
public import DartLean.Slop.Rings.R_155.Taylor
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

/-! # Real-analytic germs at zero (`RING_000226`) -/

namespace DartLean
open Filter Topology

namespace R_226

def functions : Subring (ℝ → ℝ) where
  carrier := {f | AnalyticAt ℝ f 0}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' hf hg := hf.add hg
  mul_mem' hf hg := hf.mul hg
  neg_mem' hf := hf.neg

noncomputable def germs : Subring (Germ (𝓝 (0 : ℝ)) ℝ) :=
  functions.map (Germ.coeRingHom _)

end R_226

@[implicit_reducible]
noncomputable def R_226 := ↥R_226.germs

noncomputable instance : CommRing R_226 := inferInstanceAs (CommRing ↥R_226.germs)
instance : Nontrivial R_226 := inferInstanceAs (Nontrivial ↥R_226.germs)
attribute [dart_ring] R_226

namespace R_226

noncomputable abbrev val : R_226 →+* Germ (𝓝 (0 : ℝ)) ℝ := germs.subtype

noncomputable def mk (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) : R_226 :=
  ⟨↑f, f, hf, rfl⟩

theorem exists_rep (a : R_226) : ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ val a = ↑f := by
  obtain ⟨f, hf, he⟩ := a.property
  exact ⟨f, hf, he.symm⟩

theorem val_injective : Function.Injective val := Subtype.val_injective

noncomputable def toSmooth : R_226 →+* R_155 :=
  Subring.inclusion (by
    rintro g ⟨f, hf, rfl⟩
    have ha : AnalyticAt ℝ f 0 := hf
    exact ⟨f, ha.eventually_analyticAt.mono fun _ hx => hx.contDiffAt, rfl⟩)

theorem toSmooth_injective : Function.Injective toSmooth := Subring.inclusion_injective _

/-- Taylor expansion of a real-analytic germ. -/
noncomputable def taylor : R_226 →+* PowerSeries ℝ := R_155.taylor.comp toSmooth

theorem coeff_taylor {a : R_226} {f : ℝ → ℝ} (hf : val a = ↑f) (n : ℕ) :
    PowerSeries.coeff n (taylor a) = R_155.tc n f :=
  R_155.coeff_taylor hf n

theorem taylor_injective : Function.Injective taylor := by
  apply (injective_iff_map_eq_zero taylor).mpr
  intro a ha
  obtain ⟨f, hf, hrep⟩ := exists_rep a
  have hderiv (n : ℕ) : iteratedDeriv n f 0 = 0 := by
    have h := coeff_taylor hrep n
    rw [ha, map_zero, R_155.tc] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right (by positivity)
  have htop : analyticOrderAt f 0 = ⊤ := ENat.eq_top_iff_forall_ge.mpr fun n =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr fun i _ => hderiv i
  exact val_injective (hrep.trans (Germ.coe_eq.mpr (analyticOrderAt_eq_top.mp htop)))

instance : IsDomain R_226 := taylor_injective.isDomain taylor

noncomputable def eval : R_226 →+* ℝ := R_225.evalGerm.comp val

@[simp] theorem eval_mk (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) : eval (mk f hf) = f 0 := rfl

theorem isUnit_of_eval_ne_zero {f : R_226} (hf : eval f ≠ 0) : IsUnit f := by
  obtain ⟨F, hF, hrep⟩ := exists_rep f
  have hF0 : F 0 ≠ 0 := by
    change R_225.evalGerm (val f) ≠ 0 at hf
    rwa [hrep] at hf
  refine isUnit_iff_exists_inv.mpr ⟨mk _ (hF.inv hF0), val_injective ?_⟩
  rw [map_mul, map_one, hrep]
  change ((↑F : Germ (𝓝 (0 : ℝ)) ℝ) * ↑(fun x => (F x)⁻¹)) = ↑(1 : ℝ → ℝ)
  exact Germ.coe_eq.mpr ((hF.continuousAt.eventually_ne hF0).mono fun _ hx => mul_inv_cancel₀ hx)

instance : IsLocalRing R_226 where
  isUnit_or_isUnit_of_add_one {a b} h := by
    have he : eval a + eval b = 1 := by rw [← map_add, h, map_one]
    by_cases ha : eval a = 0
    · exact Or.inr (isUnit_of_eval_ne_zero (by simp [ha] at he; simp [he]))
    · exact Or.inl (isUnit_of_eval_ne_zero ha)

theorem mem_maximalIdeal_iff (a : R_226) :
    a ∈ IsLocalRing.maximalIdeal R_226 ↔ eval a = 0 := by
  rw [IsLocalRing.mem_maximalIdeal]
  exact ⟨fun h => not_not.mp (mt isUnit_of_eval_ne_zero h),
    fun h hu => by simpa [h] using hu.map eval⟩

noncomputable def X : R_226 := mk id analyticAt_id

theorem taylor_X : taylor X = PowerSeries.X := R_155.taylor_germX

theorem exists_pow_mul_unit {a : R_226} (ha : a ≠ 0) :
    ∃ (n : ℕ) (u : R_226ˣ), a = X ^ n * (u : R_226) := by
  obtain ⟨f, hf, hrep⟩ := exists_rep a
  have hn : ¬ ∀ᶠ z in 𝓝 (0 : ℝ), f z = 0 :=
    fun h => ha (val_injective (hrep.trans (Germ.coe_eq.mpr h)))
  obtain ⟨n, g, hg, hg0, he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  obtain ⟨u, hu⟩ := isUnit_of_eval_ne_zero (f := mk g hg) hg0
  refine ⟨n, u, val_injective ?_⟩
  rw [hrep, hu, map_mul, map_pow]
  change (↑f : Germ (𝓝 (0 : ℝ)) ℝ) = ((id : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) ^ n * ↑g
  rw [← Germ.coe_pow, ← Germ.coe_mul]
  exact Germ.coe_eq.mpr (he.mono fun z hz => by simpa [smul_eq_mul] using hz)

theorem maximalIdeal_eq_span_X : IsLocalRing.maximalIdeal R_226 = Ideal.span {X} := by
  apply le_antisymm
  · intro a ha
    by_cases ha0 : a = 0
    · simp [ha0]
    obtain ⟨n, u, rfl⟩ := exists_pow_mul_unit ha0
    cases n with
    | zero => exact (ha (by simpa only [pow_zero, one_mul] using u.isUnit)).elim
    | succ n =>
      rw [pow_succ, mul_assoc, mul_comm X, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((mem_maximalIdeal_iff X).mpr rfl))

instance : IsDiscreteValuationRing R_226 := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨X, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal X ?_ maximalIdeal_eq_span_X, ?_⟩
  · intro h
    simpa [taylor_X] using congrArg taylor h
  · intro a ha
    obtain ⟨n, u, hu⟩ := exists_pow_mul_unit ha
    exact ⟨n, u, hu.symm⟩

end R_226
end DartLean
