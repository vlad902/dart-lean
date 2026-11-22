module

public import DartLean.Slop.Rings.R_146.Inter
public import DartLean.Slop.Idealization.NilKernelTransfer
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Valuation.FGCSemilocal

@[expose] public section

/-! # `R_146`: ring-property facts

Proofs of `P_m` facts about `R_146` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `RING_000146 × PROP_000024`: **Facchini's torch ring is semilocal.**  Every maximal ideal
contains the nil ideal `P = ker(R ↠ S)`, so the maximal ideals of `R` are those of
`S = V₁ ∩ V₂`, of which there are exactly two (`R_146.isMaximal_eq_QV_or_QW`); a commutative
ring with finitely many maximal ideals is semilocal. -/
@[dart_ring_property]
theorem P_24_R_146 (prm : R_146.Param) : P_24 (R_146 prm) := by
  refine DartLean.P_24_of_finite_maximal ((Set.toFinite {R_146.QV prm,
    R_146.QW prm}).subset fun Q hQ => ?_)
  rcases R_146.isMaximal_eq_QV_or_QW prm Q hQ with rfl | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ rfl

end

section

open R_146 R_146.Torch R_146.Pair R_146

/-- **Facchini's torch ring is not coherent.**  Take `0 ≠ u ∈ S ∩ M₁` and `a = (u, 0)`.  Its
annihilator is `ν(u⁻²M₁)` (`ν(y)·a = ν(u²y)`); if `(a)` were finitely presented the annihilator
would be finitely generated, hence principal (`R` is Bézout), `= (ν(y₀))`, so every `y` with
`u²y ∈ M₁` would satisfy `y ≡ q y₀ (mod M₁)` for some `q ∈ V₁`.  If `y₀ ∈ M₁`, `y = 1` breaks
this; otherwise `y = w/u` with `w² = y₀` does (the value group of `V₁` is divisible, so the
annihilator has no generator). -/
theorem R_146.not_coherent (prm : R_146.Param) : ¬ P_87.left (R_146 prm) := by
  intro hcoh'
  have hcoh : ∀ I : Ideal (TR prm), I.FG → Module.FinitePresentation (TR prm) I := hcoh'
  obtain ⟨u, huV, huW⟩ := exists_sep prm.ne_top₁ prm.ne_top₂ (sumTop prm)
  have huW1 : prm.V₂.valuation u = 1 := val_eq_one_of_one_sub huW
  have hu0 : u ≠ 0 := coe_ne_zero_of_val_eq_one huW1
  have huS : u ∈ R_146.S prm :=
    ⟨(prm.V₁.valuation_le_one_iff _).1 huV.le, (prm.V₂.valuation_le_one_iff _).1 huW1.le⟩
  set a : TR prm := tau _ _ (R_146.smul_mem prm) ⟨u, huS⟩ with ha
  have hfp : Module.FinitePresentation (TR prm) (Ideal.span {a}) :=
    hcoh (Ideal.span {a}) (Submodule.fg_span_singleton a)
  let f : TR prm →ₗ[TR prm] Ideal.span {a} :=
    LinearMap.toSpanSingleton (TR prm) (Ideal.span {a}) ⟨a, Ideal.mem_span_singleton_self a⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨c, Subtype.ext (by simp [f])⟩
  have hker : (LinearMap.ker f).FG := Module.FinitePresentation.fg_ker f hf
  have hmemker : ∀ r, r ∈ LinearMap.ker f ↔ r * a = 0 := by
    intro r
    simp [f, LinearMap.mem_ker, Subtype.ext_iff]
  have : IsBezout (TR prm) := isBezout (cycComparable prm)
  obtain ⟨g, hg⟩ := (IsBezout.isPrincipal_of_FG (LinearMap.ker f : Ideal (TR prm)) hker).principal
  have hne : (⟨u, huS⟩ : R_146.S prm) ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have hkerP : ∀ r, r * a = 0 →
      r ∈ P (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2) := by
    intro r hr
    have := congrArg (piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2)) hr
    rw [map_mul, ha, piS_tau, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hne
  have hgker : g ∈ LinearMap.ker f := hg ▸ Submodule.mem_span_singleton_self g
  obtain ⟨y₀, rfl⟩ := mem_P.1 (hkerP _ ((hmemker _).1 hgker))
  have hnua : ∀ y, nu (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2) y * a =
      nu (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2) (u ^ 2 * y) := fun y => by
    rw [mul_comm, ha, tau_mul_nu]
  have hy0 : u ^ 2 * y₀ ∈ R_146.M prm := by
    have := (hmemker _).1 hgker
    rwa [hnua, nu_eq_zero_iff] at this
  have hrep : ∀ y, u ^ 2 * y ∈ R_146.M prm →
      ∃ q : F₂tbar, prm.V₁.valuation q ≤ 1 ∧ y - q * y₀ ∈ R_146.M prm := by
    intro y hy
    have hmem : nu (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2) y ∈
        LinearMap.ker f := (hmemker _).2 (by rw [hnua, nu_eq_zero_iff]; exact hy)
    rw [hg] at hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    rw [smul_eq_mul, mul_nu] at hr
    refine ⟨(piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2) r : F₂tbar) ^ 2,
      ?_, ?_⟩
    · rw [map_pow]; exact pow_le_one₀ zero_le (val_le_one_left _ _ _)
    · rw [← nu_eq_zero_iff (hM := R_146.smul_mem prm) (p := 2), nu_sub, ← hr, sub_self]
  have hqmul : ∀ q x : F₂tbar, prm.V₁.valuation q ≤ 1 → x ∈ R_146.M prm →
      q * x ∈ R_146.M prm := by
    intro q x hq hx
    rw [R_146.mem_M] at hx ⊢
    rw [map_mul]
    calc prm.V₁.valuation q * prm.V₁.valuation x ≤ 1 * prm.V₁.valuation x :=
          mul_le_mul_left hq _
      _ < 1 := by rwa [one_mul]
  by_cases hyM : y₀ ∈ R_146.M prm
  · obtain ⟨q, hq, hqm⟩ := hrep 1 (by
      rw [mul_one, R_146.mem_M, map_pow]; exact pow_lt_one₀ zero_le huV two_ne_zero)
    have := (R_146.M prm).add_mem hqm (hqmul q y₀ hq hyM)
    rw [sub_add_cancel] at this
    exact R_146.one_notMem_M prm this
  · obtain ⟨w, hw⟩ := hroot y₀
    have hsw : u * w ∈ R_146.M prm := by
      rw [R_146.mem_M]
      by_contra hcon
      push Not at hcon
      have h1 : 1 ≤ prm.V₁.valuation (u * w) ^ 2 := one_le_pow₀ hcon
      rw [← map_pow, mul_pow, hw] at h1
      exact absurd hy0 (by rw [R_146.mem_M]; exact not_lt.mpr h1)
    have hyy : u ^ 2 * (w / u) = u * w := by field_simp
    obtain ⟨q, hq, hqm⟩ := hrep (w / u) (hyy ▸ hsw)
    have h1 : w * (1 - q * (u * w)) ∈ R_146.M prm := by
      have : w * (1 - q * (u * w)) = u * (w / u - q * y₀) := by
        rw [← hw]; field_simp
      rw [this]
      exact R_146.smul_mem prm u huS _ hqm
    have h2 : prm.V₁.valuation (q * (u * w)) < 1 := hqmul q _ hq hsw
    have h3 : prm.V₁.valuation (1 - q * (u * w)) = 1 := val_one_sub_eq_one h2
    rw [R_146.mem_M, map_mul, h3, mul_one] at h1
    exact hyM (by rw [R_146.mem_M, ← hw, map_pow]; exact pow_lt_one₀ zero_le h1 two_ne_zero)

/-- `RING_000146 × PROP_000087` (right): **Facchini's torch ring is not right coherent** — it is
commutative, and not coherent (`R_146.not_coherent`).  Holds for every parameter. -/
@[dart_ring_property]
theorem not_P_87_right_R_146 (prm : R_146.Param) : ¬ P_87.right (R_146 prm) := fun h =>
  R_146.not_coherent prm
    ((RingProperty.left_iff_right_of_isMulCommutative CommMagma.to_isCommutative).mpr h)

end

section

/-- `RING_000146 × PROP_000101` (left): **Facchini's torch ring has essential socle.**  The ideal
generated by `ν(1) = (0, 1)` lies in every nonzero ideal (`R_146.nu_one_mem`), so it is a minimal
ideal — inside the socle — meeting every nonzero ideal: `R` is uniform with nonzero socle.  Holds
for every parameter. -/
@[dart_ring_property]
theorem P_101_left_R_146 (prm : R_146.Param) : P_101.left (R_146 prm) := by
  refine SqDomain.P_101_of_forall_le (R := R_146.TR prm)
    (K := Ideal.span {R_146.Torch.nu (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2) 1})
    ?_ fun J hJ => (Ideal.span_singleton_le_iff_mem J).2 (R_146.nu_one_mem prm J hJ)
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact R_146.nu_one_ne_zero prm

end

section

/-- `RING_000146 × PROP_000139`: **Facchini's torch ring is universally Japanese.**  `R ↠ S`
has square-zero kernel `P`, so a finite-type `R`-domain is a finite-type `S`-domain
(`NilKernel.P_139_of_surjective_of_ker_le_nilradical`); and `S = V₁ ∩ V₂` is a Bézout domain with
algebraically closed fraction field, hence N-2 and, being Prüfer, universally Japanese (Lyu,
`T_100336`).  Holds for every parameter. -/
@[dart_ring_property]
theorem P_139_R_146 (prm : R_146.Param) : P_139 (R_146 prm) :=
  NilKernel.P_139_of_surjective_of_ker_le_nilradical
    (R_146.Torch.piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2))
    R_146.Torch.piS_surjective (R_146.ker_piS_le_nilradical prm) (R_146.P_139 prm)

end

end DartLean
