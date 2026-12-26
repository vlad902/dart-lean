module

public import Mathlib.RingTheory.PowerSeries.Basic
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.Rings.R_139.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # A two-generated faithful ideal that is not a generator (FPF fails for `R[X]`, `R⟦X⟧`)

Let `S` be commutative and `t, x ∈ S` with `t² = 0`, `ann t = tS`, `x` a non-zero-divisor and
`1 ∉ (t, x)`.  Then the ideal `I = (t, x)` is finitely generated and faithful (`ann I ⊆ ann x = 0`)
but not a generator: for any `φ : I → S`, `t φ(t) = φ(t²) = 0` gives `φ(t) = t a`, and
`x φ(t) = t φ(x)` gives `t (φ(x) - x a) = 0`, so `φ(x) ∈ xS + tS = I`.  Hence every map `Iⁿ → S`
lands in `I ≠ S`, and `S` is not (left) FPF (`PROP_000079`).

Applied to `R_139 = T(ℤ/8, ℤ/8)` (quasi-Frobenius, hence FPF) with `t = ε = (0, 1)` and `x = X`,
this refutes `MP_12` and `MP_14` for `PROP_000079` (Faith–Page, *FPF Ring Theory*, LMS LN **88**:
QF rings are FPF; a commutative Noetherian FPF ring is a product of Dedekind domains and QF rings,
which `R_139[X]` is not). -/

namespace DartLean

universe u

namespace R_100188

variable {S : Type u} [CommRing S]

/-- Every `S`-linear map `I → S` lands in `I`, for `I = (t, x)`. -/
theorem map_mem (t x : S) (ht : t * t = 0) (hann : ∀ s, t * s = 0 → ∃ r, s = t * r)
    (I : Ideal S) (htI : t ∈ I) (hxI : x ∈ I) (hI : ∀ m ∈ I, ∃ c d : S, c * t + d * x = m)
    (φ : I →ₗ[S] S) (m : I) : φ m ∈ I := by
  let t' : I := ⟨t, htI⟩
  let x' : I := ⟨x, hxI⟩
  -- `φ t' = t * a`
  have h1 : t * φ t' = 0 := by
    rw [← smul_eq_mul, ← map_smul]
    have : t • t' = 0 := Subtype.ext (by simp [t', ht])
    rw [this, map_zero]
  obtain ⟨a, ha⟩ := hann _ h1
  -- `φ x' = x * a + t * b`
  have h2 : x * φ t' = t * φ x' := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul]
    congr 1
    exact Subtype.ext (by simp [t', x', mul_comm])
  obtain ⟨b, hb⟩ := hann (φ x' - x * a) (by
    rw [mul_sub, ← h2, ha]; ring)
  have hx'mem : φ x' ∈ I := by
    have : φ x' = x * a + t * b := by rw [← hb]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hxI) (I.mul_mem_right _ htI)
  have ht'mem : φ t' ∈ I := by rw [ha]; exact I.mul_mem_right _ htI
  obtain ⟨c, d, hcd⟩ := hI m m.property
  have hm : m = c • t' + d • x' := Subtype.ext (by simp [t', x', ← hcd, smul_eq_mul])
  rw [hm, map_add, map_smul, map_smul]
  exact I.add_mem (I.mul_mem_left _ ht'mem) (I.mul_mem_left _ hx'mem)

/-- **The engine.**  `S` is not (left) FPF. -/
theorem not_P_79 (t x : S) (ht : t * t = 0) (hann : ∀ s, t * s = 0 → ∃ r, s = t * r)
    (hx : ∀ s, x * s = 0 → s = 0) (hone : ∀ a b : S, a * t + b * x ≠ 1) :
    ¬ P_79.left S := by
  intro h
  have htI : t ∈ Ideal.span {t, x} := Ideal.subset_span (by simp)
  have hxI : x ∈ Ideal.span {t, x} := Ideal.subset_span (by simp)
  have hI : ∀ m ∈ Ideal.span {t, x}, ∃ c d : S, c * t + d * x = m :=
    fun m hm => Ideal.mem_span_pair.mp hm
  have hfin : Module.Finite S (Ideal.span {t, x}) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.toFinite _))
  have hfaith : FaithfulSMul S (Ideal.span {t, x}) := ⟨fun {r₁ r₂} hr => by
    have := congrArg Subtype.val (hr ⟨x, hxI⟩)
    simp only [SetLike.val_smul, smul_eq_mul] at this
    have h0 : x * (r₁ - r₂) = 0 := by rw [mul_sub, mul_comm x, mul_comm x, this, sub_self]
    exact sub_eq_zero.mp (hx _ h0)⟩
  obtain ⟨n, f, hf⟩ := h _ hfin hfaith
  obtain ⟨v, hv⟩ := hf 1
  have hmem : f v ∈ Ideal.span {t, x} := by
    rw [← Finset.univ_sum_single v, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    have := map_mem t x ht hann _ htI hxI hI
      (f ∘ₗ LinearMap.single S (fun _ : Fin n => (Ideal.span {t, x} : Ideal S)) i) (v i)
    rwa [LinearMap.comp_apply, LinearMap.coe_single] at this
  rw [hv] at hmem
  obtain ⟨a, b, hab⟩ := hI 1 hmem
  exact hone a b hab

/-! ### Polynomial and power series rings -/

section Coeff

variable {R : Type u} [CommRing R] (ε : R)

theorem not_P_79_polynomial (hε : ε * ε = 0) (hann : ∀ s, ε * s = 0 → ∃ r, s = ε * r)
    (hone : ∀ a, a * ε ≠ 1) : ¬ P_79.left (Polynomial R) := by
  refine not_P_79 (Polynomial.C ε) Polynomial.X (by rw [← map_mul, hε, map_zero]) ?_ ?_ ?_
  · intro s hs
    have hd : Polynomial.C ε ∣ s := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      have := congrArg (fun p => p.coeff i) hs
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_zero] at this
      obtain ⟨r, hr⟩ := hann _ this
      exact ⟨r, hr⟩
    obtain ⟨r, hr⟩ := hd
    exact ⟨r, hr⟩
  · intro s hs
    ext i
    have := congrArg (fun p => p.coeff (i + 1)) hs
    simpa [Polynomial.coeff_X_mul] using this
  · intro a b h
    have := congrArg (fun p => p.coeff 0) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_zero,
      add_zero, AddMonoidAlgebra.coeff_one_zero] at this
    exact hone _ this

theorem not_P_79_powerSeries (hε : ε * ε = 0) (hann : ∀ s, ε * s = 0 → ∃ r, s = ε * r)
    (hone : ∀ a, a * ε ≠ 1) : ¬ P_79.left (PowerSeries R) := by
  refine not_P_79 (PowerSeries.C ε) PowerSeries.X (by rw [← map_mul, hε, map_zero]) ?_ ?_ ?_
  · intro s hs
    have hc : ∀ i, ε * PowerSeries.coeff i s = 0 := fun i => by
      have := congrArg (PowerSeries.coeff i) hs
      simpa [PowerSeries.coeff_C_mul] using this
    choose r hr using fun i => hann _ (hc i)
    refine ⟨PowerSeries.mk r, ?_⟩
    ext i
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← hr]
  · intro s hs
    ext i
    have := congrArg (PowerSeries.coeff (i + 1)) hs
    simpa [PowerSeries.coeff_succ_X_mul] using this
  · intro a b h
    have := congrArg PowerSeries.constantCoeff h
    simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      mul_zero, add_zero, map_one] at this
    exact hone _ this

end Coeff

/-! ### The witness `R_139 = T(ℤ/8, ℤ/8)` -/

theorem ε_139_mul_self : ε_139 * ε_139 = 0 := by decide

theorem ε_139_ann : ∀ s : R_139, ε_139 * s = 0 → ∃ r, s = ε_139 * r := by decide

theorem ε_139_not_unit : ∀ a : R_139, a * ε_139 ≠ 1 := by decide

theorem not_P_79_powerSeries_R_139 : ¬ P_79.left (PowerSeries R_139) :=
  not_P_79_powerSeries ε_139 ε_139_mul_self ε_139_ann ε_139_not_unit

end R_100188

/-- **R_100188**: the polynomial ring `R_139[X]`. -/
abbrev R_100188 : Type := Polynomial R_139

theorem not_P_79_left_R_100188 : ¬ P_79.left R_100188 :=
  R_100188.not_P_79_polynomial ε_139 R_100188.ε_139_mul_self R_100188.ε_139_ann
    R_100188.ε_139_not_unit

end DartLean
