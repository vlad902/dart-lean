module

public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.Rings.R_131.Spec

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_131

open R_131

/-! # `RING_000131` has stable range 1 (`PROP_000027`)

`R_131 = T_S` with `T = ℚ[xᵢ², xᵢ³]` and `S = {f ∈ T : xᵢ ∤ f for all i}`.  Every `f/s` with
`f ∈ S` is a unit.  Given `x a + b = 1` with `a = f/s`, `b = g/t`, pick a variable `x_N` occurring
in neither `f` nor `g`, and put `y = x_N² t / s`, so `a + y b = (f + x_N² g)/s`.  If `xᵢ` divided
`f + x_N² g` then (the monomials of `f` and of `x_N² g` being disjoint) `xᵢ` divides every monomial
of `f` and of `x_N² g`: for `i = N` this forces `f = 0` (handled separately: then `b = 1`), and
for `i ≠ N` it gives `xᵢ ∣ f` and `xᵢ ∣ g`, contradicting comaximality of `a` and `b`. -/

/-- If neither `f` nor `g` involves `x_N` and `xᵢ ∣ f + x_N² g`, then `xᵢ` divides every monomial
of `f`, and every monomial of `x_N² g`. -/
theorem dvd_split {f g : MvPolynomial ℕ ℚ} {N i : ℕ} (hf : ∀ m ∈ f.support, m N = 0)
    (h : (X i : MvPolynomial ℕ ℚ) ∣ f + X N ^ 2 * g) :
    (∀ m ∈ f.support, 1 ≤ m i) ∧ (∀ m ∈ g.support, 1 ≤ (m + Finsupp.single N 2 : ℕ →₀ ℕ) i) := by
  rw [X_dvd_iff_support] at h
  rw [X_pow_eq_monomial] at h
  refine ⟨fun m hm => h m ?_, fun m hm => h _ ?_⟩
  · have h1 : (monomial (Finsupp.single N 2) (1 : ℚ) * g).coeff m = 0 := by
      rw [coeff_monomial_mul']
      simp [Finsupp.single_le_iff, hf m hm]
    rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, add_zero]
    exact mem_support_iff.mp hm
  · have h1 : (monomial (Finsupp.single N 2) (1 : ℚ) * g).coeff (m + Finsupp.single N 2) =
        g.coeff m := by
      rw [coeff_monomial_mul']
      simp
    have h0 : f.coeff (m + Finsupp.single N 2) = 0 := by
      by_contra hne
      have := hf _ (mem_support_iff.mpr hne)
      simp at this
    rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h0, zero_add]
    exact mem_support_iff.mp hm

/-- Elements of `S` become units in `R_131`. -/
theorem isUnit_algebraMap {F : T131sub} (hF : F ∈ S_131) :
    IsUnit (algebraMap T131sub (Localization S_131) F) :=
  IsLocalization.map_units (Localization S_131) (⟨F, hF⟩ : S_131)

/-- `x_N ∉ f` for `N` past every variable of `f`. -/
theorem coeff_N_eq_zero {f : MvPolynomial ℕ ℚ} {N : ℕ} (hN : ∀ j ∈ f.vars, j < N) :
    ∀ m ∈ f.support, m N = 0 := by
  intro m hm
  by_contra hne
  have : N ∈ f.vars := (mem_vars_iff_mem_support N).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩
  exact lt_irrefl _ (hN N this)

theorem stableRange1 (a b x : Localization S_131) (hx : x * a + b = 1) :
    ∃ y : Localization S_131, IsUnit (a + y * b) := by
  obtain ⟨f, s, rfl⟩ := IsLocalization.exists_mk'_eq S_131 a
  obtain ⟨g, t, rfl⟩ := IsLocalization.exists_mk'_eq S_131 b
  obtain ⟨h, u, rfl⟩ := IsLocalization.exists_mk'_eq S_131 x
  by_cases hf0 : f = 0
  · subst hf0
    rw [IsLocalization.mk'_zero, mul_zero, zero_add] at hx
    exact ⟨1, by rw [IsLocalization.mk'_zero, hx, zero_add, one_mul]; exact isUnit_one⟩
  -- a variable occurring in neither `f` nor `g`
  set N := ((f : MvPolynomial ℕ ℚ).vars ∪ (g : MvPolynomial ℕ ℚ).vars).sup id + 1 with hNdef
  have hN : ∀ p : MvPolynomial ℕ ℚ, p.vars ⊆ (f : MvPolynomial ℕ ℚ).vars ∪
      (g : MvPolynomial ℕ ℚ).vars → ∀ j ∈ p.vars, j < N := by
    intro p hp j hj
    have := Finset.le_sup (f := id) (hp hj)
    simp only [id] at this
    omega
  have hfN := coeff_N_eq_zero (hN _ Finset.subset_union_left)
  have hgN := coeff_N_eq_zero (hN _ Finset.subset_union_right)
  set F : T131sub := f + Xsq N * g with hF
  have hFcoe : (F : MvPolynomial ℕ ℚ) = (f : MvPolynomial ℕ ℚ) + X N ^ 2 * (g : MvPolynomial ℕ ℚ) := by
    simp [hF]
  -- comaximality: no `xᵢ` divides both `f` and `g`
  have hcomax : ∀ i, ¬ ((X i : MvPolynomial ℕ ℚ) ∣ f ∧ (X i : MvPolynomial ℕ ℚ) ∣ g) := by
    rintro i ⟨hfi, hgi⟩
    have e1 := IsLocalization.mk'_spec (Localization S_131) h u
    have e2 := IsLocalization.mk'_spec (Localization S_131) f s
    have e3 := IsLocalization.mk'_spec (Localization S_131) g t
    have key : algebraMap T131sub (Localization S_131) (h * f * t + g * u * s) =
        algebraMap T131sub (Localization S_131) (u * s * t) := by
      calc algebraMap T131sub (Localization S_131) (h * f * t + g * u * s)
          = (IsLocalization.mk' (Localization S_131) h u * algebraMap T131sub (Localization S_131) u) *
              (IsLocalization.mk' (Localization S_131) f s * algebraMap T131sub (Localization S_131) s) * algebraMap T131sub (Localization S_131) t +
            (IsLocalization.mk' (Localization S_131) g t * algebraMap T131sub (Localization S_131) t) * algebraMap T131sub (Localization S_131) u *
              algebraMap T131sub (Localization S_131) s := by
            rw [e1, e2, e3]; simp only [map_add, map_mul]
        _ = (IsLocalization.mk' (Localization S_131) h u * IsLocalization.mk' (Localization S_131) f s + IsLocalization.mk' (Localization S_131) g t) *
              (algebraMap T131sub (Localization S_131) u * algebraMap T131sub (Localization S_131) s * algebraMap T131sub (Localization S_131) t) := by
            ring
        _ = algebraMap T131sub (Localization S_131) (u * s * t) := by rw [hx, one_mul]; simp only [map_mul]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S_131 (Localization S_131)).mp key
    have hmem : (c : T131sub) * (u * s * t) ∈ S_131 :=
      S_131.mul_mem c.property (S_131.mul_mem (S_131.mul_mem u.property s.property) t.property)
    apply (mem_S_131.mp hmem) i
    rw [← hc]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add]
    exact Dvd.dvd.mul_left (dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_left hfi _) _)
      (Dvd.dvd.mul_right (Dvd.dvd.mul_right hgi _) _)) _
  have hFS : F ∈ S_131 := by
    rw [mem_S_131]
    intro i hdiv
    rw [hFcoe] at hdiv
    obtain ⟨h1, h2⟩ := dvd_split hfN hdiv
    by_cases hiN : i = N
    · subst hiN
      have hne : (f : MvPolynomial ℕ ℚ) ≠ 0 := fun h0 => hf0 (Subtype.ext h0)
      obtain ⟨m, hm⟩ := Finset.ne_empty_iff_nonempty.mp
        (fun hc => hne (MvPolynomial.support_eq_empty.mp hc))
      have := h1 m hm
      rw [hfN m hm] at this
      omega
    · refine hcomax i ⟨X_dvd_iff_support.mpr h1, X_dvd_iff_support.mpr fun m hm => ?_⟩
      have := h2 m hm
      rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hiN, add_zero] at this
  refine ⟨IsLocalization.mk' (Localization S_131) (Xsq N * t) s, ?_⟩
  have hs := IsLocalization.map_units (Localization S_131) s
  refine isUnit_of_mul_isUnit_left (y := algebraMap T131sub (Localization S_131) s) ?_
  have e2 := IsLocalization.mk'_spec (Localization S_131) f s
  have e3 := IsLocalization.mk'_spec (Localization S_131) g t
  have e4 := IsLocalization.mk'_spec (Localization S_131) (Xsq N * t) s
  have : (IsLocalization.mk' (Localization S_131) f s + IsLocalization.mk' (Localization S_131) (Xsq N * t) s *
      IsLocalization.mk' (Localization S_131) g t) * algebraMap T131sub (Localization S_131) s = algebraMap T131sub (Localization S_131) F := by
    calc _ = IsLocalization.mk' (Localization S_131) f s * algebraMap T131sub (Localization S_131) s +
          (IsLocalization.mk' (Localization S_131) (Xsq N * t) s * algebraMap T131sub (Localization S_131) s) *
            IsLocalization.mk' (Localization S_131) g t := by ring
      _ = algebraMap T131sub (Localization S_131) f + algebraMap T131sub (Localization S_131) (Xsq N) *
            (IsLocalization.mk' (Localization S_131) g t * algebraMap T131sub (Localization S_131) t) := by
          rw [e2, e4, map_mul]; ring
      _ = algebraMap T131sub (Localization S_131) F := by rw [e3, hF, map_add, map_mul]
  rw [this]
  exact isUnit_algebraMap hFS

end R_131

/-- **`RING_000131` has stable range 1** (`PROP_000027`), by fresh-variable avoidance. -/
@[dart_ring_property]
theorem P_27_R_131 : P_27 R_131 := fun a b x hx => R_131.stableRange1 a b x hx

end DartLean
