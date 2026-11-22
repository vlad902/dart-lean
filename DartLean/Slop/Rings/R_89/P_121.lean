module

public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.Slop.CommutativeAlgebra.GorensteinHypersurface
public import DartLean.Slop.Rings.R_89.Def
public import Mathlib.RingTheory.RegularLocalRing.Polynomial

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000089` is Gorenstein (`PROP_000121`)

`R_89 = ℚ[t², t³] ≅ ℚ[x][y] ⧸ (y² - x³)`, a regular domain modulo a nonzero element, hence
Gorenstein (`isGorensteinRing_quotient_of_isRegularRing`, Bruns–Herzog 3.1.19(b)/3.1.20).

The presentation: `φ : ℚ[x][y] → ℚ[t]`, `x ↦ t²`, `y ↦ t³` has range `ℚ[t², t³] = R_89` and
kernel `(y² - x³)`: reducing `F ∈ ker φ` modulo the monic `y² - x³` leaves `A(x) + B(x) y` with
`A(t²) + t³ B(t²) = 0`, and comparing even and odd coefficients gives `A = B = 0`. -/

namespace R_89

/-- The ambient regular ring `ℚ[x][y]`. -/
abbrev S : Type := Polynomial (Polynomial ℚ)

/-- `φ : x ↦ t², y ↦ t³`. -/
noncomputable def φ : S →ₐ[ℚ] ℚ[X] := aevalTower (expand ℚ 2) (X ^ 3)

/-- The relation `y² - x³`. -/
noncomputable def f : S := X ^ 2 - C (X ^ 3)

theorem f_monic : f.Monic := by
  unfold f
  exact monic_X_pow_sub_C _ two_ne_zero

theorem f_ne_zero : f ≠ 0 := f_monic.ne_zero

theorem φ_f : φ f = 0 := by
  simp [φ, f, aevalTower_X, aevalTower_C, ← pow_mul]

theorem φ_mem (s : S) : φ s ∈ R_89 := by
  induction s using Polynomial.induction_on with
  | C a =>
    rw [φ, aevalTower_C, mem_R_89, coeff_expand two_pos]
    simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, φ, aevalTower_C, aevalTower_X]
    refine mul_mem ?_ (pow_mem (X_pow_mem_R_89 (by omega)) _)
    rw [mem_R_89, coeff_expand two_pos]
    simp

theorem range_φ : φ.range = R_89 := by
  refine le_antisymm (fun g ⟨s, hs⟩ => hs ▸ φ_mem s) ?_
  rw [R_89_eq_adjoin, Algebra.adjoin_le_iff]
  rintro g (rfl | rfl)
  · exact ⟨C X, by simp [φ, aevalTower_C]⟩
  · exact ⟨X, by simp [φ, aevalTower_X]⟩

theorem coeff_even_X3 (p : ℚ[X]) (n : ℕ) : (expand ℚ 2 p * X ^ 3).coeff (2 * n) = 0 := by
  rw [coeff_mul_X_pow', coeff_expand two_pos]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

theorem coeff_odd_X3 (p : ℚ[X]) (n : ℕ) :
    (expand ℚ 2 p * X ^ 3).coeff (2 * n + 3) = p.coeff n := by
  rw [coeff_mul_X_pow']
  split_ifs with h
  · rw [Nat.add_sub_cancel, coeff_expand_mul' two_pos]
  · omega

theorem coeff_odd_expand (p : ℚ[X]) (n : ℕ) : (expand ℚ 2 p).coeff (2 * n + 3) = 0 := by
  rw [coeff_expand two_pos]
  split_ifs with h
  · omega
  · rfl

theorem ker_φ : RingHom.ker (φ : S →+* ℚ[X]) = Ideal.span {f} := by
  refine le_antisymm (fun F hF => ?_) ?_
  · have hF' : φ F = 0 := hF
    rw [Ideal.mem_span_singleton]
    set r := F %ₘ f with hr
    have hdeg : r.natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt F f_monic (by
        intro h; have := congrArg natDegree h; unfold f at this
        rw [natDegree_X_pow_sub_C] at this; simp at this)
      have hf2 : f.natDegree = 2 := by unfold f; exact natDegree_X_pow_sub_C _
      rw [← hr] at this
      omega
    have hφr : φ r = 0 := by
      have h := modByMonic_add_div F f
      have : φ F = φ r + φ f * φ (F /ₘ f) := by
        conv_lhs => rw [← h]
        rw [map_add, map_mul]
      rw [hF', φ_f, zero_mul, add_zero] at this
      exact this.symm
    rw [eq_X_add_C_of_natDegree_le_one hdeg] at hφr
    simp only [map_add, map_mul, φ, aevalTower_C, aevalTower_X] at hφr
    have h0 : r.coeff 0 = 0 := by
      ext n
      have := congrArg (·.coeff (2 * n)) hφr
      simp only [coeff_add, coeff_zero, coeff_even_X3, coeff_expand_mul' two_pos, zero_add]
        at this
      simpa using this
    have h1 : r.coeff 1 = 0 := by
      ext n
      have := congrArg (·.coeff (2 * n + 3)) hφr
      simp only [coeff_add, coeff_zero, coeff_odd_X3, coeff_odd_expand, add_zero] at this
      simpa using this
    have hr0 : r = 0 := by
      rw [eq_X_add_C_of_natDegree_le_one hdeg, h0, h1]
      simp
    have h := modByMonic_add_div F f
    rw [← hr, hr0, zero_add] at h
    exact ⟨_, h.symm⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact φ_f

/-- `ℚ[x][y] ⧸ (y² - x³) ≃ R_89`. -/
noncomputable def quotEquiv : S ⧸ Ideal.span {f} ≃+* R_89 :=
  (Ideal.quotEquivOfEq ker_φ.symm).trans
    ((Ideal.quotientKerEquivRange φ).toRingEquiv.trans
      (Subalgebra.equivOfEq _ _ range_φ).toRingEquiv)

end R_89

/-- **`RING_000089` is Gorenstein** (`PROP_000121`). -/
@[dart_ring_property]
theorem P_121_R_89 : P_121 R_89 := by
  have : IsGorensteinRing (R_89.S ⧸ Ideal.span {R_89.f}) :=
    isGorensteinRing_quotient_of_isRegularRing R_89.f_ne_zero
  have hG : IsGorensteinRing R_89 := isGorensteinRing_of_ringEquiv (R_89.S ⧸ Ideal.span {R_89.f}) R_89.quotEquiv
  exact ⟨⟨⟨mul_comm⟩⟩, inferInstance, hG⟩

end DartLean
