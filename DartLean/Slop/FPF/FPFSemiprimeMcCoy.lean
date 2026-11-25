module

public import DartLean.Slop.FPF.FPFSemiprimeOre
public import DartLean.Slop.RingTheorems.T_100216

@[expose] public section

universe u

namespace DartLean

/-! # Semiprime McCoy FPF rings are reduced

If `B` is semiprime and left FPF, then `Q = Qˡ_max(B)` is von Neumann regular and every element
of `Q` is a right fraction `c t⁻¹` with `t ∈ B` a unit of `Q` (Burgess 1984, Thm 1.3, in the form
`FPFSemiprimeOre.exists_isRightDenom_mul_eq_one`).  McCoy (either side) passes from `B` to such a
ring of right fractions (clear the denominators of `f`, then of `t⁻¹ g`), and a regular McCoy
ring is reduced (`T_100216`).  Hence `B ⊆ Q` is reduced.
-/

namespace FPFSemiprimeMcCoy

open Polynomial

section Transfer

variable {B Q : Type*} [Ring B] [Ring Q] (ι : B →+* Q) (hι : Function.Injective ι)
  (hden : ∀ q : Q, ∃ (t : B) (w : Qˣ), (w : Q) = ι t ∧ ∃ c : B, q * ι t = ι c)
include hden

/-- Clearing denominators of `p * C x`, uniformly in `x`. -/
theorem exists_poly_denom_aux (p : Q[X]) : ∀ x : Q,
    ∃ (t : B) (w : Qˣ), (w : Q) = ι t ∧ ∃ p' : B[X], p * C x * C (ι t) = p'.map ι := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x
    obtain ⟨t₁, w₁, hw₁, p₁, hp₁⟩ := hp x
    obtain ⟨t₂, w₂, hw₂, q₂, hq₂⟩ := hq (x * ι t₁)
    refine ⟨t₁ * t₂, w₁ * w₂, by rw [Units.val_mul, hw₁, hw₂, map_mul], p₁ * C t₂ + q₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, ← hp₁, ← hq₂, map_C, map_mul, C_mul, C_mul]
    simp only [add_mul, mul_assoc]
  | monomial n a =>
    intro x
    obtain ⟨t, w, hw, c, hc⟩ := hden (a * x)
    exact ⟨t, w, hw, monomial n c, by
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, Polynomial.map_mul,
        Polynomial.map_pow, map_X, map_C, ← hc, C_mul, C_mul]
      simp only [mul_assoc, X_pow_mul]⟩

/-- Every polynomial over `Q` has a common right denominator that is a unit of `Q`. -/
theorem exists_poly_denom (p : Q[X]) :
    ∃ (t : B) (w : Qˣ), (w : Q) = ι t ∧ ∃ p' : B[X], p * C (ι t) = p'.map ι := by
  obtain ⟨t, w, hw, p', h⟩ := exists_poly_denom_aux ι hden p 1
  exact ⟨t, w, hw, p', by rwa [C_1, mul_one] at h⟩

omit hden in
theorem mul_C_unit_ne_zero {p : Q[X]} (hp : p ≠ 0) (w : Qˣ) : p * C (w : Q) ≠ 0 := by
  intro h
  apply hp
  have := congrArg (· * C ((w⁻¹ : Qˣ) : Q)) h
  simpa [mul_assoc, ← C_mul] using this

include hι in
/-- The common clearing step: from `f g = 0` over `Q` produce `f₁ g₁ = 0` over `B`. -/
theorem exists_clear {f g : Q[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f * g = 0) :
    ∃ (u v : B) (wu wv : Qˣ) (f₁ g₁ : B[X]), (wu : Q) = ι u ∧ (wv : Q) = ι v ∧
      f * C (ι u) = f₁.map ι ∧ C ((wu⁻¹ : Qˣ) : Q) * g * C (ι v) = g₁.map ι ∧
      f₁ ≠ 0 ∧ g₁ ≠ 0 ∧ f₁ * g₁ = 0 := by
  obtain ⟨u, wu, hwu, f₁, hf₁⟩ := exists_poly_denom ι hden f
  obtain ⟨v, wv, hwv, g₁, hg₁⟩ := exists_poly_denom ι hden (C ((wu⁻¹ : Qˣ) : Q) * g)
  have hmapinj : Function.Injective (Polynomial.map ι) := Polynomial.map_injective ι hι
  refine ⟨u, v, wu, wv, f₁, g₁, hwu, hwv, hf₁, hg₁, ?_, ?_, ?_⟩
  · intro h; apply mul_C_unit_ne_zero hf wu; rw [hwu, hf₁, h, Polynomial.map_zero]
  · intro h
    have hg' : C ((wu⁻¹ : Qˣ) : Q) * g ≠ 0 := by
      intro h'
      apply hg
      have := congrArg (C (wu : Q) * ·) h'
      simpa [← mul_assoc, ← C_mul] using this
    apply mul_C_unit_ne_zero hg' wv
    rw [hwv, hg₁, h, Polynomial.map_zero]
  · apply hmapinj
    rw [Polynomial.map_mul, ← hf₁, ← hg₁, Polynomial.map_zero, ← hwu]
    calc f * C (wu : Q) * (C ((wu⁻¹ : Qˣ) : Q) * g * C (ι v))
        = f * (C ((wu : Q) * ((wu⁻¹ : Qˣ) : Q))) * g * C (ι v) := by
          simp only [C_mul, mul_assoc]
      _ = 0 := by simp [hfg]

include hι in
/-- Left McCoy passes to a ring of right fractions. -/
theorem leftMcCoy (h : P_156.left B) : P_156.left Q := by
  intro f g hf hg hfg
  obtain ⟨u, v, wu, wv, f₁, g₁, hwu, hwv, hf₁, hg₁, hf0, hg0, h0⟩ :=
    exists_clear ι hι hden hf hg hfg
  obtain ⟨r, hr, hrg⟩ := h f₁ g₁ hf0 hg0 h0
  refine ⟨ι r * ((wu⁻¹ : Qˣ) : Q), fun hc => hr (hι ?_), ?_⟩
  · have := congrArg (· * (wu : Q)) hc
    simpa [mul_assoc] using this
  · have h1 : C (ι r) * (C ((wu⁻¹ : Qˣ) : Q) * g * C (ι v)) = 0 := by
      rw [hg₁, ← map_C, ← Polynomial.map_mul, hrg, Polynomial.map_zero]
    have h2 := congrArg (· * C ((wv⁻¹ : Qˣ) : Q)) h1
    simp only [zero_mul] at h2
    rw [← h2, ← hwv, C_mul]
    simp only [mul_assoc, ← C_mul, Units.mul_inv, C_1, mul_one]
    rw [C_mul, mul_assoc]

include hι in
/-- Right McCoy (explicit form) passes to a ring of right fractions. -/
theorem rightMcCoy
    (h : ∀ f g : B[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : B, r ≠ 0 ∧ f * C r = 0) :
    ∀ f g : Q[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : Q, r ≠ 0 ∧ f * C r = 0 := by
  intro f g hf hg hfg
  obtain ⟨u, v, wu, wv, f₁, g₁, hwu, hwv, hf₁, hg₁, hf0, hg0, h0⟩ :=
    exists_clear ι hι hden hf hg hfg
  obtain ⟨r, hr, hfr⟩ := h f₁ g₁ hf0 hg0 h0
  refine ⟨ι u * ι r, fun hc => hr (hι ?_), ?_⟩
  · have := congrArg (((wu⁻¹ : Qˣ) : Q) * ·) hc
    rw [← hwu] at this
    simpa [← mul_assoc] using this
  · rw [C_mul, ← mul_assoc, hf₁, ← map_C, ← Polynomial.map_mul, hfr, Polynomial.map_zero]

end Transfer

/-- `P_156.right` (right McCoy), unfolded to its explicit form over `A` itself. -/
theorem P_156_right_iff {A : Type*} [Ring A] : P_156.right A ↔
    ∀ f g : A[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : A, r ≠ 0 ∧ f * C r = 0 := by
  set e := Polynomial.opRingEquiv A with he
  have hC : ∀ a : A, e (MulOpposite.op (C a)) = C (MulOpposite.op a) := fun a => by
    rw [he, Polynomial.opRingEquiv_op_C]
  constructor
  · intro h f g hf hg hfg
    have hF : e (MulOpposite.op g) ≠ 0 := fun hc => hg (by simpa using hc)
    have hG : e (MulOpposite.op f) ≠ 0 := fun hc => hf (by simpa using hc)
    have hFG : e (MulOpposite.op g) * e (MulOpposite.op f) = 0 := by
      rw [← map_mul, ← MulOpposite.op_mul, hfg, MulOpposite.op_zero, map_zero]
    obtain ⟨r, hr, hrG⟩ := h _ _ hF hG hFG
    refine ⟨r.unop, fun hc => hr (by simpa using congrArg MulOpposite.op hc), ?_⟩
    apply MulOpposite.op_injective
    apply e.injective
    rw [MulOpposite.op_mul, map_mul, hC, MulOpposite.op_unop, hrG, MulOpposite.op_zero, map_zero]
  · intro h F G hF hG hFG
    set g : A[X] := (e.symm F).unop with hg
    set f : A[X] := (e.symm G).unop with hf
    have hFe : F = e (MulOpposite.op g) := by simp [hg]
    have hGe : G = e (MulOpposite.op f) := by simp [hf]
    have hfg : f * g = 0 := by
      apply MulOpposite.op_injective
      rw [MulOpposite.op_mul, MulOpposite.op_zero]
      apply e.injective
      rw [map_mul, ← hFe, ← hGe, hFG, map_zero]
    have hf0 : f ≠ 0 := fun hc => hG (by rw [hGe, hc]; simp)
    have hg0 : g ≠ 0 := fun hc => hF (by rw [hFe, hc]; simp)
    obtain ⟨r, hr, hfr⟩ := h f g hf0 hg0 hfg
    refine ⟨MulOpposite.op r, fun hc => hr (MulOpposite.op_injective (by simpa using hc)), ?_⟩
    rw [hGe, ← hC, ← map_mul, ← MulOpposite.op_mul, hfr, MulOpposite.op_zero, map_zero]

section FPF

open MaxLeftQuotientRing FPFQuot

variable {B : Type u} [Ring B]

/-- Over a semiprime left FPF ring, `Qˡ_max(B)` is a ring of right fractions with unit
denominators (Burgess 1984, Thm 1.3). -/
theorem hden (hsp : P_11 B) (hfpf : P_79.{u}.left B) (q : MaxLeftQuotientRing B) :
    ∃ (t : B) (w : (MaxLeftQuotientRing B)ˣ), (w : MaxLeftQuotientRing B) = ofRing t ∧
      ∃ c : B, q * ofRing t = ofRing c := by
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  obtain ⟨t, ⟨c, hc⟩, v, hv⟩ := FPFSemiprimeOre.exists_isRightDenom_mul_eq_one hsp hfpf q
  have : IsDedekindFiniteMonoid (MaxLeftQuotientRing B) := FPFRegular.isDedekindFiniteMonoid
    (P_79_left_maxLeftQuotientRing hns hfpf) (isVonNeumannRegular hns) (injective hns)
  exact ⟨t, ⟨ofRing t, v, mul_eq_one_symm hv, hv⟩, rfl, c, hc⟩

theorem isReduced_of_ofRing {Q : Type*} [Ring Q] (ι : B →+* Q) (hι : Function.Injective ι)
    (h : IsReduced Q) : IsReduced B :=
  ⟨fun x ⟨n, hn⟩ => hι (by rw [map_zero]; exact (IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩))⟩

/-- **Semiprime ∧ left McCoy ∧ left FPF ⟹ reduced.** -/
theorem isReduced_of_P_156_left (hsp : P_11 B) (hfpf : P_79.{u}.left B) (h : P_156.left B) :
    IsReduced B := by
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  have hreg := isVonNeumannRegular hns
  refine isReduced_of_ofRing ofRing ofRing_injective
    (isReduced_of_P_72_left_of_P_156_left
      (KaschNonsingular.P_72_left_of_regular fun a => (hreg a).imp fun _ hb => hb.symm)
      (leftMcCoy ofRing ofRing_injective (hden hsp hfpf) h))

/-- **Semiprime ∧ right McCoy ∧ left FPF ⟹ reduced.** -/
theorem isReduced_of_P_156_right (hsp : P_11 B) (hfpf : P_79.{u}.left B) (h : P_156.right B) :
    IsReduced B := by
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  have hreg := isVonNeumannRegular hns
  refine isReduced_of_ofRing ofRing ofRing_injective ((T_100216_entry hreg).mpr ?_)
  exact P_156_right_iff.mpr
    (rightMcCoy ofRing ofRing_injective (hden hsp hfpf) (P_156_right_iff.mp h))

end FPF

end FPFSemiprimeMcCoy

end DartLean
