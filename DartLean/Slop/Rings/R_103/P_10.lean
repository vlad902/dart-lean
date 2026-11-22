module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.Rings.R_103.Def
public import Mathlib.Algebra.Group.WithOne.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

namespace DartLean

/-! # `RING_000103` (Hochster's ring `ℚ[M]`) is reduced

DART records `PROP_000010` ("reduced") as `true` for `RING_000103` with `reason_left: null`,
i.e. directly input from `CITE_000233` (F. Rohrer, *Irreducibility and integrity of schemes*,
Expositiones Mathematicae 33 (2015), Item 1.11 p. 5).

`M = M_103 = WithOne L` is **not** cancellative, so none of Mathlib's `MonoidAlgebra`
no-zero-divisor / reducedness instances apply (indeed `R_103` is not a domain, see
`R_103_not_isDomain`).  The argument below is bespoke.

## The argument

Recall `L = ℚ × ℕ^{>0}` with `(x,m)·(y,n) = (min x y, sum of the lengths achieving the min)`.
For each level `w : ℚ` define a map of *multiplicative* monoids

  `Φ_w : M → ℚ[X]`,  `1 ↦ 1`,  `(x,m) ↦ X^m` if `x = w`,  `↦ 1` if `x > w`,  `↦ 0` if `x < w`.

This is multiplicative: with `a = x`, `b = y`,

* `a = b = w`: `(w, m+n) ↦ X^{m+n} = X^m·X^n`;
* `a = w < b`: the product is `(w,m) ↦ X^m = X^m · 1`;
* `a, b > w`: the product has level `> w`, so `1 = 1·1`;
* if either level is `< w` the product has level `< w`, and both sides are `0`.

`Φ_w` extends to a `ℚ`-algebra map `Ψ_w : ℚ[M] → ℚ[X]` (`MonoidAlgebra.lift`).  Since `ℚ[X]` is a
domain, `Ψ_w` kills no non-nilpotent information; it therefore suffices to show that for every
`f ≠ 0` there is a `w` with `Ψ_w f ≠ 0`.

Given `f ≠ 0`, let `w` be the *minimal* level occurring in the support of `f` (if the support is
just `{1}`, take any `w`; then `Ψ_w f` is the nonzero constant `f₁`).  Pick `p₀` in the support
with `p₀.val = w`, and look at the coefficient of `X^{p₀.len}` in `Ψ_w f`.  The support elements
of level `> w` and the element `1` contribute only to degree `0`, elements of level `< w` do not
occur, and an element `p` of level exactly `w` contributes `1` in degree `p.len` — and `p` is
determined by `(p.val, p.len) = (w, p₀.len)`.  So that coefficient is exactly `f p₀ ≠ 0`.

Hence `Ψ_w f ≠ 0`.  Nilpotents of `ℚ[M]` map to nilpotents of the domain `ℚ[X]`, so they are
killed by every `Ψ_w`, and therefore are `0`. -/

namespace R_103.Reduced

open Polynomial

/-- The level-`w` weight of `p ∈ L`: `X^{p.len}` at level exactly `w`, `1` above `w`, `0`
below `w`. -/
noncomputable def wt (w : ℚ) (p : L_103) : ℚ[X] :=
  if p.val = w then X ^ (p.len : ℕ) else if w < p.val then 1 else 0

theorem wt_eq {w : ℚ} {p : L_103} (h : p.val = w) : wt w p = X ^ (p.len : ℕ) := by
  simp [wt, h]

theorem wt_gt {w : ℚ} {p : L_103} (h : w < p.val) : wt w p = 1 := by
  simp [wt, h.ne', h]

theorem wt_lt {w : ℚ} {p : L_103} (h : p.val < w) : wt w p = 0 := by
  simp [wt, h.ne, asymm h]

theorem wt_mul (w : ℚ) (p q : L_103) : wt w (p * q) = wt w p * wt w q := by
  rcases lt_trichotomy p.val q.val with h1 | h1 | h1
  · have hpq : p * q = p := by simp [L_103.mul_def, h1]
    rw [hpq]
    rcases lt_trichotomy p.val w with h2 | h2 | h2
    · rw [wt_lt h2, zero_mul]
    · rw [wt_gt (show w < q.val by rw [← h2]; exact h1), mul_one]
    · rw [wt_gt h2, wt_gt (h2.trans h1), one_mul]
  · have hpq : p * q = ⟨p.val, p.len + q.len⟩ := by
      simp [L_103.mul_def, h1]
    have hq : q.val = p.val := h1.symm
    rcases lt_trichotomy p.val w with h2 | h2 | h2
    · rw [hpq, wt_lt (show (⟨p.val, p.len + q.len⟩ : L_103).val < w from h2), wt_lt h2, zero_mul]
    · rw [hpq, wt_eq (show (⟨p.val, p.len + q.len⟩ : L_103).val = w from h2), wt_eq h2,
        wt_eq (hq.trans h2), PNat.add_coe, pow_add]
    · rw [hpq, wt_gt (show w < (⟨p.val, p.len + q.len⟩ : L_103).val from h2), wt_gt h2,
        wt_gt (hq ▸ h2), one_mul]
  · have hpq : p * q = q := by
      simp [L_103.mul_def, asymm h1, h1]
    rw [hpq]
    rcases lt_trichotomy q.val w with h2 | h2 | h2
    · rw [wt_lt h2, mul_zero]
    · rw [wt_gt (show w < p.val by rw [← h2]; exact h1), one_mul]
    · rw [wt_gt h2, wt_gt (h2.trans h1), one_mul]

/-- The level-`w` weight as a multiplicative map on the semigroup `L`. -/
noncomputable def wtHom (w : ℚ) : L_103 →ₙ* ℚ[X] where
  toFun := wt w
  map_mul' := wt_mul w

/-- `Φ_w : M → ℚ[X]`, the extension of `wtHom` to the monoid `M = WithOne L`. -/
noncomputable def Phi (w : ℚ) : M_103 →* ℚ[X] := WithOne.lift (wtHom w)

@[simp] theorem Phi_coe (w : ℚ) (p : L_103) : Phi w (p : M_103) = wt w p := rfl

@[simp] theorem Phi_one (w : ℚ) : Phi w (1 : M_103) = 1 := map_one _

/-- `Ψ_w : ℚ[M] →ₐ[ℚ] ℚ[X]`. -/
noncomputable def Psi (w : ℚ) : MonoidAlgebra ℚ M_103 →ₐ[ℚ] ℚ[X] :=
  MonoidAlgebra.lift ℚ ℚ[X] M_103 (Phi w)

theorem coeff_Psi (w : ℚ) (f : MonoidAlgebra ℚ M_103) (d : ℕ) :
    (Psi w f).coeff d = ∑ g ∈ f.coeff.support, f.coeff g * (Phi w g).coeff d := by
  rw [Psi, MonoidAlgebra.lift_apply, Finsupp.sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun g _ => by rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

theorem eq_one_or_coe (g : M_103) : g = 1 ∨ ∃ p : L_103, g = (p : M_103) :=
  WithOne.cases_on g (Or.inl rfl) fun p => Or.inr ⟨p, rfl⟩

/-- The core of the argument: every nonzero `f : ℚ[M]` survives some `Ψ_w`. -/
theorem exists_Psi_ne_zero {f : MonoidAlgebra ℚ M_103} (hf : f ≠ 0) : ∃ w : ℚ, Psi w f ≠ 0 := by
  classical
  have hSne : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hf (by ext g; rw [h]; simp)
  -- the elements of the support that lie in `L` (i.e. are not the adjoined `1`)
  set T : Finset L_103 :=
    f.coeff.support.preimage (fun p : L_103 => (p : M_103))
      (Function.Injective.injOn WithOne.coe_injective) with hT
  have hmemT : ∀ p : L_103, p ∈ T ↔ (p : M_103) ∈ f.coeff.support := by
    intro p; rw [hT, Finset.mem_preimage]
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · -- the support is `{1}`, so `Ψ_w f` is a nonzero constant
    have hone : ∀ g ∈ f.coeff.support, g = (1 : M_103) := by
      intro g hg
      rcases eq_one_or_coe g with h | ⟨p, rfl⟩
      · exact h
      · exact absurd ((hmemT p).mpr hg) (by rw [hTe]; exact Finset.notMem_empty p)
    obtain ⟨g₀, hg₀⟩ := hSne
    have h1mem : (1 : M_103) ∈ f.coeff.support := hone g₀ hg₀ ▸ hg₀
    refine ⟨0, fun hzero => ?_⟩
    have hc : (Psi 0 f).coeff 0 = f.coeff 1 := by
      rw [coeff_Psi]
      refine (Finset.sum_eq_single_of_mem (1 : M_103) h1mem ?_).trans ?_
      · intro g hg hne; exact absurd (hone g hg) hne
      · simp
    rw [hzero, Polynomial.coeff_zero] at hc
    exact (Finsupp.mem_support_iff.mp h1mem) hc.symm
  · obtain ⟨p₀, hp₀T, hmin⟩ := T.exists_min_image L_103.val hTne
    have hp₀ : (p₀ : M_103) ∈ f.coeff.support := (hmemT p₀).mp hp₀T
    have hd0 : (p₀.len : ℕ) ≠ 0 := p₀.len.ne_zero
    refine ⟨p₀.val, fun hzero => ?_⟩
    have hc : (Psi p₀.val f).coeff (p₀.len : ℕ) = f.coeff (p₀ : M_103) := by
      rw [coeff_Psi]
      refine (Finset.sum_eq_single_of_mem (p₀ : M_103) hp₀ ?_).trans ?_
      · intro g hg hne
        suffices h : (Phi p₀.val g).coeff (p₀.len : ℕ) = 0 by rw [h, mul_zero]
        rcases eq_one_or_coe g with rfl | ⟨p, rfl⟩
        · simp [Polynomial.coeff_one, hd0]
        · have hle : p₀.val ≤ p.val := hmin p ((hmemT p).mpr hg)
          rw [Phi_coe]
          rcases eq_or_lt_of_le hle with heq | hlt
          · have hlen : (p₀.len : ℕ) ≠ (p.len : ℕ) := by
              intro hlen
              exact hne (WithOne.coe_inj.mpr
                (L_103.ext' heq.symm (PNat.coe_injective hlen.symm)))
            rw [wt_eq heq.symm, Polynomial.coeff_X_pow]; simp [hlen]
          · rw [wt_gt hlt]; simp [Polynomial.coeff_one, hd0]
      · rw [Phi_coe, wt_eq (rfl : p₀.val = p₀.val), Polynomial.coeff_X_pow]; simp
    rw [hzero, Polynomial.coeff_zero] at hc
    exact (Finsupp.mem_support_iff.mp hp₀) hc.symm

theorem isReduced : IsReduced (MonoidAlgebra ℚ M_103) := by
  refine ⟨fun x hx => ?_⟩
  by_contra hne
  obtain ⟨w, hw⟩ := exists_Psi_ne_zero hne
  exact hw (IsReduced.eq_zero _ (hx.map (Psi w).toRingHom))

end R_103.Reduced

/-- `RING_000103` (Hochster's ring `ℚ[M]`) is **reduced**, matching DART's `PROP_000010` row
(recorded with `reason: null`, i.e. directly input from `CITE_000233`).

See `R_103.Reduced` above for the argument: `M` is not cancellative, so this needs the explicit
family of "level" algebra maps `Ψ_w : ℚ[M] → ℚ[X]` which jointly separate `0`. -/
@[dart_ring_property]
theorem P_10_R_103 : P_10 R_103 := by
  dsimp [P_10]
  unfold R_103
  exact R_103.Reduced.isReduced

end DartLean
