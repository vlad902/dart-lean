module

public import DartLean.Slop.OreExtension.SkewPolynomialDegree
public import DartLean.Slop.RingProperties.P_74.Def
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Field.Opposite

@[expose] public section

namespace DartLean

open Finset Multiplicative _root_.SkewPolynomial

/-! # `D[x; σ]` with `σ` injective but not onto: ideals and primitivity

For a division ring `D` and an injective, non-surjective endomorphism `σ` (Mathlib's
`SkewPolynomial` twist `X · a = σ(a) · X`), every nonzero two-sided ideal of `D[x; σ]` contains a
power `xᵈ` (`exists_X_pow_mem`; Lam, *A First Course in Noncommutative Rings*, (11.12), where the
ideals are shown to be exactly the `D[x;σ]·xᵈ`).

Proof: take `f` monic of minimal degree `d` in the ideal. Minimality makes `f·c = σᵈ(c)·f` for all
constants `c`, and `f·x - x·f = μ f` for a constant `μ`. If `j` is the lowest index with
`f_j ≠ 0`, the second identity gives `μ = 0` and `σ(f_j) = f_j`; if `j < d` the first then reads
`σ^{d-j}(c) = f_j c f_j⁻¹`, making `σ^{d-j}` (hence `σ`) surjective. So `j = d` and `f = xᵈ`.
-/

namespace SkewPolynomial

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

theorem coeff_mul_C (f : SkewPolynomial R) (c : R) (n : ℕ) :
    coeff (f * C c) n = coeff f n * (⇑(φ : R →+* R))^[n] c := by
  classical
  rw [DartLean.SkewPolynomial.coeff_mul, Finset.sum_eq_single (n, 0)]
  · rw [coeff_C_zero]
  · rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal] at hij
    rw [coeff_C, ite_eq_right, iterate_map_zero, mul_zero]
    rintro rfl
    exact hne (by simp only [Prod.mk.injEq, and_true]; omega)
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h

theorem coeff_mul_X_succ (f : SkewPolynomial R) (n : ℕ) :
    coeff (f * X) (n + 1) = coeff f n := by
  classical
  rw [DartLean.SkewPolynomial.coeff_mul, Finset.sum_eq_single (n, 1)]
  · rw [← monomial_one_one_eq_X, coeff_monomial, ite_eq_left rfl, iterate_map_one, mul_one]
  · rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal] at hij
    rw [← monomial_one_one_eq_X, coeff_monomial, ite_eq_right, iterate_map_zero, mul_zero]
    rintro rfl
    exact hne (by simp only [Prod.mk.injEq, and_true]; omega)
  · intro h; exact absurd ((Finset.mem_antidiagonal (a := (n, 1))).mpr rfl) h

theorem coeff_mul_X_zero (f : SkewPolynomial R) : coeff (f * X) 0 = 0 := by
  rw [← monomial_one_one_eq_X, ← C_mul_X_eq_monomial, C_1, one_mul]
  rw [DartLean.SkewPolynomial.coeff_mul]
  simp [← monomial_one_one_eq_X, coeff_monomial]

theorem coeff_X_mul_succ (f : SkewPolynomial R) (n : ℕ) :
    coeff (X * f) (n + 1) = (φ : R →+* R) (coeff f n) := by
  rw [← monomial_one_one_eq_X, add_comm, coeff_monomial_mul_add, one_mul]
  rfl

theorem coeff_X_mul_zero (f : SkewPolynomial R) : coeff (X * f) 0 = 0 := by
  rw [← monomial_one_one_eq_X, coeff_monomial_mul, ite_eq_right (by omega)]

theorem coeff_X_pow (d n : ℕ) : coeff (X ^ d : SkewPolynomial R) n = if n = d then 1 else 0 := by
  rw [← monomial_one_right_eq_X_pow, coeff_monomial]
  by_cases h : n = d
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

variable {D : Type*} [DivisionRing D] [MulSemiringAction (Multiplicative ℕ) D]

/-- **Every nonzero two-sided ideal of `D[x; σ]` contains a power of `x`** when `σ` is injective
and not surjective. The ideal is given as a predicate closed under subtraction and under left and
right multiplication. -/
theorem exists_X_pow_mem (hinj : Function.Injective (φ : D →+* D))
    (hns : ¬ Function.Surjective (φ : D →+* D)) (P : SkewPolynomial D → Prop)
    (hsub : ∀ f g, P f → P g → P (f - g)) (hl : ∀ a f, P f → P (a * f))
    (hr : ∀ f a, P f → P (f * a)) {f₀ : SkewPolynomial D} (hf₀ : f₀ ≠ 0) (hP₀ : P f₀) :
    ∃ d, P (X ^ d) := by
  classical
  have hS : ∃ d, ∃ g, g ≠ 0 ∧ P g ∧ natDegree g = d := ⟨_, f₀, hf₀, hP₀, rfl⟩
  set d := Nat.find hS with hd
  obtain ⟨g, hg0, hPg, hgd⟩ := Nat.find_spec hS
  rw [← hd] at hgd
  -- minimality
  have hmin : ∀ h : SkewPolynomial D, P h → (∀ n, d ≤ n → coeff h n = 0) → h = 0 := by
    intro h hPh hh
    by_contra hne
    have hlt : natDegree h < d := by
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · exact absurd (hh _ (le_refl _)) (by
          have := leadingCoeff_ne_zero hne
          rw [leadingCoeff] at this
          have hnd : natDegree h ≤ d := natDegree_le_iff.mpr fun m hm => hh m hm.le
          rw [h0] at hnd ⊢
          rwa [Nat.le_zero.mp hnd] at this)
      · by_contra hge
        exact leadingCoeff_ne_zero hne (hh _ (by omega))
    exact Nat.find_min hS hlt ⟨h, hne, hPh, rfl⟩
  -- the monic generator
  set f := C (leadingCoeff g)⁻¹ * g with hfdef
  have hPf : P f := hl _ _ hPg
  have hfc : ∀ n, coeff f n = (leadingCoeff g)⁻¹ * coeff g n := fun n => coeff_C_mul _ _ _
  have hfd : coeff f d = 1 := by
    rw [hfc, ← hgd]; exact inv_mul_cancel₀ (leadingCoeff_ne_zero hg0)
  have hfhi : ∀ n, d < n → coeff f n = 0 := fun n hn => by
    rw [hfc, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  clear_value f
  -- Step 1: `f · c = σᵈ(c) · f`
  have step1 : ∀ c : D, ∀ n, coeff f n * (⇑(φ : D →+* D))^[n] c
      = (⇑(φ : D →+* D))^[d] c * coeff f n := by
    intro c
    have h0 := hmin (f * C c - C ((⇑(φ : D →+* D))^[d] c) * f)
      (hsub _ _ (hr _ _ hPf) (hl _ _ hPf)) (fun n hn => by
        rw [coeff_sub, coeff_mul_C, coeff_C_mul]
        rcases hn.lt_or_eq with hlt | rfl
        · rw [hfhi n hlt, zero_mul, mul_zero, sub_zero]
        · rw [hfd, one_mul, mul_one, sub_self])
    intro n
    have := congrArg (coeff · n) h0
    simp only [coeff_sub, coeff_mul_C, coeff_C_mul, coeff_zero] at this
    exact sub_eq_zero.mp this
  -- Step 2: `f · x - x · f = μ f`
  set μ := coeff (f * X - X * f) d with hμ
  have step2 : ∀ n, coeff (f * X - X * f) n = μ * coeff f n := by
    have h0 := hmin (f * X - X * f - C μ * f)
      (hsub _ _ (hsub _ _ (hr _ _ hPf) (hl _ _ hPf)) (hl _ _ hPf)) (fun n hn => by
        rw [coeff_sub, coeff_C_mul]
        rcases hn.lt_or_eq with hlt | rfl
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [coeff_sub, coeff_mul_X_succ, coeff_X_mul_succ, hfhi _ hlt]
          rcases (show d ≤ m by omega).lt_or_eq with hm | rfl
          · rw [hfhi m hm, map_zero, sub_zero, mul_zero, sub_zero]
          · rw [hfd, map_one, sub_self, mul_zero, sub_zero]
        · rw [hfd, mul_one, sub_self])
    intro n
    have := congrArg (coeff · n) h0
    simp only [coeff_sub, coeff_C_mul, coeff_zero] at this
    rw [coeff_sub]
    exact sub_eq_zero.mp this
  -- the lowest nonzero coefficient
  have hJ : ∃ j, coeff f j ≠ 0 := ⟨d, by rw [hfd]; exact one_ne_zero⟩
  set j := Nat.find hJ with hj
  have hfj : coeff f j ≠ 0 := Nat.find_spec hJ
  have hlow : ∀ n < j, coeff f n = 0 := fun n hn => by
    have := Nat.find_min hJ hn
    push Not at this; exact this
  have hjd : j ≤ d := Nat.find_min' hJ (by rw [hfd]; exact one_ne_zero)
  have hμ0 : μ = 0 := by
    have hμj : μ * coeff f j = 0 := by
      rw [← step2]
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0, coeff_sub, coeff_mul_X_zero, coeff_X_mul_zero, sub_zero]
      · obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        rw [hm, coeff_sub, coeff_mul_X_succ, coeff_X_mul_succ, hlow m (by omega), map_zero,
          sub_zero]
    exact (mul_eq_zero.mp hμj).resolve_right hfj
  rcases hjd.lt_or_eq with hjlt | hjeq
  · exfalso
    -- `σ (f_j) = f_j`
    have hfix : (φ : D →+* D) (coeff f j) = coeff f j := by
      have h2 := step2 (j + 1)
      rw [coeff_sub, coeff_mul_X_succ, coeff_X_mul_succ, hμ0, zero_mul] at h2
      exact (sub_eq_zero.mp h2).symm
    have hfixit : ∀ m, (⇑(φ : D →+* D))^[m] (coeff f j) = coeff f j := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
    have hfixinv : ∀ m, (⇑(φ : D →+* D))^[m] (coeff f j)⁻¹ = (coeff f j)⁻¹ := by
      intro m
      have h1 : (⇑(φ : D →+* D))^[m] (coeff f j)⁻¹ * coeff f j = 1 := by
        have := iterate_map_mul (φ : D →+* D) m (coeff f j)⁻¹ (coeff f j)
        rw [inv_mul_cancel₀ hfj, iterate_map_one, hfixit] at this
        exact this.symm
      calc (⇑(φ : D →+* D))^[m] (coeff f j)⁻¹
          = (⇑(φ : D →+* D))^[m] (coeff f j)⁻¹ * coeff f j * (coeff f j)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hfj, mul_one]
        _ = (coeff f j)⁻¹ := by rw [h1, one_mul]
    apply hns
    obtain ⟨e, he⟩ : ∃ e, d = j + (e + 1) := ⟨d - j - 1, by omega⟩
    have hsurj : Function.Surjective (⇑(φ : D →+* D))^[e + 1] := by
      intro c'
      refine ⟨(coeff f j)⁻¹ * c' * coeff f j, ?_⟩
      apply (hinj.iterate j)
      rw [← Function.iterate_add_apply, ← he]
      have h1 := step1 ((coeff f j)⁻¹ * c' * coeff f j) j
      rw [iterate_map_mul, iterate_map_mul, hfixit, hfixinv, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ hfj, one_mul] at h1
      exact (mul_right_cancel₀ hfj h1).symm
    intro c
    obtain ⟨a, ha⟩ := hsurj c
    exact ⟨(⇑(φ : D →+* D))^[e] a, by rw [← Function.iterate_succ_apply' (⇑(φ : D →+* D)), ha]⟩
  · refine ⟨d, ?_⟩
    have : f = X ^ d := by
      refine SkewPolynomial.ext fun n => ?_
      rw [coeff_X_pow]
      rcases lt_trichotomy n d with h | rfl | h
      · rw [ite_eq_right h.ne, hlow n (by omega)]
      · rw [ite_eq_left rfl, hfd]
      · rw [ite_eq_right h.ne', hfhi n h]
    rw [← this]; exact hPf


/-! ### Faithful simple modules -/

/-- `D[x; σ] → End(D)`: constants act by left multiplication, `x` acts by `σ`. -/
noncomputable def leftRep : SkewPolynomial D →+* AddMonoid.End D :=
  SkewMonoidAlgebra.liftNCRingHom (Module.toAddMonoidEnd D D)
    (powersHom (AddMonoid.End D) (φ : D →+* D).toAddMonoidHom)
    (by
      intro x y
      ext v
      change (y • x) * ((⇑(φ : D →+* D))^[y.toAdd] v) = (⇑(φ : D →+* D))^[y.toAdd] (x * v)
      rw [iterate_map_mul, φ_iterate_apply, φ_iterate_apply]
      rfl)

theorem leftRep_monomial (n : ℕ) (r : D) (v : D) :
    leftRep (monomial n r) v = r * (⇑(φ : D →+* D))^[n] v := by
  have h : leftRep (monomial n r) = Module.toAddMonoidEnd D D r *
      powersHom (AddMonoid.End D) (φ : D →+* D).toAddMonoidHom (ofAdd n) := by
    change SkewMonoidAlgebra.liftNC _ _ (SkewMonoidAlgebra.single (ofAdd n) r) = _
    rw [SkewMonoidAlgebra.liftNC_single]
    rfl
  rw [h]
  rfl

/-- **`D[x; σ]` is left primitive** (σ injective, not onto): `D` with `x` acting by `σ` is a
faithful simple left module. Faithfulness: the annihilator is a two-sided ideal, so if nonzero it
contains some `xᵈ` (`exists_X_pow_mem`), but `xᵈ · 1 = σᵈ(1) = 1`. -/
theorem P_74_left_of_injective (hinj : Function.Injective (φ : D →+* D))
    (hns : ¬ Function.Surjective (φ : D →+* D)) : P_74.left (SkewPolynomial D) := by
  let _ : Module (SkewPolynomial D) D := Module.compHom D (leftRep (D := D))
  have hsmul : ∀ (p : SkewPolynomial D) (v : D), p • v = leftRep p v := fun _ _ => rfl
  refine ⟨D, inferInstance, inferInstance, ?_, ?_⟩
  · suffices h : IsSimpleOrder (Submodule (SkewPolynomial D) D) from ⟨⟩
    refine ⟨fun N => ?_⟩
    by_cases hN : N = ⊥
    · exact Or.inl hN
    right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    rw [eq_top_iff]
    intro w _
    have := N.smul_mem (C (w * v⁻¹)) hv
    rw [hsmul, ← monomial_zero_left, leftRep_monomial, Function.iterate_zero_apply,
      mul_assoc, inv_mul_cancel₀ hv0, mul_one] at this
    exact this
  · refine ⟨fun {r₁ r₂} h => ?_⟩
    rw [← sub_eq_zero]
    by_contra hne
    obtain ⟨d, hd⟩ := exists_X_pow_mem hinj hns (fun p => ∀ v : D, p • v = 0)
      (fun f g hf hg v => by rw [sub_smul, hf, hg, sub_zero])
      (fun a f hf v => by rw [mul_smul, hf, smul_zero])
      (fun f a hf v => by rw [mul_smul, hf])
      hne (fun v => by rw [sub_smul, h v, sub_self])
    have h1 := hd 1
    rw [hsmul, ← monomial_one_right_eq_X_pow, leftRep_monomial, iterate_map_one, one_mul] at h1
    exact one_ne_zero h1

/-- A type synonym for `D`, to carry the twisted right `D`-module structure `v · a = v σ(a)`. -/
def Tw (D : Type*) : Type _ := D

/-- **A shift operator.** For `σ` injective there is an additive `T : D → D` with
`T(v σ(a)) = T(v) a` and `T(1) = 1`: a left inverse, as right `D`-linear maps, of
`σ : D_D → D_{σ(D)}` (vector spaces over a division ring). -/
theorem exists_shift (hinj : Function.Injective (φ : D →+* D)) :
    ∃ T : D →+ D, (∀ v a : D, T (v * (φ : D →+* D) a) = T v * a) ∧ T 1 = 1 := by
  let _ : AddCommGroup (Tw D) := inferInstanceAs (AddCommGroup D)
  let _ : Module Dᵐᵒᵖ (Tw D) :=
    Module.compHom D (RingHom.op (φ : D →+* D) : Dᵐᵒᵖ →+* Dᵐᵒᵖ)
  let ι : D →ₗ[Dᵐᵒᵖ] Tw D :=
    { toFun := fun a => ((φ : D →+* D) a : D)
      map_add' := fun a b => map_add (φ : D →+* D) a b
      map_smul' := fun c a => by
        change (φ : D →+* D) (a * c.unop) = (φ : D →+* D) a * (φ : D →+* D) c.unop
        rw [map_mul] }
  have hker : LinearMap.ker ι = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨T', hT'⟩ := LinearMap.exists_leftInverse_of_injective ι hker
  have hT'ι : ∀ a, T' (ι a) = a := fun a => LinearMap.congr_fun hT' a
  refine ⟨{ toFun := fun v => T' v, map_zero' := T'.map_zero, map_add' := T'.map_add }, ?_, ?_⟩
  · intro v a
    exact T'.map_smul (MulOpposite.op a) v
  · have := hT'ι 1
    change T' ((φ : D →+* D) 1 : D) = 1 at this
    rw [map_one] at this
    exact this

/-- Right multiplication, as a ring hom `D →+* (End D)ᵐᵒᵖ`. -/
noncomputable def mulRightOp : D →+* (AddMonoid.End D)ᵐᵒᵖ where
  toFun c := MulOpposite.op (AddMonoidHom.mulRight c)
  map_one' := by
    apply MulOpposite.unop_injective
    ext v; exact mul_one v
  map_mul' a b := by
    apply MulOpposite.unop_injective
    ext v; exact (mul_assoc v a b).symm
  map_zero' := by
    apply MulOpposite.unop_injective
    ext v; exact mul_zero v
  map_add' a b := by
    apply MulOpposite.unop_injective
    ext v; exact mul_add v a b

/-- `D[x; σ] → (End D)ᵐᵒᵖ` (an anti-representation): constants act by right multiplication and
`x` by a shift operator `T` with `T(v σ(a)) = T(v) a`. -/
noncomputable def rightRep (T : D →+ D) (hT : ∀ v a : D, T (v * (φ : D →+* D) a) = T v * a) :
    SkewPolynomial D →+* (AddMonoid.End D)ᵐᵒᵖ :=
  SkewMonoidAlgebra.liftNCRingHom mulRightOp
    (powersHom (AddMonoid.End D)ᵐᵒᵖ (MulOpposite.op T))
    (by
      intro x y
      have hTn : ∀ n (v a : D), (⇑T)^[n] (v * (⇑(φ : D →+* D))^[n] a) = (⇑T)^[n] v * a := by
        intro n
        induction n with
        | zero => intro v a; rfl
        | succ n ih =>
            intro v a
            rw [Function.iterate_succ_apply' (⇑(φ : D →+* D)), Function.iterate_succ_apply,
              hT, ih, Function.iterate_succ_apply]
      apply MulOpposite.unop_injective
      ext v
      change (⇑T)^[y.toAdd] (v * (y • x)) = (⇑T)^[y.toAdd] v * x
      rw [show y • x = (⇑(φ : D →+* D))^[y.toAdd] x from (φ_iterate_apply _ _).symm, hTn])

theorem rightRep_monomial (T : D →+ D) (hT : ∀ v a : D, T (v * (φ : D →+* D) a) = T v * a)
    (n : ℕ) (r v : D) : (rightRep T hT (monomial n r)).unop v = (⇑T)^[n] (v * r) := by
  have h : rightRep T hT (monomial n r) = mulRightOp r *
      powersHom (AddMonoid.End D)ᵐᵒᵖ (MulOpposite.op T) (ofAdd n) := by
    change SkewMonoidAlgebra.liftNC _ _ (SkewMonoidAlgebra.single (ofAdd n) r) = _
    rw [SkewMonoidAlgebra.liftNC_single]
    rfl
  rw [h]
  rfl

/-- **`D[x; σ]` is right primitive** (σ injective, not onto): `D` with constants acting by right
multiplication and `x` by a shift `T` (`exists_shift`) is a faithful simple right module.
Faithfulness: the annihilator is a two-sided ideal; if nonzero it contains some `xᵈ`
(`exists_X_pow_mem`), but `1 · xᵈ = Tᵈ(1) = 1`. -/
theorem P_74_right_of_injective (hinj : Function.Injective (φ : D →+* D))
    (hns : ¬ Function.Surjective (φ : D →+* D)) : P_74.right (SkewPolynomial D) := by
  obtain ⟨T, hT, hT1⟩ := exists_shift hinj
  let ρ : (SkewPolynomial D)ᵐᵒᵖ →+* AddMonoid.End D :=
    (RingEquiv.opOp (AddMonoid.End D)).symm.toRingHom.comp (RingHom.op (rightRep T hT))
  let _ : Module (SkewPolynomial D)ᵐᵒᵖ D := Module.compHom D ρ
  have hsmul : ∀ (p : SkewPolynomial D) (v : D),
      (MulOpposite.op p) • v = (rightRep T hT p).unop v := fun _ _ => rfl
  refine ⟨D, inferInstance, inferInstance, ?_, ?_⟩
  · suffices h : IsSimpleOrder (Submodule (SkewPolynomial D)ᵐᵒᵖ D) from ⟨⟩
    refine ⟨fun N => ?_⟩
    by_cases hN : N = ⊥
    · exact Or.inl hN
    right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    rw [eq_top_iff]
    intro w _
    have := N.smul_mem (MulOpposite.op (C (v⁻¹ * w))) hv
    rw [hsmul, ← monomial_zero_left, rightRep_monomial, Function.iterate_zero_apply,
      ← mul_assoc, mul_inv_cancel₀ hv0, one_mul] at this
    exact this
  · refine ⟨fun {r₁ r₂} h => ?_⟩
    apply MulOpposite.unop_injective
    rw [← sub_eq_zero]
    by_contra hne
    obtain ⟨d, hd⟩ := exists_X_pow_mem hinj hns (fun p => ∀ v : D, MulOpposite.op p • v = 0)
      (fun f g hf hg v => by rw [MulOpposite.op_sub, sub_smul, hf, hg, sub_zero])
      (fun a f hf v => by rw [MulOpposite.op_mul, mul_smul, hf])
      (fun f a hf v => by rw [MulOpposite.op_mul, mul_smul, hf, smul_zero])
      hne (fun v => by
        rw [MulOpposite.op_sub, MulOpposite.op_unop, MulOpposite.op_unop, sub_smul, h v,
          sub_self])
    have h1 := hd 1
    rw [hsmul, ← monomial_one_right_eq_X_pow, rightRep_monomial, mul_one] at h1
    have hTd : ∀ n, (⇑T)^[n] 1 = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply, hT1, ih]
    rw [hTd] at h1
    exact one_ne_zero h1

end SkewPolynomial

end DartLean
