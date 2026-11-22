module

public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Rings.R_148.Witness
public import DartLean.Slop.Rings.R_148.NilpotentKernels
public import DartLean.Slop.Rings.R_148.P_22

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # `RING_000148` is left McCoy (`PROP_000156`)

Let `f g = 0` in `R[t]` with `f, g ≠ 0`.

* Every coefficient of every coefficient of `g` lies in the augmentation ideal of
  `T` (i.e. `aug g = 0` coefficientwise).  Otherwise let `q` be the least degree of a monomial
  `x^α` occurring (with nonzero coefficient) anywhere in `f`.  The functional
  `A_α(a) = Σₙ cT_α(aₙ) Yⁿ ∈ ℚ[Y]` satisfies `A_α(a b) = A_α(a) · aug(b)` whenever `a` has no
  monomials of degree `< |α|` (`Afun_mul`): only the constant terms of `b` can pair with the
  degree-`q` part of `a`.  Coefficientwise in `t` this gives `𝒜_α(f g) = 𝒜_α(f) · aug(g)` in the
  domain `ℚ[Y][t]`, with both factors nonzero — contradicting `f g = 0`.
* **The witness.**  So all variables `p` of (lifts of) the `T`-coefficients of `g` lie in some
  `[-B, B]`, every monomial is non-constant, and with a progression-free `W` such that every
  `|p| ≤ B` starts a progression `p, p + d, p + 2d` with `p + d, p + 2d ∈ W`, the constant
  `r = x^W ≠ 0` kills every coefficient of `g` from the left: `C r · g = 0`. -/

namespace R_148

open DartLean.SkewPolynomial

/-- `A_α(a) = Σₙ cT_α(aₙ) Yⁿ`. -/
noncomputable def Afun (α : ℤ →₀ ℕ) (a : SkewPolynomial R_158) : SkewPolynomial ℚ :=
  a.sum fun n t => SkewPolynomial.monomial n (cT α t)

theorem coeff_Afun (α : ℤ →₀ ℕ) (a : SkewPolynomial R_158) (m : ℕ) :
    (Afun α a).coeff m = cT α (a.coeff m) := by
  classical
  rw [Afun, SkewPolynomial.sum_def, DartLean.SkewPolynomial.coeff_finset_sum]
  simp only [SkewPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [SkewPolynomial.notMem_support_iff.mp hm, cT_zero]

/-- `A_α` as an additive map. -/
noncomputable def AHom (α : ℤ →₀ ℕ) : SkewPolynomial R_158 →+ SkewPolynomial ℚ where
  toFun := Afun α
  map_zero' := SkewPolynomial.ext fun m => by
    rw [coeff_Afun, SkewPolynomial.coeff_zero, cT_zero, SkewPolynomial.coeff_zero]
  map_add' a b := SkewPolynomial.ext fun m => by
    rw [SkewPolynomial.coeff_add, coeff_Afun, coeff_Afun, coeff_Afun, SkewPolynomial.coeff_add,
      cT_add]

theorem AHom_apply (α : ℤ →₀ ℕ) (a : SkewPolynomial R_158) : AHom α a = Afun α a := rfl

theorem cT_zero_phi_iterate (n : ℕ) (t : R_158) :
    cT 0 (((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)^[n] t) = cT 0 t := by
  rw [cT_phi_iterate, Finsupp.mapDomain_zero]

/-- **`A_α(a b) = A_α(a) · aug(b)`** when `a` has no monomials of degree `< |α|`. -/
theorem Afun_mul {α : ℤ →₀ ℕ} (hα : ProgFree α) (a b : SkewPolynomial R_158)
    (ha : ∀ n (β : ℤ →₀ ℕ), β.degree < α.degree → cT β (a.coeff n) = 0) :
    Afun α (a * b) = Afun α a * aug b := by
  ext N
  rw [coeff_Afun, DartLean.SkewPolynomial.coeff_mul, DartLean.SkewPolynomial.coeff_mul, cT_sum]
  refine Finset.sum_congr rfl fun nm _ => ?_
  rw [cT_mul_of_low_left hα _ _ (ha nm.1), cT_zero_phi_iterate, coeff_Afun, DartLean.R_148.qPhi_iter,
    coeff_aug, cT_zero_eq]

/-- `𝒜_α(p) = Σᵢ A_α(pᵢ) tⁱ`. -/
noncomputable def Apoly (α : ℤ →₀ ℕ) (p : Polynomial (SkewPolynomial R_158)) :
    Polynomial (SkewPolynomial ℚ) :=
  p.sum fun i a => Polynomial.monomial i (Afun α a)

theorem coeff_Apoly (α : ℤ →₀ ℕ) (p : Polynomial (SkewPolynomial R_158)) (i : ℕ) :
    (Apoly α p).coeff i = Afun α (p.coeff i) := by
  classical
  rw [Apoly, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hi, ← AHom_apply, map_zero]

theorem Apoly_mul {α : ℤ →₀ ℕ} (hα : ProgFree α) (p q : Polynomial (SkewPolynomial R_158))
    (hp : ∀ i n (β : ℤ →₀ ℕ), β.degree < α.degree → cT β ((p.coeff i).coeff n) = 0) :
    Apoly α (p * q) = Apoly α p * Polynomial.map aug q := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun k => ?_
  rw [coeff_Apoly, Polynomial.coeff_mul, Polynomial.coeff_mul]
  change AHom α _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [AHom_apply, Afun_mul hα _ _ (hp ij.1), coeff_Apoly, Polynomial.coeff_map]

/-- In a zero product `f g = 0` with `f ≠ 0`, every coefficient of every
coefficient of `g` lies in the augmentation ideal of `T`. -/
theorem constantCoeffQuot_eq_zero_of_mul_eq_zero {f g : Polynomial (SkewPolynomial R_158)}
    (hf : f ≠ 0) (hfg : f * g = 0) (j m : ℕ) :
    constantCoeffQuot ((g.coeff j).coeff m) = 0 := by
  classical
  by_contra hjm
  have hP : ∃ q : ℕ, ∃ i n, ∃ β : ℤ →₀ ℕ, ProgFree β ∧ β.degree = q ∧
      cT β ((f.coeff i).coeff n) ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, f.coeff i ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (AddMonoidAlgebra.ext <| Finsupp.ext fun i => by rw [h i, Polynomial.coeff_zero])
    obtain ⟨n, hn⟩ := DartLean.SkewPolynomial.exists_coeff_ne_zero hi
    obtain ⟨β, hβ, hne⟩ := exists_cT_ne_zero hn
    exact ⟨_, i, n, β, hβ, rfl, hne⟩
  obtain ⟨i0, n0, α, hα, hαq, hne⟩ := Nat.find_spec hP
  have hlow : ∀ i n (β : ℤ →₀ ℕ), β.degree < α.degree → cT β ((f.coeff i).coeff n) = 0 := by
    intro i n β hβ
    by_contra hc
    have hβpf : ProgFree β := by
      by_contra hpf
      exact hc (cT_of_not hpf _)
    exact Nat.find_min hP (hαq ▸ hβ) ⟨i, n, β, hβpf, rfl, hc⟩
  have hA : Apoly α f ≠ 0 := by
    intro h
    have := congrArg (fun P => (P.coeff i0).coeff n0) h
    simp only [coeff_Apoly, coeff_Afun, Polynomial.coeff_zero, SkewPolynomial.coeff_zero] at this
    exact hne this
  have hG : Polynomial.map aug g ≠ 0 := by
    intro h
    have := congrArg (fun P => (P.coeff j).coeff m) h
    simp only [Polynomial.coeff_map, coeff_aug, Polynomial.coeff_zero,
      SkewPolynomial.coeff_zero] at this
    exact hjm this
  have key := Apoly_mul hα f g hlow
  rw [hfg] at key
  have h0 : Apoly α 0 = 0 := by simp [Apoly]
  rw [h0] at key
  exact mul_ne_zero hA hG key.symm

end R_148

open R_148 DartLean.SkewPolynomial in
/-- **`RING_000148` is left McCoy** (`PROP_000156`, `has:2`). -/
@[dart_ring_property]
theorem P_156_left_R_148 : P_156.left R_148 := by
  change ∀ f g : Polynomial (SkewPolynomial R_158), f ≠ 0 → g ≠ 0 → f * g = 0 →
    ∃ r : SkewPolynomial R_158, r ≠ 0 ∧ Polynomial.C r * g = 0
  intro f g hf _ hfg
  have hcc := constantCoeffQuot_eq_zero_of_mul_eq_zero hf hfg
  choose L hL using fun t : R_158 => R_158.mk_surjective t
  set B : ℕ := g.support.sup fun j => (Finset.range (natDegree (g.coeff j) + 1)).sup
    fun m => (L ((g.coeff j).coeff m)).vars.sup Int.natAbs
  obtain ⟨W, hWpf, hW⟩ := exists_witness B
  refine ⟨SkewPolynomial.C (monoT (indW W)), ?_, ?_⟩
  · rw [Ne, SkewPolynomial.C_eq_zero]
    exact monoT_ne_zero (progFree_indW hWpf)
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun j => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
  by_cases hj : j ∈ g.support
  swap
  · rw [Polynomial.notMem_support_iff.mp hj, mul_zero]
  refine eq_zero_of_forall_coeff_eq_zero fun m => ?_
  rw [coeff_C_mul]
  by_cases hm : natDegree (g.coeff j) < m
  · rw [coeff_eq_zero_of_natDegree_lt hm, mul_zero]
  rw [mul_comm, ← hL ((g.coeff j).coeff m)]
  refine mk_mul_monoT_indW_eq_zero ?_ fun p hp => ?_
  · rw [← constantCoeffQuot_mk, hL]
    exact hcc j m
  · have hpB : p.natAbs ≤ B := by
      have h1 : p.natAbs ≤ (L ((g.coeff j).coeff m)).vars.sup Int.natAbs :=
        Finset.le_sup (f := Int.natAbs) hp
      have h2 : (L ((g.coeff j).coeff m)).vars.sup Int.natAbs ≤
          (Finset.range (natDegree (g.coeff j) + 1)).sup
            fun m => (L ((g.coeff j).coeff m)).vars.sup Int.natAbs :=
        Finset.le_sup (f := fun m => (L ((g.coeff j).coeff m)).vars.sup Int.natAbs)
          (Finset.mem_range.mpr (by omega))
      have h3 : (Finset.range (natDegree (g.coeff j) + 1)).sup
            (fun m => (L ((g.coeff j).coeff m)).vars.sup Int.natAbs) ≤ B :=
        Finset.le_sup (f := fun j => (Finset.range (natDegree (g.coeff j) + 1)).sup
          fun m => (L ((g.coeff j).coeff m)).vars.sup Int.natAbs) hj
      omega
    exact hW p (by rw [abs_le]; omega)

end DartLean
