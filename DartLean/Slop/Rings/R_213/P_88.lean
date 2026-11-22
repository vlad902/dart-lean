module

public import DartLean.Slop.Divisibility.ACCPChain
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Rings.R_212.P_23
public import DartLean.Slop.Rings.R_213.Def
public import Mathlib.Algebra.MvPolynomial.Variables

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `RING_000213` (`R_212[[X]]`) fails ACC on principal ideals (`PROP_000088`)

DaRT records `has_on_left = false` with citation `CITE_000695` — Daniel Frohn, *A counterexample
concerning ACCP in power series rings*, Comm. Algebra **30** (2002), no. 6, 2961–2966 — and
`has_on_right = false` "by symmetry with the left side".  This is the entire point of the
`R_212`/`R_213` pair: `R_212` has pan-acc (Frohn, part 3) while `R_212[[x]]` does not (part 2).

Frohn's chain is `f₀, f₁, f₂, …` with

    fₙ = Σ_{i ≥ 0} (∏_{j=n}^{i−1} b_j) · aᵢ · xⁱ ∈ R_212⟦x⟧,     fₙ = bₙ · f_{n+1},

where `aᵢ, bᵢ` are the images of `Xᵢ, Yᵢ` (`R_213.chain_dvd`; for `i ≤ n` this is the
defining relation `aᵢ(bₙ − 1) = 0`).

**Strictness, by a specialization (not Frohn's argument).**  Frohn first shows (his steps 1–2,
via the minimal primes of `I`) that a quotient `g` with `f_{n+1} = g fₙ` must be a constant
`g₀ ∈ R_212`, and only then compares coefficients.  Here we avoid that: suppose
`f_{n+1} = fₙ · g`, write `g₀ = h/s` (`s ∈ S`) and pick `k ≥ n` bounding the indices of the
variables of a lift of `s`.  The substitution

    Aᵢ ↦ 0 (i ≠ k+1),  A_{k+1} ↦ A_{k+1},  Bⱼ ↦ Bⱼ (j ≤ k),  Bⱼ ↦ 1 (j > k)

of `K[A, B]` into itself kills `I` (`R_213.I_212_le_ker_ψPoly`), and it is compatible with
the `Q`-point, so it sends `S` to nonzero polynomials and extends to a ring map
`Ψ : R_212 → Frac K[A, B]` (`R_213.Ψ`).  Under `Ψ` every `fₘ` becomes a single monomial
`cₘ x^{k+1}` (`R_213.map_chain`), with `cₙ = Bₙ · c_{n+1} ≠ 0`; so the `x^{k+1}`-coefficient of
`f_{n+1} = fₙ g` gives `1 = Bₙ · Ψ(g₀)`, i.e. `ψ(s) = Bₙ · ψ(h)` in `K[A, B]`.  Evaluating at
`0` kills the right side, while on the left the substitution does not touch the variables of
`s`, so it returns `ev_M(s) ≠ 0` — a contradiction. -/

namespace R_213

variable (prm : R_212.Param.{u})

/-- The substitution `Aᵢ ↦ 0 (i ≠ k+1)`, `A_{k+1} ↦ A_{k+1}`, `Bⱼ ↦ Bⱼ (j ≤ k)`,
`Bⱼ ↦ 1 (j > k)`. -/
noncomputable def sub (k : ℕ) : ℕ ⊕ ℕ → R_212Poly prm :=
  Sum.elim (fun i => if i = k + 1 then X (Sum.inl i) else 0)
    (fun j => if k < j then 1 else X (Sum.inr j))

/-- The substitution, as a ring endomorphism of `K[A, B]`. -/
noncomputable def ψPoly (k : ℕ) : R_212Poly prm →+* R_212Poly prm :=
  MvPolynomial.eval₂Hom C (sub prm k)

theorem I_212_le_ker_ψPoly (k : ℕ) : I_212 prm ≤ RingHom.ker (ψPoly prm k) := by
  rw [I_212, Ideal.span_le]
  rintro _ ⟨i, j, hij, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, ψPoly, map_mul, map_sub, eval₂Hom_X', map_one,
    sub, Sum.elim_inl, Sum.elim_inr]
  by_cases hi : i = k + 1
  · have hj : k < j := by omega
    simp [hi, hj]
  · simp [hi]

/-- The substitution, as a ring map `R₀ → K[A, B]`. -/
noncomputable def ψBase (k : ℕ) : R_212Base prm →+* R_212Poly prm :=
  Ideal.Quotient.lift (I_212 prm) (ψPoly prm k)
    fun _ ha => RingHom.mem_ker.mp (I_212_le_ker_ψPoly prm k ha)

@[simp] theorem ψBase_π (k : ℕ) (f : R_212Poly prm) :
    ψBase prm k (π_212 prm f) = ψPoly prm k f := rfl

/-- The substitution fixes the `Q`-point `A ↦ 0`, `B ↦ 1`. -/
theorem eval_φ_ψBase (k : ℕ) (a : R_212Base prm) :
    eval (φ_212 prm) (ψBase prm k a) = evQ_212 prm a := by
  obtain ⟨f, rfl⟩ := π_212_surjective prm a
  rw [ψBase_π, evQ_212_π]
  have key : (eval (φ_212 prm)).comp (ψPoly prm k) = eval (φ_212 prm) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [ψPoly]
    · cases i with
      | inl i => by_cases hi : i = k + 1 <;> simp [ψPoly, sub, φ_212, hi]
      | inr j => by_cases hj : k < j <;> simp [ψPoly, sub, φ_212, hj]
  exact RingHom.congr_fun key f

theorem ψBase_ne_zero (k : ℕ) {t : R_212Base prm} (ht : t ∈ S_212 prm) : ψBase prm k t ≠ 0 := by
  intro h
  have := eval_φ_ψBase prm k t
  rw [h, map_zero] at this
  exact evQ_212_ne_zero_of_mem_S prm ht this.symm

/-- The specialization `R_212 → Frac K[A, B]`. -/
noncomputable def Ψ (k : ℕ) : R_212 prm →+* FractionRing (R_212Poly prm) :=
  IsLocalization.lift (M := S_212 prm)
    (g := (algebraMap (R_212Poly prm) (FractionRing (R_212Poly prm))).comp (ψBase prm k))
    fun t => isUnit_iff_ne_zero.mpr <| by
      rw [RingHom.comp_apply, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      exact ψBase_ne_zero prm k t.property

theorem Ψ_algebraMap (k : ℕ) (a : R_212Base prm) :
    Ψ prm k (algebraMap (R_212Base prm) (R_212 prm) a)
      = algebraMap (R_212Poly prm) (FractionRing (R_212Poly prm)) (ψBase prm k a) :=
  IsLocalization.lift_eq _ a

/-- `aᵢ`, the image of `Aᵢ` in `R_212`. -/
noncomputable def a (i : ℕ) : R_212 prm := algebraMap (R_212Base prm) (R_212 prm) (x_212 prm i)

/-- `bⱼ`, the image of `Bⱼ` in `R_212`. -/
noncomputable def b (j : ℕ) : R_212 prm := algebraMap (R_212Base prm) (R_212 prm) (y_212 prm j)

/-- The defining relation `aᵢ bₙ = aᵢ` for `i ≤ n`. -/
theorem a_mul_b {i n : ℕ} (h : i ≤ n) : a prm i * b prm n = a prm i := by
  have hmem : (X (Sum.inl i) * (X (Sum.inr n) - 1) : R_212Poly prm) ∈ I_212 prm :=
    Ideal.subset_span ⟨i, n, h, rfl⟩
  have hz : x_212 prm i * (y_212 prm n - 1) = 0 := by
    have := (Ideal.Quotient.eq_zero_iff_mem (I := I_212 prm)).mpr hmem
    simpa [x_212, y_212, π_212, map_mul, map_sub] using this
  have : a prm i * (b prm n - 1) = 0 := by
    simp only [a, b, ← map_one (algebraMap (R_212Base prm) (R_212 prm)), ← map_sub, ← map_mul,
      hz, map_zero]
  linear_combination this

/-- Frohn's `fₙ = Σᵢ (∏_{j=n}^{i−1} b_j) aᵢ xⁱ`. -/
noncomputable def chain (n : ℕ) : PowerSeries (R_212 prm) :=
  PowerSeries.mk fun i => (∏ j ∈ Finset.Ico n i, b prm j) * a prm i

/-- `fₙ = f_{n+1} · bₙ`. -/
theorem chain_dvd (n : ℕ) : chain prm (n + 1) ∣ chain prm n := by
  refine ⟨PowerSeries.C (b prm n), PowerSeries.ext fun i => ?_⟩
  rw [PowerSeries.coeff_mul_C, chain, chain, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hi : n < i
  · rw [Finset.prod_eq_prod_Ico_succ_bot hi]
    ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega), Finset.prod_empty]
    simp only [one_mul]
    exact (a_mul_b prm (by omega : i ≤ n)).symm


theorem Ψ_a (k i : ℕ) : Ψ prm k (a prm i)
    = algebraMap (R_212Poly prm) (FractionRing (R_212Poly prm))
        (if i = k + 1 then X (Sum.inl i) else 0) := by
  rw [a, Ψ_algebraMap]
  simp [x_212, ψPoly, sub]

theorem Ψ_b {k j : ℕ} (hj : j ≤ k) : Ψ prm k (b prm j)
    = algebraMap (R_212Poly prm) (FractionRing (R_212Poly prm)) (X (Sum.inr j)) := by
  rw [b, Ψ_algebraMap]
  simp [y_212, ψPoly, sub, show ¬ k < j by omega]

/-- Under `Ψ k`, each `fₘ` is the single monomial `cₘ x^{k+1}`. -/
theorem map_chain (k m : ℕ) :
    PowerSeries.map (Ψ prm k) (chain prm m)
      = PowerSeries.X ^ (k + 1)
        * PowerSeries.C (Ψ prm k ((∏ j ∈ Finset.Ico m (k + 1), b prm j) * a prm (k + 1))) := by
  ext i
  rw [PowerSeries.coeff_map, chain, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
    map_mul, Ψ_a]
  by_cases hi : i = k + 1
  · subst hi
    simp [Ψ_a]
  · rw [ite_eq_right hi, map_zero, mul_zero]
    split_ifs with h
    · rw [PowerSeries.coeff_C, ite_eq_right (by omega)]
    · rfl

/-- Strictness of Frohn's chain. -/
theorem chain_not_dvd (n : ℕ) : ¬ chain prm n ∣ chain prm (n + 1) := by
  rintro ⟨g, hg⟩
  set g₀ := PowerSeries.constantCoeff g with hg₀
  obtain ⟨⟨h, s⟩, hhs⟩ := IsLocalization.mk'_surjective (S_212 prm) g₀
  obtain ⟨S, hS⟩ := π_212_surjective prm (s : R_212Base prm)
  set k : ℕ := n + S.vars.sup (Sum.elim id id) with hk
  have hnk : n ≤ k := Nat.le_add_right _ _
  set F := FractionRing (R_212Poly prm)
  set ι := algebraMap (R_212Poly prm) F
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  -- the `x^{k+1}` coefficient
  have hmap := congrArg (PowerSeries.map (Ψ prm k)) hg
  rw [map_mul, map_chain, map_chain] at hmap
  have hcoeff := congrArg (PowerSeries.coeff (k + 1)) hmap
  rw [mul_assoc, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
    ite_eq_left le_rfl, Nat.sub_self, PowerSeries.coeff_zero_C, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hg₀,
    Finset.prod_eq_prod_Ico_succ_bot (Nat.lt_succ_of_le hnk)] at hcoeff
  set c := Ψ prm k ((∏ j ∈ Finset.Ico (n + 1) (k + 1), b prm j) * a prm (k + 1)) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, map_mul, map_prod, Ψ_a, ite_eq_left rfl]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => ?_) ?_
    · rw [Ψ_b prm (by simp at hj; omega), ne_eq, map_eq_zero_iff _ hι]
      exact X_ne_zero _
    · rw [ne_eq, map_eq_zero_iff _ hι]
      exact X_ne_zero _
  have hunit : Ψ prm k (b prm n) * Ψ prm k g₀ = 1 := by
    have h1 : c * (Ψ prm k (b prm n) * Ψ prm k g₀) = c * 1 := by
      rw [mul_one]
      conv_rhs => rw [hcoeff]
      rw [hc]
      simp only [map_mul, Nat.succ_eq_add_one]
      ring
    exact mul_left_cancel₀ hc0 h1
  -- `g₀ = h / s`
  have hspec := IsLocalization.mk'_spec (R_212 prm) h s
  simp only at hhs
  rw [hhs] at hspec
  have hΨ := congrArg (Ψ prm k) hspec
  rw [map_mul] at hΨ
  have hs_eq : Ψ prm k (algebraMap (R_212Base prm) (R_212 prm) s)
      = Ψ prm k (b prm n) * Ψ prm k (algebraMap (R_212Base prm) (R_212 prm) h) := by
    rw [← hΨ, ← mul_assoc, hunit, one_mul]
  rw [Ψ_b prm hnk, Ψ_algebraMap, Ψ_algebraMap, ← map_mul] at hs_eq
  have hpoly := hι hs_eq
  have hev := congrArg (eval (0 : ℕ ⊕ ℕ → prm.K)) hpoly
  rw [map_mul, eval_X, Pi.zero_apply, zero_mul, ← hS, ψBase_π] at hev
  have hvars : (eval (0 : ℕ ⊕ ℕ → prm.K)).comp (ψPoly prm k) S = eval 0 S := by
    refine MvPolynomial.hom_congr_vars ?_ (fun v hv _ => ?_) rfl
    · ext r
      simp [ψPoly]
    · have hle : Sum.elim id id v ≤ k := by
        rw [hk]
        exact le_add_left (Finset.le_sup (f := Sum.elim id id) hv)
      cases v with
      | inl i =>
        have : i ≠ k + 1 := by simp at hle; omega
        simp [ψPoly, sub, this]
      | inr j =>
        have : ¬ k < j := by simp at hle; omega
        simp [ψPoly, sub, this]
  rw [RingHom.comp_apply] at hvars
  rw [hvars, ← evM_212_π, hS] at hev
  exact evM_212_ne_zero_of_mem_S prm s.property hev

end R_213

@[dart_ring_property]
theorem not_P_88_left_R_213 (prm : R_213.Param.{u}) : ¬ P_88.left (R_213 prm) :=
  not_wellFoundedGT_isPrincipal_of_dvd_chain (R_213.chain prm) (R_213.chain_dvd prm)
    (R_213.chain_not_dvd prm)

end DartLean
