module

public import DartLean.Slop.Rings.R_169.FinsuppDegreeTwo
public import DartLean.Slop.Rings.R_169.Def

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-! # Kerr's `f : T → D` is a *monomial map*

`f` sends each variable of `T = ℚ[aᵢ, bᵢ, cᵢ, dᵢ]` to a **monomial** of `D = ℚ[u, xᵢ, yᵢ]`, so it
sends monomials to monomials: `f (monomial d c) = monomial (μ d) c` where `μ` is the additive
map on exponent vectors induced by

`ν(aᵢ) = u·xᵢ`, `ν(bᵢ) = xᵢ`, `ν(cᵢ) = yᵢ`, `ν(dᵢ) = u·yᵢ`.

Consequently the coefficients of `f p` are *fibre sums* of the coefficients of `p`
(`coeff_f_169`): `coeff e (f p) = ∑_{μ d = e} coeff d p`.  Every statement about `P = ker f` in
low degrees is then a statement about the fibres of `μ`, and those are completely explicit.

Two bookkeeping devices recur:

* `mv v` (the `x`/`y` variable that `v` maps onto) and `uv v ∈ {0,1}` (the exponent of `u`),
  which together determine `v`; `ν v = uv v • u + mv v` and `u` never occurs in `mv v`, so
  equations between `ν`-sums split into a numeric `u`-part and an equation between
  `x,y`-monomials (`ν_add_eq`).
* the weight `wD` giving `u` weight `0` and every `xᵢ, yᵢ` weight `1`: then
  `weight wD (μ d) = Finsupp.degree d`, i.e. `μ` *preserves the grading*, which is why `P` is a
  homogeneous ideal (`f_169_homogeneousComponent`). -/

/-- The exponent vector of the `D`-monomial that a variable of `T` maps to. -/
noncomputable def ν_169 : VarT169 → (VarD169 →₀ ℕ)
  | .a i => Finsupp.single .u 1 + Finsupp.single (.x i) 1
  | .b i => Finsupp.single (.x i) 1
  | .c i => Finsupp.single (.y i) 1
  | .d i => Finsupp.single .u 1 + Finsupp.single (.y i) 1

theorem sub_169_eq_monomial (v : VarT169) : sub_169 v = monomial (ν_169 v) 1 := by
  cases v <;>
    simp [sub_169, ν_169, MvPolynomial.X, monomial_mul_monomial]

/-- The induced additive map on exponent vectors: `f (monomial d c) = monomial (μ d) c`. -/
noncomputable def μ_169 (d : VarT169 →₀ ℕ) : VarD169 →₀ ℕ :=
  d.sum fun v k => k • ν_169 v

theorem μ_169_add (d d' : VarT169 →₀ ℕ) : μ_169 (d + d') = μ_169 d + μ_169 d' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ b₁ b₂ => add_smul b₁ b₂ _)

@[simp] theorem μ_169_single (v : VarT169) : μ_169 (Finsupp.single v 1) = ν_169 v := by
  simp [μ_169, Finsupp.sum_single_index]

theorem μ_169_pr (v w : VarT169) :
    μ_169 (Finsupp.single v 1 + Finsupp.single w 1) = ν_169 v + ν_169 w := by
  rw [μ_169_add, μ_169_single, μ_169_single]

theorem f_169_monomial (d : VarT169 →₀ ℕ) (c : ℚ) :
    f_169 (monomial d c) = monomial (μ_169 d) c := by
  classical
  rw [f_169, aeval_monomial]
  have : (d.prod fun v k => sub_169 v ^ k) = monomial (μ_169 d) (1 : ℚ) := by
    rw [Finsupp.prod]
    calc (∏ v ∈ d.support, sub_169 v ^ d v)
        = ∏ v ∈ d.support, monomial ((d v) • ν_169 v) (1 : ℚ) := by
          refine Finset.prod_congr rfl fun v _ => ?_
          rw [sub_169_eq_monomial, monomial_pow, one_pow]
      _ = monomial (∑ v ∈ d.support, (d v) • ν_169 v) 1 :=
          R_169.prod_monomial_one _ _
      _ = monomial (μ_169 d) 1 := rfl
  rw [this]
  simp [MvPolynomial.algebraMap_eq, C_mul_monomial]

theorem f_169_eq_sum (q : T169sub) :
    f_169 q = ∑ d ∈ q.support, monomial (μ_169 d) (q.coeff d) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ => f_169_monomial d _

/-- **The coefficients of `f q` are the fibre sums of the coefficients of `q`.** -/
theorem coeff_f_169 (q : T169sub) (e : VarD169 →₀ ℕ) :
    (f_169 q).coeff e = ∑ d ∈ q.support, if μ_169 d = e then q.coeff d else 0 := by
  rw [f_169_eq_sum, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun d _ => by
    rw [coeff_monomial]
    exact if_congr eq_comm rfl rfl

/-! ### `mv` and `uv`: the two coordinates of `ν` -/

/-- The `x`/`y` variable that a `T`-variable maps onto. -/
def mv_169 : VarT169 → VarD169
  | .a i => .x i
  | .b i => .x i
  | .c i => .y i
  | .d i => .y i

/-- The exponent of `u` in the image of a `T`-variable. -/
def uv_169 : VarT169 → ℕ
  | .a _ => 1
  | .b _ => 0
  | .c _ => 0
  | .d _ => 1

theorem mv_169_ne_u (v : VarT169) : mv_169 v ≠ .u := by cases v <;> simp [mv_169]

theorem ν_169_eq (v : VarT169) :
    ν_169 v = uv_169 v • Finsupp.single (VarD169.u) 1 + Finsupp.single (mv_169 v) 1 := by
  cases v <;> simp [ν_169, mv_169, uv_169]

theorem single_mv_apply_u (v : VarT169) : (Finsupp.single (mv_169 v) 1 : VarD169 →₀ ℕ) .u = 0 :=
  Finsupp.single_eq_of_ne (Ne.symm (mv_169_ne_u v))

/-- An equation between two `ν`-sums splits into the `u`-exponents and the `x,y`-monomials. -/
theorem ν_add_eq {v w v' w' : VarT169} (h : ν_169 v + ν_169 w = ν_169 v' + ν_169 w') :
    uv_169 v + uv_169 w = uv_169 v' + uv_169 w' ∧
      (Finsupp.single (mv_169 v) 1 + Finsupp.single (mv_169 w) 1
        = Finsupp.single (mv_169 v') 1 + Finsupp.single (mv_169 w') 1) := by
  rw [ν_169_eq v, ν_169_eq w, ν_169_eq v', ν_169_eq w'] at h
  have h' : (uv_169 v + uv_169 w) • Finsupp.single (VarD169.u) 1 +
        (Finsupp.single (mv_169 v) 1 + Finsupp.single (mv_169 w) 1)
      = (uv_169 v' + uv_169 w') • Finsupp.single (VarD169.u) 1 +
        (Finsupp.single (mv_169 v') 1 + Finsupp.single (mv_169 w') 1) := by
    rw [add_smul, add_smul]
    calc uv_169 v • Finsupp.single (VarD169.u) 1 + uv_169 w • Finsupp.single (VarD169.u) 1 +
          (Finsupp.single (mv_169 v) 1 + Finsupp.single (mv_169 w) 1)
        = (uv_169 v • Finsupp.single (VarD169.u) 1 + Finsupp.single (mv_169 v) 1) +
          (uv_169 w • Finsupp.single (VarD169.u) 1 + Finsupp.single (mv_169 w) 1) := by abel
      _ = (uv_169 v' • Finsupp.single (VarD169.u) 1 + Finsupp.single (mv_169 v') 1) +
          (uv_169 w' • Finsupp.single (VarD169.u) 1 + Finsupp.single (mv_169 w') 1) := h
      _ = _ := by abel
  refine R_169.nsmul_single_add_eq ?_ ?_ h' <;>
    simp [single_mv_apply_u]

theorem ν_169_eq_iff {v v' : VarT169} (h : ν_169 v = ν_169 v') : v = v' := by
  rw [ν_169_eq v, ν_169_eq v'] at h
  obtain ⟨hu, hm⟩ :=
    R_169.nsmul_single_add_eq (single_mv_apply_u v) (single_mv_apply_u v') h
  have hmv : mv_169 v = mv_169 v' := Finsupp.single_left_injective one_ne_zero hm
  cases v <;> cases v' <;> simp_all [mv_169, uv_169]

/-! ### `μ` preserves the grading -/

/-- The weight on `D` giving `u` weight `0` and the indexed variables weight `1`. -/
def wD_169 : VarD169 → ℕ
  | .x _ => 1
  | .y _ => 1
  | .u => 0

@[simp] theorem weight_ν_169 (v : VarT169) : Finsupp.weight wD_169 (ν_169 v) = 1 := by
  cases v <;> simp [ν_169, wD_169, Finsupp.weight_single]

theorem weight_μ_169 (d : VarT169 →₀ ℕ) : Finsupp.weight wD_169 (μ_169 d) = d.degree := by
  classical
  rw [μ_169, Finsupp.sum, map_sum, Finsupp.degree_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_nsmul, weight_ν_169, smul_eq_mul, mul_one]

/-- Monomials in the same fibre of `μ` have the same degree. -/
theorem degree_eq_of_μ_eq {d d' : VarT169 →₀ ℕ} (h : μ_169 d = μ_169 d') :
    d.degree = d'.degree := by
  rw [← weight_μ_169, ← weight_μ_169, h]

end R_169

end DartLean
