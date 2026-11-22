module

public import DartLean.Slop.Rings.R_31.Def
public import DartLean.Slop.Rings.R_31.BergmanTranslation

@[expose] public section

namespace DartLean

namespace R_31

open AnalyticTrans

/-! ### The half-translation `t : x ↦ x + 1/2`

Chatters–Hajarnavis, *Rings with Chain Conditions* (1980), Example 1.36, **p. 29**:

> "Let `u` be a non-zero element of `R` with `u² = 0`, e.g. `u ∈ T*` with `u(x) = x + ½`…"

`u = basisElem t` for the half-translation `t(x) = x + 1/2` below: `t ∈ T`, `t * t = c`, so
`u² = basisElem (t*t) = 0` by `basisElem_mul_basisElem_eq_zero`, while `u ≠ 0` since `T`'s
elements form a `K`-basis of `R`. Hence `R_31` is not a domain. -/

/-- The half-translation `x ↦ x + 1/2`, analogous to `AnalyticTrans.c`. -/
noncomputable def half : AnalyticTrans where
  toFun x := x + 1 / 2
  analyticAt' _ := analyticAt_id.fun_add analyticAt_const
  deriv_pos' _ := by simp
  surjective' y := ⟨y - 1 / 2, by ring⟩
  map_add_one' _ := by ring

@[simp] theorem half_apply (x : ℝ) : half x = x + 1 / 2 := rfl

/-- `half = id + g` with `g` the constant Fourier series `1/2` (`DartLean.const_mem_F`), so
`half ∈ BergmanGen` (Chatters–Hajarnavis, p. 29). -/
theorem half_mem_bergmanGen : half ∈ BergmanGen :=
  ⟨fun _ => ((1 / 2 : ℚ) : ℝ), DartLean.const_mem_F (1 / 2), fun x => by
    change x + (1 : ℝ) / 2 = x + ((1 / 2 : ℚ) : ℝ)
    norm_num⟩

theorem half_mem_bergmanG : half ∈ BergmanG := Subgroup.subset_closure half_mem_bergmanGen

/-- `half ∈ S`: `half prm.p = prm.p + 1/2 ≥ prm.p`. -/
theorem half_mem_S {prm : Param.{u}} : half ∈ S prm :=
  mem_S_of (by rw [half_apply]; linarith) half_mem_bergmanG

/-- `half`, as an element of `S`. -/
noncomputable def t (prm : Param.{u}) : S prm := ⟨half, half_mem_S⟩

@[simp] theorem coe_t {prm : Param.{u}} : (t prm : AnalyticTrans) = half := rfl

/-- **`t ∈ T`**: `half prm.p = prm.p + 1/2 < prm.p + 1`. -/
theorem t_mem_T {prm : Param.{u}} : t prm ∈ T prm := by
  simp only [mem_T, coe_t, half_apply]
  linarith

/-- **`half * half = c`** (Chatters–Hajarnavis' `u² = c`, p. 29):
`half (half x) = (x + 1/2) + 1/2 = x + 1`. -/
theorem half_mul_half : half * half = AnalyticTrans.c := by
  ext x
  simp only [AnalyticTrans.mul_apply, half_apply, AnalyticTrans.c_apply]
  ring

theorem coe_t_mul_t {prm : Param.{u}} :
    ((t prm * t prm : S prm) : AnalyticTrans) = AnalyticTrans.c := by
  rw [Submonoid.coe_mul, coe_t, half_mul_half]

/-- `t * t = c ⪰ c` (with equality): `(t*t)(p) = c(p) = p + 1`. -/
theorem t_mul_t_ge {prm : Param.{u}} :
    prm.p + 1 ≤ ((t prm * t prm : S prm) : AnalyticTrans) prm.p := by
  rw [coe_t_mul_t, AnalyticTrans.c_apply]

/-! ### `basisElem s ≠ 0` for `s ∈ T`

Generalizes `coeff_one_eq_zero_of_mem_cKS` from the coefficient of `1` to the coefficient of an
arbitrary `t ∈ T`: every element of `cKS` is `a * cAlg`, whose coefficient at `t` is a sum over
`s` with `s * cS = t`; any such `t` lies in `cS * S`, so `t ∉ T` by `cS_mul_notMem_T` —
contradiction. -/

theorem coeff_eq_zero_of_mem_cKS {prm : Param.{u}} {f : KS prm} (hf : f ∈ cKS prm) {s : S prm}
    (hs : s ∈ T prm) : f.coeff s = 0 := by
  classical
  obtain ⟨a, rfl⟩ := mem_cKS_iff.1 hf
  by_contra h
  have hmem : s ∈ (a * MonoidAlgebra.single (cS prm) 1).coeff.support :=
    Finsupp.mem_support_iff.2 h
  have hsub := MonoidAlgebra.support_coeff_mul_single_subset a (1 : prm.K) (cS prm) hmem
  obtain ⟨s', -, hs'⟩ := Finset.mem_image.1 hsub
  refine cS_mul_notMem_T s' ?_
  rw [cS_mul_comm s', hs']
  exact hs

/-- **`basisElem s ≠ 0` for `s ∈ T`**: `T`'s elements form a `K`-basis of `R`
(Chatters–Hajarnavis, p. 28). -/
theorem basisElem_ne_zero_of_mem_T {prm : Param.{u}} {s : S prm} (hs : s ∈ T prm) :
    basisElem prm s ≠ 0 := by
  intro h
  have hmem : MonoidAlgebra.single s (1 : prm.K) ∈ cKS prm :=
    Ideal.Quotient.eq_zero_iff_mem.1 h
  have hz := coeff_eq_zero_of_mem_cKS hmem hs
  rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hz
  exact one_ne_zero hz

end R_31

end DartLean
