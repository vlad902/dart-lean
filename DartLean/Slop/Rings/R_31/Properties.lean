module

public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.Rings.R_31.InfNeBot
public import DartLean.Slop.Rings.R_31.NotMax
public import DartLean.Slop.RingProperties.P_155.Def
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.Rings.R_31.Ideals
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Divisibility.NotAccPrincipal
public import DartLean.Slop.Rings.R_31.AnnihilatorChain

@[expose] public section

/-! # `R_31`: ring-property facts

Proofs of `P_m` facts about `R_31` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

universe u

/-- **`RING_000031` is fully prime** (`PROP_000017`).  The proper ideals are `0` and
`U = ker aug` (Chatters–Hajarnavis, *Rings with Chain Conditions*, Research Notes in Mathematics
**44**, Pitman (1980), Example 1.36, p. 29).  `R` itself is prime
(`R_31.prime_of_mul_mul_eq_zero`), and `R/U ≅ K` is a field. -/
@[dart_ring_property]
theorem P_17_R_31 (prm : R_31.Param.{u}) : P_17 (R_31 prm) := by
  intro I hI
  rw [prime_quotient_iff]
  intro a b hab
  rcases R_31.twoSidedIdeal_trichotomy I with rfl | rfl | rfl
  · simp only [TwoSidedIdeal.mem_bot] at hab ⊢
    exact R_31.prime_of_mul_mul_eq_zero hab
  · simp only [TwoSidedIdeal.mem_ker] at hab ⊢
    have := hab 1
    rw [mul_one, map_mul] at this
    exact mul_eq_zero.1 this
  · exact absurd rfl hI

end

section

universe u

namespace R_31

variable {prm : Param.{u}}

/-- The chain of translations `x ↦ x + 2^{-(n+1)}` inside `T`. -/
noncomputable def chainT (prm : Param.{u}) (n : ℕ) : S prm := shiftS prm (dy n) (dy_pos n).le

theorem chainT_mem (n : ℕ) : chainT prm n ∈ T prm := shiftS_mem_T _ (dy_lt_one n)

theorem valP_chainT (n : ℕ) : valP (chainT prm n) = prm.p + (dy n : ℝ) := by
  simp [valP, chainT]

theorem nP_chainT (n : ℕ) : nP (chainT prm n) = prm.p - (dy n : ℝ) := by
  have h := apply_nP (chainT prm n)
  simp only [chainT, coe_shiftS, AnalyticTrans.shift_apply] at h ⊢
  linarith

theorem dy_succ_lt (n : ℕ) : (dy (n + 1) : ℝ) < dy n := by
  have h := dy_succ n
  have h' : (dy n : ℝ) = 2 * dy (n + 1) := by exact_mod_cast h
  have : (0 : ℝ) < dy (n + 1) := by exact_mod_cast dy_pos (n + 1)
  linarith

end R_31

/-- `RING_000031` fails ACC on principal left ideals (`PROP_000088`, `lacks:2`). -/
@[dart_ring_property]
theorem not_P_88_left_R_31 (prm : R_31.Param.{u}) : ¬ P_88.left (R_31 prm) := by
  refine not_P_88_of_strict_chain (fun n => R_31.basisElem prm (R_31.chainT prm n)) ?_ ?_
  · intro n
    obtain ⟨r, hr⟩ := R_31.basisElem_eq_mul_right
      (t := R_31.chainT prm n) (u := R_31.chainT prm (n + 1)) (by
        rw [R_31.nP_chainT, R_31.nP_chainT]
        have := R_31.dy_succ_lt n
        linarith)
    rw [hr]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · intro n hmem
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hmem
    have hT := R_31.chainT_mem (prm := prm) (n + 1)
    have hc : R_31.Tcoeff (R_31.chainT prm (n + 1)) (R_31.basisElem prm (R_31.chainT prm (n + 1)))
        ≠ 0 := by
      rw [R_31.Tcoeff_basisElem_self hT]; exact one_ne_zero
    rw [← hy] at hc
    by_contra _
    refine hc (R_31.Tcoeff_mul_basisElem hT y fun r hr => ?_)
    have h1 := R_31.apply_nP (prm := prm) (R_31.chainT prm (n + 1))
    have h2 := R_31.apply_nP r
    have hq := R_31.nP_le r
    have h5 := R_31.nP_chainT (prm := prm) (n + 1)
    have h6 := R_31.dy_succ_lt n
    have h7 : ((r * R_31.chainT prm n : R_31.S prm) : AnalyticTrans) (R_31.nP (R_31.chainT prm (n + 1)))
        = prm.p := by rw [← hr]; exact h1
    have h8 : (r : AnalyticTrans) (R_31.nP (R_31.chainT prm (n + 1)) + (R_31.dy n : ℝ))
        = prm.p := by
      simpa [R_31.chainT, AnalyticTrans.mul_apply] using h7
    have h9 := (r : AnalyticTrans).strictMono.injective (h8.trans h2.symm)
    linarith

/-- `RING_000031` fails ACC on principal right ideals (`PROP_000088`, `lacks:3`). -/
@[dart_ring_property]
theorem not_P_88_right_R_31 (prm : R_31.Param.{u}) : ¬ P_88.right (R_31 prm) := by
  refine not_P_88_of_strict_chain
    (fun n => MulOpposite.op (R_31.basisElem prm (R_31.chainT prm n))) ?_ ?_
  · intro n
    obtain ⟨r, hr⟩ := R_31.basisElem_eq_mul_left
      (t := R_31.chainT prm n) (u := R_31.chainT prm (n + 1)) (by
        rw [R_31.valP_chainT, R_31.valP_chainT]
        have := R_31.dy_succ_lt n
        linarith)
    rw [hr, MulOpposite.op_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · intro n hmem
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
    have hT := R_31.chainT_mem (prm := prm) (n + 1)
    have hy : R_31.basisElem prm (R_31.chainT prm (n + 1))
        = R_31.basisElem prm (R_31.chainT prm n) * a.unop := by
      have := congrArg MulOpposite.unop ha
      simpa using this.symm
    have hc : R_31.Tcoeff (R_31.chainT prm (n + 1)) (R_31.basisElem prm (R_31.chainT prm (n + 1)))
        ≠ 0 := by
      rw [R_31.Tcoeff_basisElem_self hT]; exact one_ne_zero
    rw [hy] at hc
    refine hc (R_31.Tcoeff_basisElem_mul hT a.unop fun r hr => ?_)
    have h1 : R_31.valP (R_31.chainT prm (n + 1)) = R_31.valP r + (R_31.dy n : ℝ) := by
      rw [hr]
      simp [R_31.valP_mul, R_31.chainT]
    have h2 := R_31.p_le_valP r
    have h3 := R_31.valP_chainT (prm := prm) (n + 1)
    have h4 := R_31.dy_succ_lt n
    linarith

end

section

universe u

/-- `RING_000031` is left uniform (`PROP_000105`, `has_on_left = true`): any two nonzero left
ideals meet (`R_31.inf_ne_bot_left`). -/
@[dart_ring_property]
theorem P_105_left_R_31 (prm : R_31.Param.{u}) : P_105.left (R_31 prm) :=
  ⟨inferInstance, fun _ _ hI hJ => R_31.inf_ne_bot_left prm _ _ hI hJ⟩

/-- `RING_000031` is right uniform (`PROP_000105`, `has_on_right = true`): any two nonzero right
ideals meet (`R_31.inf_ne_bot_right`). -/
@[dart_ring_property]
theorem P_105_right_R_31 (prm : R_31.Param.{u}) : P_105.right (R_31 prm) :=
  ⟨inferInstance, fun _ _ hI hJ => R_31.inf_ne_bot_right prm _ _ hI hJ⟩

end

section

namespace R_31

/-- **`R(K, p)` is not a right max ring** (DART `PROP_000148` on the right), for every field `K`
and every separating point `p`: the right module `M = O →₀ Frac K[Λ]` of
`DartLean/Slop/Rings/R_31/NotMax.lean` is nonzero and has no maximal submodule. -/
@[dart_ring_property]
theorem not_P_148_right_R_31 (prm : Param.{u}) : ¬ P_148.right (R_31 prm) := by
  intro h
  obtain ⟨N, hN⟩ := h (NotMax.M prm) (NotMax.nontrivial_M prm)
  exact NotMax.not_isCoatom prm N hN

/-- **`R(K, p)` is not a left max ring**, by `R(K, p)ᵒᵖ ≅ R(K, -p)` (`left_iff_right_neg`). -/
@[dart_ring_property]
theorem not_P_148_left_R_31 (prm : Param.{u}) : ¬ P_148.left (R_31 prm) := fun h =>
  not_P_148_right_R_31 prm.neg ((left_iff_right_neg prm P_148).1 h)

end R_31

end

section

universe u

/-! ### `RING_000031` is Armendariz (`PROP_000155`)

The order `a ≤ b ⟺ a(p) ≤ b(p)` on `G` is left-invariant and (because `p` separates `G`) total
and antisymmetric.  For `f g = 0` in `R[t]`, let `A`, `B` be the unions of the supports of the
coefficients of `f`, `g`, `b₀ = min B` and `a₀ = argmin_{a ∈ A} (a b₀)(p)`.  Then `a₀ b₀` is the
unique minimum of `AB`.  If `a₀ b₀ ∈ T`, its coefficient in `fg` is the product of the nonzero
polynomials `Σ f_i[a₀] tⁱ` and `Σ g_j[b₀] tʲ` of `K[t]` — impossible as `fg = 0`.  So
`a₀ b₀ ∉ T`, hence no `ab` (`a ∈ A`, `b ∈ B`) lies in `T`, and every `f_i g_j = 0`.

-/

namespace R_31

open AnalyticTrans Polynomial

variable {prm : Param.{u}}

/-- `Tcoeff` at a `T`-element of a product along a unique product of the supports. -/
theorem Tcoeff_mul_of_uniqueMul {x y : R_31 prm} {a₀ b₀ : S prm} (hT : a₀ * b₀ ∈ T prm)
    (h : UniqueMul (rep prm x).coeff.support (rep prm y).coeff.support a₀ b₀) :
    Tcoeff (a₀ * b₀) (x * y) = Tcoeff a₀ x * Tcoeff b₀ y := by
  rw [Tcoeff_eq hT (f := rep prm x * rep prm y) (by rw [map_mul, mk_rep, mk_rep]),
    MonoidAlgebra.coeff_mul_mul_of_uniqueMul h]
  rfl

/-- The `K`-polynomial of `a`-coefficients of a polynomial over `R`. -/
noncomputable def coeffPoly (a : S prm) (f : (R_31 prm)[X]) : prm.K[X] :=
  ∑ i ∈ f.support, Polynomial.monomial i (Tcoeff a (f.coeff i))

theorem coeffPoly_coeff {a : S prm} (ha : a ∈ T prm) (f : (R_31 prm)[X]) (i : ℕ) :
    (coeffPoly a f).coeff i = Tcoeff a (f.coeff i) := by
  classical
  simp only [coeffPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hi, Tcoeff_zero ha]

theorem rep_support_nonempty {x : R_31 prm} (hx : x ≠ 0) : (rep prm x).coeff.support.Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  intro h
  apply hx
  rw [← mk_rep prm x, (mk_eq_zero_iff _).2]
  intro t _
  exact Finsupp.notMem_support_iff.1 (h ▸ Finset.notMem_empty t)

end R_31

open R_31 Polynomial in
/-- **`RING_000031` is Armendariz** (`PROP_000155`). -/
@[dart_ring_property]
theorem P_155_R_31 (prm : R_31.Param.{u}) : P_155 (R_31 prm) := by
  classical
  intro f g hfg i j
  by_cases hfi : f.coeff i = 0
  · rw [hfi, zero_mul]
  by_cases hgj : g.coeff j = 0
  · rw [hgj, mul_zero]
  set A : Finset (S prm) := f.support.biUnion fun k => (rep prm (f.coeff k)).coeff.support
  set B : Finset (S prm) := g.support.biUnion fun k => (rep prm (g.coeff k)).coeff.support
  have hAsub : ∀ k ∈ f.support, (rep prm (f.coeff k)).coeff.support ⊆ A := fun k hk =>
    Finset.subset_biUnion_of_mem (fun k => (rep prm (f.coeff k)).coeff.support) hk
  have hBsub : ∀ k ∈ g.support, (rep prm (g.coeff k)).coeff.support ⊆ B := fun k hk =>
    Finset.subset_biUnion_of_mem (fun k => (rep prm (g.coeff k)).coeff.support) hk
  have hi : i ∈ f.support := Polynomial.mem_support_iff.2 hfi
  have hj : j ∈ g.support := Polynomial.mem_support_iff.2 hgj
  have hAne : A.Nonempty := (rep_support_nonempty hfi).mono (hAsub i hi)
  have hBne : B.Nonempty := (rep_support_nonempty hgj).mono (hBsub j hj)
  obtain ⟨b₀, hb₀, hb₀min⟩ := B.exists_min_image valP hBne
  obtain ⟨a₀, ha₀, ha₀min⟩ := A.exists_min_image (fun a => valP (a * b₀)) hAne
  have hle : ∀ a ∈ A, ∀ b ∈ B, valP (a₀ * b₀) ≤ valP (a * b) := by
    intro a ha b hb
    have h1 : valP (a * b₀) ≤ valP (a * b) := by
      rw [valP_mul, valP_mul]
      exact AnalyticTrans.le_iff_le.2 (hb₀min b hb)
    exact (ha₀min a ha).trans h1
  have huniq : UniqueMul A B a₀ b₀ := by
    intro a b ha hb hab
    have hbb : b = b₀ := by
      refine valP_injective (le_antisymm ?_ (hb₀min b hb))
      by_contra hlt
      push Not at hlt
      have h1 : valP (a * b₀) < valP (a * b) := by
        rw [valP_mul, valP_mul]
        exact AnalyticTrans.lt_iff_lt.2 hlt
      have h2 : valP (a₀ * b₀) ≤ valP (a * b₀) := ha₀min a ha
      rw [hab] at h1
      linarith
    subst hbb
    exact ⟨mul_right_cancel' hab, rfl⟩
  by_cases hT : a₀ * b₀ ∈ T prm
  · exfalso
    have ha₀T : a₀ ∈ T prm := by
      by_contra h; exact mul_notMem_T_of_left h b₀ hT
    have hb₀T : b₀ ∈ T prm := by
      by_contra h; exact mul_notMem_T_of_right a₀ h hT
    -- the `a₀ b₀`-coefficient of `f_k g_l`
    have hcoef : ∀ k l, Tcoeff (a₀ * b₀) (f.coeff k * g.coeff l)
        = Tcoeff a₀ (f.coeff k) * Tcoeff b₀ (g.coeff l) := by
      intro k l
      by_cases hk : f.coeff k = 0
      · rw [hk, zero_mul, Tcoeff_zero hT, Tcoeff_zero ha₀T, zero_mul]
      by_cases hl : g.coeff l = 0
      · rw [hl, mul_zero, Tcoeff_zero hT, Tcoeff_zero hb₀T, mul_zero]
      exact Tcoeff_mul_of_uniqueMul hT (huniq.mono (hAsub k (Polynomial.mem_support_iff.2 hk))
        (hBsub l (Polynomial.mem_support_iff.2 hl)))
    have hprod : coeffPoly a₀ f * coeffPoly b₀ g = 0 := by
      ext k
      rw [Polynomial.coeff_mul, Polynomial.coeff_zero]
      have h := congrArg (Tcoeff (a₀ * b₀)) (congrArg (fun q => q.coeff k) hfg)
      simp only [Polynomial.coeff_mul, Polynomial.coeff_zero, Tcoeff_sum hT, Tcoeff_zero hT,
        hcoef] at h
      simpa only [coeffPoly_coeff ha₀T, coeffPoly_coeff hb₀T] using h
    rcases mul_eq_zero.1 hprod with h0 | h0
    · obtain ⟨k, hk, hka⟩ := Finset.mem_biUnion.1 ha₀
      have := congrArg (fun q => q.coeff k) h0
      simp only [coeffPoly_coeff ha₀T, Polynomial.coeff_zero] at this
      exact Finsupp.mem_support_iff.1 hka this
    · obtain ⟨k, hk, hkb⟩ := Finset.mem_biUnion.1 hb₀
      have := congrArg (fun q => q.coeff k) h0
      simp only [coeffPoly_coeff hb₀T, Polynomial.coeff_zero] at this
      exact Finsupp.mem_support_iff.1 hkb this
  · -- no product `ab` lies in `T`
    have hnT : ∀ a ∈ A, ∀ b ∈ B, a * b ∉ T prm := by
      intro a ha b hb habT
      apply hT
      rw [mem_T_iff_valP] at habT ⊢
      exact (hle a ha b hb).trans_lt habT
    rw [← mk_rep prm (f.coeff i), ← mk_rep prm (g.coeff j), ← map_mul, mk_eq_zero_iff]
    intro k hk
    by_contra hne
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1
      (MonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 hne))
    exact hnT a (hAsub i hi ha) b (hBsub j hj hb) hk

end

section

universe u

/-- **`RING_000031` is subdirectly irreducible** (`PROP_000178`): `U = ker aug` is the least
nonzero two-sided ideal (Chatters–Hajarnavis, *Rings with Chain Conditions*, Research Notes in
Mathematics **44**, Pitman (1980), Example 1.36, p. 29: the ideals are `0`, `U`, `R`). -/
@[dart_ring_property]
theorem P_178_R_31 (prm : R_31.Param.{u}) : P_178 (R_31 prm) :=
  ⟨_, R_31.ker_aug_ne_bot, fun _ hJ => R_31.ker_aug_le hJ⟩

end

end DartLean
