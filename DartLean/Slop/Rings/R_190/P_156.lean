module

public import DartLean.Slop.Rings.R_190.Degree
public import DartLean.Slop.Rings.R_190.MatrixNil
public import DartLean.Slop.Rings.R_190.Opposite
public import DartLean.Slop.RingProperties.P_156.Def

@[expose] public section

namespace DartLean

variable {prm : R_190.Param}

open Polynomial

namespace R_190

/-- **`J(R_190)` is locally nilpotent, in the form McCoy needs**: a finite subset of `J` has a
common nonzero left annihilator (a nonzero product of maximal length of its elements). -/
theorem exists_left_annihilator (s : Finset (R_190 prm)) (hs : ∀ y ∈ s, augQ_190 prm y = 0) :
    ∃ r : (R_190 prm), r ≠ 0 ∧ ∀ y ∈ s, r * y = 0 := by
  classical
  obtain ⟨F, K, hA, hW⟩ := exists_common_W_190 s
  have hy1 : ∀ y ∈ s, y ∈ W_190 prm F K 1 := fun y hy => by
    simpa [hs y hy] using hW y hy
  set N := 2 * (2 ^ K + 2) + 2 with hN
  have key : ∀ k m, N - m = k → 1 ≤ m → ∀ x ∈ W_190 prm F K m, x ≠ 0 →
      ∃ r : (R_190 prm), r ≠ 0 ∧ ∀ y ∈ s, r * y = 0 := by
    intro k
    induction k with
    | zero =>
        intro m hm _ x hx hx0
        rw [W_190_eq_bot prm hA.1 (by omega), Submodule.mem_bot] at hx
        exact absurd hx hx0
    | succ k ih =>
        intro m hm hm1 x hx hx0
        by_cases h : ∀ y ∈ s, x * y = 0
        · exact ⟨x, hx0, h⟩
        · push Not at h
          obtain ⟨y, hy, hxy⟩ := h
          exact ih (m + 1) (by omega) (by omega) _
            (W_190_mul hA hm1 le_rfl hx (hy1 y hy)) hxy
  by_cases h : ∃ y ∈ s, y ≠ 0
  · obtain ⟨y, hy, hy0⟩ := h
    exact key _ 1 rfl le_rfl y (hy1 y hy) hy0
  · push Not at h
    exact ⟨1, one_ne_zero, fun y hy => by rw [one_mul, h y hy]⟩

/-- The `ω`-coordinate of the normal form. -/
noncomputable def ell (ω : Idx190 prm) : (R_190 prm) →+ RatFunc ℚ :=
  (Finsupp.applyAddHom ω).comp (evL_190 prm).toAddMonoidHom

theorem ell_apply (ω : Idx190 prm) (x : (R_190 prm)) : ell ω x = evL_190 prm x ω := rfl

theorem ell_ιR_mul (ω : Idx190 prm) (e : RatFunc ℚ) (x : (R_190 prm)) :
    ell ω (ιR_190 prm e * x) = e * ell ω x := by
  rw [ell_apply, ell_apply, evL_mul_190, rhoR_190_ιR]
  rfl

/-- **Left half.**  If `f g = 0` and some coefficient of `f` is a unit (augmentation
`≠ 0`), then `g = 0`: by induction every coefficient of `g` has letter length `≥ n` for all `n`,
reading off one normal-form coordinate of degree `n` gives a vanishing product in the domain
`ℚ(X)[t]`. -/
theorem eq_zero_of_mul_eq_zero_left {f g : (R_190 prm)[X]} (hfg : f * g = 0)
    (hf : ∃ i, augQ_190 prm (f.coeff i) ≠ 0) : g = 0 := by
  classical
  obtain ⟨i0, hi0⟩ := hf
  set c : (RatFunc ℚ)[X] := f.map (augQ_190 prm) with hc
  have hc0 : c ≠ 0 := fun h =>
    hi0 (by rw [← Polynomial.coeff_map, ← hc, h, Polynomial.coeff_zero])
  set f' := f - c.map (ιR_190 prm) with hf'
  have hf'J : ∀ j, augQ_190 prm (f'.coeff j) = 0 := by
    intro j
    rw [hf', Polynomial.coeff_sub, Polynomial.coeff_map, hc, Polynomial.coeff_map, map_sub,
      augQ_190_ιR, sub_self]
  have hcg : c.map (ιR_190 prm) * g = -(f' * g) := by
    rw [hf', sub_mul, hfg]; abel
  have key : ∀ n, ∀ i, g.coeff i ∈ F190 prm n := by
    intro n
    induction n with
    | zero => intro i; rw [F190_zero]; trivial
    | succ n ih =>
        intro i
        rw [mem_F190, mem_DegSub190]
        intro ω hω
        by_contra hlt
        have hge := (mem_DegSub190 prm).mp ((mem_F190 prm).mp (ih i)) ω hω
        have heq : deg190 prm ω = n := by omega
        set P : (RatFunc ℚ)[X] := ∑ j ∈ g.support, monomial j (ell ω (g.coeff j)) with hP
        have hPc : ∀ k, P.coeff k = ell ω (g.coeff k) := by
          intro k
          rw [hP, Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
          rw [Finset.sum_ite_eq']
          split_ifs with hk
          · rfl
          · rw [Polynomial.notMem_support_iff.mp hk, map_zero]
        have hcP : c * P = 0 := by
          ext k
          rw [Polynomial.coeff_mul, Polynomial.coeff_zero]
          have h1 : (c.map (ιR_190 prm) * g).coeff k ∈ F190 prm (n + 1) := by
            rw [hcg, Polynomial.coeff_neg]
            refine neg_mem ?_
            rw [Polynomial.coeff_mul]
            exact Submodule.sum_mem _ fun x _ => mul_mem_F190_succ (hf'J x.1) (ih x.2)
          have h2 : ell ω ((c.map (ιR_190 prm) * g).coeff k) = 0 := by
            rw [ell_apply]
            by_contra hne
            have := (mem_DegSub190 prm).mp ((mem_F190 prm).mp h1) ω (Finsupp.mem_support_iff.mpr hne)
            omega
          rw [Polynomial.coeff_mul, map_sum] at h2
          rw [← h2]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hPc, Polynomial.coeff_map (f := ιR_190 prm), ell_ιR_mul]
        have hP0 : P = 0 := (mul_eq_zero.mp hcP).resolve_left hc0
        have := hPc i
        rw [hP0, Polynomial.coeff_zero, ell_apply] at this
        exact (Finsupp.mem_support_iff.mp hω) this.symm
  ext i
  rw [Polynomial.coeff_zero]
  exact eq_zero_of_forall_mem_F190 fun n => key n i

/-- `rev_190` as an additive map. -/
noncomputable def revAdd (prm : R_190.Param) : (R_190 prm) →+ (R_190 prm) where
  toFun := rev_190
  map_zero' := rev_190_zero prm
  map_add' := rev_190_add

/-- Coefficientwise reversal of a polynomial (an anti-endomorphism, since `t` is central). -/
noncomputable def revPoly (f : (R_190 prm)[X]) : (R_190 prm)[X] :=
  ∑ i ∈ f.support, monomial i (rev_190 (f.coeff i))

theorem revPoly_coeff (f : (R_190 prm)[X]) (n : ℕ) : (revPoly f).coeff n = rev_190 (f.coeff n) := by
  classical
  rw [revPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hn, rev_190_zero]

theorem revPoly_mul (f g : (R_190 prm)[X]) : revPoly g * revPoly f = revPoly (f * g) := by
  ext k
  rw [Polynomial.coeff_mul, revPoly_coeff, Polynomial.coeff_mul]
  change _ = revAdd prm _
  rw [map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [revAdd, revPoly_coeff, rev_190_mul]

theorem augQ_rev_ne_zero {x : (R_190 prm)} (hx : augQ_190 prm x ≠ 0) : augQ_190 prm (rev_190 x) ≠ 0 := by
  obtain ⟨u, rfl⟩ := isUnit_of_augQ_ne_zero_190 hx
  have h : rev_190 (u : (R_190 prm)) * rev_190 (↑u⁻¹ : (R_190 prm)) = 1 := by
    rw [← rev_190_mul, u.inv_mul, rev_190_one]
  intro h0
  have := congrArg (augQ_190 prm) h
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

/-- **Right half**, by reversal. -/
theorem eq_zero_of_mul_eq_zero_right {f g : (R_190 prm)[X]} (hfg : f * g = 0)
    (hg : ∃ j, augQ_190 prm (g.coeff j) ≠ 0) : f = 0 := by
  obtain ⟨j, hj⟩ := hg
  have h0 : revPoly g * revPoly f = 0 := by
    rw [revPoly_mul, hfg]
    ext n; rw [revPoly_coeff]; simp
  have hrf := eq_zero_of_mul_eq_zero_left h0 ⟨j, by rw [revPoly_coeff]; exact augQ_rev_ne_zero hj⟩
  ext n
  have := revPoly_coeff f n
  rw [hrf, Polynomial.coeff_zero] at this
  rw [Polynomial.coeff_zero, ← rev_190_rev (f.coeff n), ← this, rev_190_zero]

end R_190

open R_190 in
/-- **`PROP_000156` (McCoy) holds on the left for `RING_000190`** (Rowen's ring).  If `f g = 0`
with `f, g ≠ 0`, no coefficient of `g` can be a unit (by `eq_zero_of_mul_eq_zero_left` and `_right`,
via the letter-length grading of the normal form and reversal), so all coefficients of `g` lie in
the locally nilpotent `J`, and a nonzero product of maximal length of them kills them all on the
left. -/
@[dart_ring_property]
theorem P_156_left_R_190 (prm : R_190.Param) : P_156.left (R_190 prm) := by
  classical
  intro f g hf hg hfg
  by_cases hB : ∃ j, augQ_190 prm (g.coeff j) ≠ 0
  · exact absurd (eq_zero_of_mul_eq_zero_right hfg hB) hf
  push Not at hB
  obtain ⟨r, hr0, hr⟩ := exists_left_annihilator (g.support.image g.coeff)
    (fun y hy => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy; exact hB j)
  refine ⟨r, hr0, ?_⟩
  ext j
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
  by_cases hj : j ∈ g.support
  · exact hr _ (Finset.mem_image_of_mem _ hj)
  · rw [Polynomial.notMem_support_iff.mp hj, mul_zero]

/-- **`PROP_000156` (McCoy) holds on the right for `RING_000190`**, by the anti-automorphism
`opEquiv_190 : R_190 ≃+* R_190ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem P_156_right_R_190 (prm : R_190.Param) : P_156.right (R_190 prm) :=
  P_156.well_defined (opEquiv_190 prm) (P_156_left_R_190 prm)

end DartLean
