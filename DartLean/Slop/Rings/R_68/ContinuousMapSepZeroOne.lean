module

public import DartLean.Slop.Rings.R_68.ContinuousMapCleanZeroDim
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

universe u

/-! # Clopen separation of `{f = 0}` and `{f = 1}` in `C(X, ℝ)`

`SepZeroOne X` says: for every `f ∈ C(X, ℝ)` the fibres `{f = 0}` and `{f = 1}` are separated by a
clopen set.  (Any two disjoint zero sets `Z(a)`, `Z(b)` are such fibres, of
`f = |a| / (|a| + |b|)`, so this is *strong zero-dimensionality* of `X` in the sense of
Gillman–Jerison, *Rings of Continuous Functions*, 16.17.)  For an arbitrary topological space `X`:

* `SepZeroOne X` makes `βX` zero-dimensional
  (`isTopologicalBasis_clopens_stoneCech_of_sepZeroOne`; the argument is the one of
  `R_68.isTopologicalBasis_clopens_stoneCech_of_clean`, which only used the separation);
* `C(X, ℝ)` **von Neumann regular** ⟹ `SepZeroOne X` (`sepZeroOne_of_vnr`): `e = r q` is an
  idempotent supported on `coz q`, `q = (f - 1/2)⁺`;
* `C(X, ℝ)` **coherent** ⟹ `SepZeroOne X` (`sepZeroOne_of_coherent`, lemma CX): with `p = (1/2 - f)⁺`, `q = (f - 1/2)⁺`,
  `ann q = (g₁, …, g_k)` is finitely generated; for `h = ∑ gᵢ²` the function `t = h^{1/4}` lies in
  `ann q`, so `t = ∑ cᵢ gᵢ ≤ A t²` pointwise (`A = ∑ |cᵢ|`), whence `coz h = {1 ≤ A t}` is clopen;
  it contains `{f = 0}` (where `p ∈ ann q` is nonzero) and misses `{f = 1}`;
* `C(X, ℝ)` **UGP** ⟹ `SepZeroOne X` (`sepZeroOne_of_ugp`): with
  `φ = 1 - 2f`, `a = (|φ| - 1/2)⁺`, `s = clamp(2φ)` and `b = s a`, one has `Ra = Rb`, and a unit
  `u` with `a = u b` equals `s = ±1` on `{f = 0} ∪ {f = 1}`, so `{u > 0}` separates.
-/

namespace R_68

open Set TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

/-- Every pair of fibres `{f = 0}`, `{f = 1}` of a real continuous function is separated by a
clopen set. -/
def SepZeroOne (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ f : C(X, ℝ), ∃ U : Set X, IsClopen U ∧ (∀ x, f x = 0 → x ∈ U) ∧ (∀ x, f x = 1 → x ∉ U)

open Classical in
/-- **`SepZeroOne X` makes `βX` zero-dimensional.** -/
theorem isTopologicalBasis_clopens_stoneCech_of_sepZeroOne (h : SepZeroOne X) :
    IsTopologicalBasis {s : Set (StoneCech X) | IsClopen s} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun u hu => hu.isOpen) ?_
  intro p W hpW hW
  obtain ⟨F, hF0, hF1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := p)) hW.isClosed_compl
    (disjoint_singleton_left.mpr (by simpa using hpW))
  have hFp : F p = 0 := hF0 rfl
  have hFc : ∀ q, q ∉ W → F q = 1 := fun q hq => hF1 hq
  set f : C(X, ℝ) := ⟨fun x => max 0 (min 1 (3 * F (stoneCechUnit x) - 1)),
    continuous_const.max (continuous_const.min
      ((continuous_const.mul (F.continuous.comp continuous_stoneCechUnit)).sub
        continuous_const))⟩ with hf
  have hf_small : ∀ x : X, F (stoneCechUnit x) < 1 / 3 → f x = 0 := by
    intro x hx
    have : min 1 (3 * F (stoneCechUnit x) - 1) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
    simp only [hf, ContinuousMap.coe_mk]
    exact max_eq_left this
  have hf_big : ∀ x : X, 2 / 3 < F (stoneCechUnit x) → f x = 1 := by
    intro x hx
    have h1 : min 1 (3 * F (stoneCechUnit x) - 1) = 1 := min_eq_left (by linarith)
    simp only [hf, ContinuousMap.coe_mk, h1]
    exact max_eq_right zero_le_one
  obtain ⟨U, hU, hUA, hUB⟩ := h f
  obtain ⟨V, hV, hVU, hVU'⟩ := R_68.exists_isClopen_stoneCech hU
  refine ⟨V, hV, ?_, ?_⟩
  · have hmem : p ∈ closure (stoneCechUnit '' U) := by
      rw [mem_closure_iff]
      intro O hO hpO
      have hO' : IsOpen (O ∩ F ⁻¹' Iio (1 / 3 : ℝ)) := hO.inter (isOpen_Iio.preimage F.continuous)
      obtain ⟨x, hxO, hxF⟩ := (denseRange_stoneCechUnit (α := X)).exists_mem_open hO'
        ⟨p, hpO, by simp only [Set.mem_preimage, hFp, Set.mem_Iio]; norm_num⟩
      exact ⟨stoneCechUnit x, hxO, ⟨x, hUA x (hf_small x hxF), rfl⟩⟩
    have hsub : closure (stoneCechUnit '' U) ⊆ V :=
      hV.isClosed.closure_subset_iff.mpr (by rintro _ ⟨x, hx, rfl⟩; exact hVU x hx)
    exact hsub hmem
  · intro q hqV
    by_contra hqW
    have hmem : q ∈ closure (stoneCechUnit '' Uᶜ) := by
      rw [mem_closure_iff]
      intro O hO hqO
      have hO' : IsOpen (O ∩ F ⁻¹' Ioi (2 / 3 : ℝ)) := hO.inter (isOpen_Ioi.preimage F.continuous)
      obtain ⟨x, hxO, hxF⟩ := (denseRange_stoneCechUnit (α := X)).exists_mem_open hO'
        ⟨q, hqO, by simp only [Set.mem_preimage, hFc q hqW, Set.mem_Ioi]; norm_num⟩
      exact ⟨stoneCechUnit x, hxO, ⟨x, hUB x (hf_big x hxF), rfl⟩⟩
    have hsub : closure (stoneCechUnit '' Uᶜ) ⊆ Vᶜ :=
      hV.compl.isClosed.closure_subset_iff.mpr (by rintro _ ⟨x, hx, rfl⟩; exact hVU' x hx)
    exact hsub hmem hqV

/-- **Von Neumann regular `C(X, ℝ)` separates.** -/
theorem sepZeroOne_of_vnr (h : ∀ f : C(X, ℝ), ∃ r, f = r * f ^ 2) : SepZeroOne X := by
  intro f
  set q : C(X, ℝ) := ⟨fun x => max 0 (f x - 1 / 2), by fun_prop⟩
  obtain ⟨r, hr⟩ := h q
  have hrx : ∀ x, q x = r x * q x ^ 2 := fun x => by
    simpa using congrArg (fun g : C(X, ℝ) => g x) hr
  have he : IsIdempotentElem (r * q) := by
    change r * q * (r * q) = r * q
    calc r * q * (r * q) = r * (r * q ^ 2) := by ring
      _ = r * q := by rw [← hr]
  refine ⟨{x | (r * q) x = 1}ᶜ, (R_68.isClopen_eq_one he).compl, ?_, ?_⟩
  · intro x hx h1
    have hq : q x = 0 := by simp [q, hx]
    simp [hq] at h1
  · intro x hx hmem
    apply hmem
    have hq : q x = 1 / 2 := by simp only [q, ContinuousMap.coe_mk, hx]; norm_num
    have := hrx x
    rw [hq] at this
    change r x * q x = 1
    rw [hq]
    nlinarith

/-- **UGP `C(X, ℝ)` separates.** -/
theorem sepZeroOne_of_ugp (h : P_157.left C(X, ℝ)) : SepZeroOne X := by
  intro f
  set φ : C(X, ℝ) := ⟨fun x => 1 - 2 * f x, by fun_prop⟩
  set a : C(X, ℝ) := ⟨fun x => max 0 (|φ x| - 1 / 2), by fun_prop⟩
  set s : C(X, ℝ) := ⟨fun x => max (-1) (min 1 (2 * φ x)), by fun_prop⟩
  have hss : s * s * a = a := by
    ext x
    simp only [ContinuousMap.mul_apply, a, s, ContinuousMap.coe_mk]
    rcases le_total (|φ x|) (1 / 2) with h | h
    · rw [max_eq_left (by linarith : |φ x| - 1 / 2 ≤ 0), mul_zero]
    · rcases le_total 0 (φ x) with h' | h'
      · rw [abs_of_nonneg h'] at h
        rw [min_eq_left (by linarith), max_eq_right (by norm_num)]; ring
      · rw [abs_of_nonpos h'] at h
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hspan : {y : C(X, ℝ) | ∃ r, y = r * a} = {y : C(X, ℝ) | ∃ r, y = r * (s * a)} := by
    ext y
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * s, by rw [show r * s * (s * a) = r * (s * s * a) by ring, hss]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * s, by ring⟩
  obtain ⟨u, hu, hua⟩ := h a (s * a) hspan
  have hune := R_68.apply_ne_zero_of_isUnit hu
  have hval : ∀ x, a x = u x * (s x * a x) := fun x => by
    simpa using congrArg (fun g : C(X, ℝ) => g x) hua
  refine ⟨{x | 0 < u x}, ⟨?_, isOpen_lt continuous_const u.continuous⟩, ?_, ?_⟩
  · have : {x | 0 < u x} = {x | 0 ≤ u x} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h (hune x).symm⟩
    rw [this]
    exact isClosed_le continuous_const u.continuous
  · intro x hx
    have h := hval x
    simp only [a, s, φ, ContinuousMap.coe_mk, hx] at h
    norm_num at h
    change 0 < u x
    linarith
  · intro x hx hpos
    have h := hval x
    simp only [a, s, φ, ContinuousMap.coe_mk, hx] at h
    norm_num at h
    change 0 < u x at hpos
    linarith

/-- **Coherent `C(X, ℝ)` separates** (lemma CX). -/
theorem sepZeroOne_of_coherent (h : P_87.left C(X, ℝ)) : SepZeroOne X := by
  intro f
  set p : C(X, ℝ) := ⟨fun x => max 0 (1 / 2 - f x), by fun_prop⟩
  set q : C(X, ℝ) := ⟨fun x => max 0 (f x - 1 / 2), by fun_prop⟩
  have hpq : p * q = 0 := by
    ext x
    simp only [p, q, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.zero_apply]
    rcases le_total (f x) (1 / 2) with h | h
    · rw [max_eq_left (by linarith : f x - 1 / 2 ≤ 0), mul_zero]
    · rw [max_eq_left (by linarith : 1 / 2 - f x ≤ 0), zero_mul]
  set I : Ideal C(X, ℝ) := Ideal.span {q}
  have : Module.FinitePresentation C(X, ℝ) I := h I (Submodule.fg_span_singleton q)
  set l : C(X, ℝ) →ₗ[C(X, ℝ)] I :=
    LinearMap.toSpanSingleton _ _ ⟨q, Ideal.mem_span_singleton_self q⟩
  have hl : Function.Surjective l := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact ⟨c, rfl⟩
  have hker : ∀ y, y ∈ LinearMap.ker l ↔ y * q = 0 := by
    intro y
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← Subtype.coe_inj]
    simp
  obtain ⟨G, hG⟩ := Module.FinitePresentation.fg_ker l hl
  have hGq : ∀ g ∈ G, ∀ x, q x ≠ 0 → g x = 0 := by
    intro g hg x hqx
    have h0 := (hker g).mp (hG ▸ Submodule.subset_span hg)
    have := congrArg (fun k : C(X, ℝ) => k x) h0
    simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, mul_eq_zero] at this
    exact this.resolve_right hqx
  have hspan : ∀ y, y * q = 0 → ∃ c : C(X, ℝ) → C(X, ℝ), ∀ x, y x = ∑ g ∈ G, c g x * g x := by
    intro y hy
    have : y ∈ Submodule.span C(X, ℝ) (G : Set C(X, ℝ)) := hG ▸ (hker y).mpr hy
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp this
    exact ⟨c, fun x => by rw [← hc]; simp⟩
  set H : C(X, ℝ) := ∑ g ∈ G, g * g
  have hH : ∀ x, H x = ∑ g ∈ G, g x * g x := fun x => by simp [H]
  have hH0 : ∀ x, H x = 0 ↔ ∀ g ∈ G, g x = 0 := by
    intro x
    rw [hH, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)]
    simp
  have hgle : ∀ x, ∀ g ∈ G, |g x| ≤ Real.sqrt (H x) := by
    intro x g hg
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [hH, sq]
    exact Finset.single_le_sum (f := fun g : C(X, ℝ) => g x * g x)
      (fun i _ => mul_self_nonneg _) hg
  set t : C(X, ℝ) := ⟨fun x => Real.sqrt (Real.sqrt (H x)), by fun_prop⟩
  have ht2 : ∀ x, t x ^ 2 = Real.sqrt (H x) := fun x => Real.sq_sqrt (Real.sqrt_nonneg _)
  have htq : t * q = 0 := by
    ext x
    simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
    by_cases hqx : q x = 0
    · rw [hqx, mul_zero]
    · have : H x = 0 := (hH0 x).mpr fun g hg => hGq g hg x hqx
      simp [t, this]
  obtain ⟨c, hc⟩ := hspan t htq
  set A : C(X, ℝ) := ∑ g ∈ G, (⟨fun x => |c g x|, (c g).continuous.abs⟩ : C(X, ℝ))
  have hA : ∀ x, A x = ∑ g ∈ G, |c g x| := fun x => by simp [A]
  have htle : ∀ x, t x ≤ A x * t x ^ 2 := by
    intro x
    rw [ht2, hA, hc x, Finset.sum_mul]
    refine Finset.sum_le_sum fun g hg => ?_
    calc c g x * g x ≤ |c g x * g x| := le_abs_self _
      _ = |c g x| * |g x| := abs_mul _ _
      _ ≤ |c g x| * Real.sqrt (H x) := mul_le_mul_of_nonneg_left (hgle x g hg) (abs_nonneg _)
  have htnn : ∀ x, 0 ≤ t x := fun x => Real.sqrt_nonneg _
  have hC : {x | 1 ≤ A x * t x} = {x | 0 < t x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h1
      rcases (htnn x).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at h1
        norm_num at h1
    · intro hpos
      have := htle x
      nlinarith
  have htpos : ∀ x, 0 < t x ↔ H x ≠ 0 := by
    intro x
    have hHnn : 0 ≤ H x := by
      rw [hH]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    simp only [t, ContinuousMap.coe_mk, Real.sqrt_pos]
    exact ⟨ne_of_gt, fun h => lt_of_le_of_ne hHnn (Ne.symm h)⟩
  refine ⟨{x | 1 ≤ A x * t x},
    ⟨isClosed_le continuous_const (A.continuous.mul t.continuous),
      hC ▸ isOpen_lt continuous_const t.continuous⟩, ?_, ?_⟩
  · intro x hx
    rw [hC, Set.mem_ofPred_eq, htpos]
    intro hH0x
    obtain ⟨d, hd⟩ := hspan p hpq
    have hpx : p x = 1 / 2 := by simp only [p, ContinuousMap.coe_mk, hx]; norm_num
    have : p x = 0 := by
      rw [hd x]
      exact Finset.sum_eq_zero fun g hg => by rw [(hH0 x).mp hH0x g hg, mul_zero]
    rw [hpx] at this
    norm_num at this
  · intro x hx hmem
    rw [hC, Set.mem_ofPred_eq, htpos] at hmem
    have hqx : q x ≠ 0 := by simp only [q, ContinuousMap.coe_mk, hx]; norm_num
    exact hmem ((hH0 x).mpr fun g hg => hGq g hg x hqx)

end R_68

end DartLean
