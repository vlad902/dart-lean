module

public import DartLean.Slop.Rings.R_68.NonMinimalPrime
public import DartLean.Slop.Dimension.MinimalPrimeChainTop
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_68.Def
public import DartLean.Slop.Rings.R_68.Cardinality
public import DartLean.Slop.Rings.R_130.ContinuousMapWeakGlobalDim
public import DartLean.Slop.Dimension.PrincipalIdealNotFlat
public import DartLean.Slop.Dimension.WeakGlobalDimPrincipalFlat
public import Mathlib.RingTheory.Bezout
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-! # Dimensions of the real function rings in the R_68 family -/

namespace DartLean

universe u

/-- **`DIM_000001` for `RING_000068`: classical Krull dimension `∞`**, for every parameter.
Some minimal prime of `C(X, ℝ)` lies strictly below another prime (`R_68.exists_minimalPrimes_lt`:
otherwise `C(X)` would be von Neumann regular and `X` would separate zero sets by clopens, making
`βX` zero-dimensional), and in `C(X, ℝ)` no prime covers a minimal prime, so there is an infinite
descending chain of primes (`CXPrime.ringKrullDim_eq_top_of_lt`; Gillman–Jerison, *Rings of
Continuous Functions*, 14.8–14.9). -/
@[dart_ring_fact]
theorem R_68_krullDim_eq (prm : R_68.Param.{u}) :
    ringClassicalKrullDim (R_68 prm) = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  obtain ⟨P, hP, Q, hQ, hlt⟩ := R_68.exists_minimalPrimes_lt prm
  exact CXPrime.ringKrullDim_eq_top_of_lt hP hQ hlt

end DartLean

section

/-! ## Cardinality -/

open Cardinal TopologicalSpace

namespace DartLean

universe u

/-- For an infinite compact Hausdorff space, the cardinality of its real function space
is the countable power of its topological weight. -/
theorem mk_continuousMap_real_eq_topologicalWeight_power (K : Type u)
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K] :
    #C(K, ℝ) = topologicalWeight K ^ ℵ₀ := by
  have : Nonempty K := Infinite.nonempty K
  apply le_antisymm (mk_continuousMap_real_le_topologicalWeight_power
    (aleph0_le_topologicalWeight K))
  obtain ⟨D, hD, hpow⟩ := exists_dense_mk_power_le (E := C(K, ℝ))
  exact (power_le_power_right (topologicalWeight_le_mk_dense_continuousMap hD)).trans hpow

/-- **DIM_000003 for RING_000068.** The cardinality of C(X, ℝ) is w(βX)^ℵ₀,
where w is the least cardinality of a topological basis. Admissibility forces βX to be
infinite, since a finite Hausdorff space is discrete and has a clopen basis. -/
@[dart_ring_fact]
theorem R_68_card_eq (prm : R_68.Param.{u}) :
    #(R_68 prm) = topologicalWeight (StoneCech prm.X) ^ ℵ₀ := by
  have : Infinite (StoneCech prm.X) := by
    by_contra! h
    have : Finite (StoneCech prm.X) := h
    have : DiscreteTopology (StoneCech prm.X) := inferInstance
    apply prm.beta_not_zeroDim
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => IsClopen.isOpen hs) ?_
    intro x U hx _
    exact ⟨{x}, ⟨isClosed_discrete _, isOpen_discrete _⟩, Set.mem_singleton x,
      Set.singleton_subset_iff.2 hx⟩
  change #C(prm.X, ℝ) = _
  rw [mk_continuousMap_real_stoneCech, mk_continuousMap_real_eq_topologicalWeight_power]

end DartLean

end

/-! ## Weak global dimension

Complete separation of disjoint cozero sets makes the Stone–Čech map from each cozero
subspace into the compactification of the ambient space injective. Tietze extension then
extends the bounded coefficients used to generate each two-generated ideal by
`√(f² + g²)`. The same separation condition gives the annihilator criterion for flatness
of principal ideals.
-/

namespace DartLean.R_68

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- Any two disjoint cozero sets are completely separated. -/
def SeparatesDisjointCozero (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ a b : C(X, ℝ), (∀ x, a x = 0 ∨ b x = 0) →
    ∃ c : C(X, ℝ), (∀ x, a x ≠ 0 → c x = 0) ∧ (∀ x, b x ≠ 0 → c x = 1)

/-- Multiplying by the absolute value of the defining function permits extension by zero. -/
private noncomputable def extendByZero (d : C(X, ℝ))
    (v : C({x | d x ≠ 0}, ℝ)) (hv : ∀ x, |v x| ≤ 1) : C(X, ℝ) := by
  classical
  let w (x : X) := if hx : d x ≠ 0 then |d x| * v ⟨x, hx⟩ else 0
  refine ⟨w, continuous_iff_continuousAt.mpr fun x => ?_⟩
  by_cases hx : d x ≠ 0
  · have ho : IsOpen {y | d y ≠ 0} := isOpen_ne_fun d.continuous continuous_const
    apply (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt (ho.mem_nhds hx)
    have he : (fun y : {y | d y ≠ 0} => w y) = fun y => |d y.val| * v y := by
      funext y
      exact dite_eq_left y.property
    rw [show {y | d y ≠ 0}.domRestrict w = _ from he]
    exact (d.continuous.comp continuous_subtypeVal).abs.mul v.continuous
  · have hx0 : d x = 0 := not_ne_iff.mp hx
    have hw : w x = 0 := dite_eq_right hx
    change Filter.Tendsto w (𝓝 x) (𝓝 (w x))
    rw [hw, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun y => |d y|) (fun _ => dist_nonneg) ?_ ?_
    · intro y
      rw [Real.dist_eq, sub_zero]
      by_cases hy : d y ≠ 0
      · rw [show w y = _ from dite_eq_left hy, abs_mul, abs_abs]
        simpa using mul_le_mul_of_nonneg_left (hv ⟨y, hy⟩) (abs_nonneg (d y))
      · rw [show w y = 0 from dite_eq_right hy, abs_zero]
        exact abs_nonneg _
    · have hd : Filter.Tendsto (fun y => |d y|) (𝓝 x) (𝓝 |d x|) :=
        d.continuous.abs.continuousAt
      simpa only [hx0, abs_zero] using hd

private theorem eq_on_open_of_dense {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {i : Y → Z} (hi : DenseRange i) {U : Set Z} (hU : IsOpen U)
    {k : C(Z, ℝ)} {r : ℝ} (h : ∀ y, i y ∈ U → k (i y) = r) :
    ∀ z ∈ U, k z = r := by
  intro z hz
  by_contra hn
  obtain ⟨y, hy, hy'⟩ := hi.exists_mem_open
    (hU.inter (isOpen_ne_fun k.continuous continuous_const)) ⟨z, hz, hn⟩
  exact hy' (h y hy)

/-- The Stone–Čech map induced by the inclusion of a cozero set is a closed embedding. -/
private theorem cozero_stoneCech_embedding (h : SeparatesDisjointCozero X) (d : C(X, ℝ)) :
    IsClosedEmbedding
      (stoneCechExtend (continuous_stoneCechUnit.comp
        (continuous_subtypeVal : Continuous (Subtype.val : {x | d x ≠ 0} → X)))) := by
  let S := {x | d x ≠ 0}
  let he : Continuous (fun x : S => stoneCechUnit x.val) :=
    continuous_stoneCechUnit.comp continuous_subtypeVal
  let e := stoneCechExtend he
  change IsClosedEmbedding e
  have hunit (x : S) : e (stoneCechUnit x) = stoneCechUnit x.val :=
    stoneCechExtend_stoneCechUnit he x
  have hec : Continuous e := continuous_stoneCechExtend he
  apply hec.isClosedEmbedding
  intro p q hpq
  by_contra hn
  obtain ⟨F, hFp, hFq, hF⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := p)) (isClosed_singleton (x := q))
    (disjoint_singleton.mpr hn)
  let f : C(S, ℝ) := F.comp ⟨stoneCechUnit, continuous_stoneCechUnit⟩
  let a : C(S, ℝ) := ⟨fun x => max 0 (1 / 3 - f x), by fun_prop⟩
  let b : C(S, ℝ) := ⟨fun x => max 0 (f x - 2 / 3), by fun_prop⟩
  have ha (x : S) : a x ≠ 0 ↔ f x < 1 / 3 := by
    change max 0 (1 / 3 - f x) ≠ 0 ↔ _
    rw [← (le_max_left (0 : ℝ) _).lt_iff_ne']
    simp
  have hb (x : S) : b x ≠ 0 ↔ 2 / 3 < f x := by
    change max 0 (f x - 2 / 3) ≠ 0 ↔ _
    rw [← (le_max_left (0 : ℝ) _).lt_iff_ne']
    simp
  have habs (x : S) : 0 ≤ f x ∧ f x ≤ 1 := hF (stoneCechUnit x)
  have habsa (x : S) : |a x| ≤ 1 := by
    change |max 0 (1 / 3 - f x)| ≤ 1
    rw [abs_of_nonneg (le_max_left _ _), max_le_iff]
    exact ⟨by norm_num, by linarith [(habs x).1]⟩
  have habsb (x : S) : |b x| ≤ 1 := by
    change |max 0 (f x - 2 / 3)| ≤ 1
    rw [abs_of_nonneg (le_max_left _ _), max_le_iff]
    exact ⟨by norm_num, by linarith [(habs x).2]⟩
  classical
  obtain ⟨c, hc0, hc1⟩ := h (extendByZero d a habsa) (extendByZero d b habsb) (by
    intro x
    by_cases hx : d x ≠ 0
    · change dite _ _ _ = 0 ∨ dite _ _ _ = 0
      rw [dite_eq_left hx, dite_eq_left hx]
      by_contra! hab
      have hlt := (ha ⟨x, hx⟩).mp (right_ne_zero_of_mul hab.1)
      have hgt := (hb ⟨x, hx⟩).mp (right_ne_zero_of_mul hab.2)
      linarith
    · exact Or.inl (dite_eq_right hx))
  let c' : C(X, Set.Icc (0 : ℝ) 1) :=
    ⟨fun x => ⟨max 0 (min 1 (c x)), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩, by fun_prop⟩
  let k : C(StoneCech S, ℝ) :=
    ⟨fun z => (stoneCechExtend c'.continuous (e z)).val,
      continuous_subtypeVal.comp ((continuous_stoneCechExtend c'.continuous).comp hec)⟩
  have hk (x : S) : k (stoneCechUnit x) = max 0 (min 1 (c x)) := by
    change (stoneCechExtend c'.continuous (e (stoneCechUnit x))).val = _
    rw [hunit, stoneCechExtend_stoneCechUnit]
    rfl
  have hp : k p = 0 := eq_on_open_of_dense denseRange_stoneCechUnit
    (isOpen_lt F.continuous (continuous_const (y := (1 / 3 : ℝ)))) (fun x hx => by
      have hax : extendByZero d a habsa x ≠ 0 := by
        change dite _ _ _ ≠ 0
        rw [dite_eq_left (show d x ≠ 0 from x.property)]
        exact mul_ne_zero (abs_ne_zero.mpr x.property) ((ha x).mpr hx)
      rw [hk, hc0 x hax]
      norm_num) p (by change F p < 1 / 3; rw [hFp rfl]; norm_num)
  have hq : k q = 1 := eq_on_open_of_dense denseRange_stoneCechUnit
    (isOpen_lt (continuous_const (y := (2 / 3 : ℝ))) F.continuous) (fun x hx => by
      have hbx : extendByZero d b habsb x ≠ 0 := by
        change dite _ _ _ ≠ 0
        rw [dite_eq_left (show d x ≠ 0 from x.property)]
        exact mul_ne_zero (abs_ne_zero.mpr x.property) ((hb x).mpr hx)
      rw [hk, hc1 x hbx]
      norm_num) q (by change 2 / 3 < F q; rw [hFq rfl]; norm_num)
  have : k p = k q := congrArg (fun z => (stoneCechExtend c'.continuous z).val) hpq
  exact zero_ne_one (hp.symm.trans (this.trans hq))

private theorem extend_cozero (h : SeparatesDisjointCozero X) (d : C(X, ℝ))
    (f : C({x | d x ≠ 0}, Set.Icc (-1 : ℝ) 1)) :
    ∃ g : C(X, ℝ), ∀ x : {x | d x ≠ 0}, g x = (f x).val := by
  have he := cozero_stoneCech_embedding h d
  let F : C(StoneCech {x | d x ≠ 0}, ℝ) :=
    ⟨fun z => (stoneCechExtend f.continuous z).val,
      continuous_subtypeVal.comp (continuous_stoneCechExtend f.continuous)⟩
  obtain ⟨G, hG⟩ := F.exists_extension he
  refine ⟨G.comp ⟨stoneCechUnit, continuous_stoneCechUnit⟩, fun x => ?_⟩
  have hx := congrArg (fun k : C(StoneCech {x | d x ≠ 0}, ℝ) => k (stoneCechUnit x)) hG
  simpa [F, ContinuousMap.comp_apply, stoneCechExtend_stoneCechUnit] using hx

private theorem exists_mul_eq_of_abs_le (h : SeparatesDisjointCozero X) (d f : C(X, ℝ))
    (hle : ∀ x, |f x| ≤ |d x|) : ∃ g : C(X, ℝ), ∀ x, g x * d x = f x := by
  let S := {x | d x ≠ 0}
  let r : C(S, Set.Icc (-1 : ℝ) 1) := ⟨fun x => ⟨f x / d x, by
    have hd : d x ≠ 0 := x.property
    apply abs_le.mp
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hd), one_mul]
    exact hle x⟩, by
      apply Continuous.subtype_mk
      exact (f.continuous.comp continuous_subtypeVal).div
        (d.continuous.comp continuous_subtypeVal) (fun x => x.property)⟩
  obtain ⟨g, hg⟩ := extend_cozero h d r
  refine ⟨g, fun x => ?_⟩
  by_cases hx : d x = 0
  · have hf : |f x| ≤ 0 := by simpa only [hx, abs_zero] using hle x
    rw [hx, mul_zero, abs_eq_zero.mp (le_antisymm hf (abs_nonneg _))]
  · have he : g x = f x / d x := hg ⟨x, hx⟩
    rw [he, div_mul_cancel₀ _ hx]

private theorem isBezout_of_separatesDisjointCozero (h : SeparatesDisjointCozero X) :
    IsBezout C(X, ℝ) := by
  apply IsBezout.iff_span_pair_isPrincipal.mpr
  intro f g
  let d : C(X, ℝ) := ⟨fun x => Real.sqrt (f x ^ 2 + g x ^ 2), by fun_prop⟩
  have hd (x : X) : d x ^ 2 = f x ^ 2 + g x ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hdf (x : X) : |f x| ≤ |d x| := by
    rw [← sq_le_sq, hd]
    linarith [sq_nonneg (g x)]
  have hdg (x : X) : |g x| ≤ |d x| := by
    rw [← sq_le_sq, hd]
    linarith [sq_nonneg (f x)]
  obtain ⟨r, hr⟩ := exists_mul_eq_of_abs_le h d f hdf
  obtain ⟨s, hs⟩ := exists_mul_eq_of_abs_le h d g hdg
  have he : r * f + s * g = d := by
    ext x
    change r x * f x + s x * g x = d x
    by_cases hz : d x = 0
    · simp [← hr x, ← hs x, hz]
    · apply mul_right_cancel₀ hz
      calc
        (r x * f x + s x * g x) * d x = f x ^ 2 + g x ^ 2 := by
          rw [add_mul, mul_right_comm (r x), mul_right_comm (s x), hr x, hs x]
          ring
        _ = d x * d x := by rw [← hd x, pow_two]
  refine ⟨⟨d, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)⟩⟩
  · intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.mem_span_singleton'.mpr ⟨r, ContinuousMap.ext hr⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨s, ContinuousMap.ext hs⟩
  · intro z hz
    obtain rfl := mem_singleton_iff.mp hz
    rw [← he]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- The weak global dimension bound for continuous real functions characterizes complete
separation of disjoint cozero sets. -/
theorem weakGlobalDim_le_one_iff (X : Type*) [TopologicalSpace X] :
    DartLean.weakGlobalDim C(X, ℝ) ≤ 1 ↔ SeparatesDisjointCozero X := by
  constructor
  · intro hw a b hab
    have hab' : a * b = 0 := by
      ext x
      exact mul_eq_zero.mpr (hab x)
    obtain ⟨c, hac, hcb⟩ := PrincipalNotFlat.exists_of_isFlat_span_singleton
      (isFlat_ideal_of_weakGlobalDim_le_one hw _) hab'
    refine ⟨c, fun x hx => ?_, fun x hx => ?_⟩
    · have hh : a x * c x = 0 := congrArg (fun f : C(X, ℝ) => f x) hac
      exact (mul_eq_zero.mp hh).resolve_left hx
    · have hh : c x * b x = b x := congrArg (fun f : C(X, ℝ) => f x) hcb
      exact mul_right_cancel₀ hx (by simpa only [one_mul] using hh)
  · intro h
    let := isBezout_of_separatesDisjointCozero h
    apply WeakGlobalDimPrincipalFlat.weakGlobalDim_le_one_of_isBezout_of_pf
    intro b a hab
    have hab' (x : X) : a x = 0 ∨ b x = 0 :=
      mul_eq_zero.mp (congrArg (fun f : C(X, ℝ) => f x) hab)
    obtain ⟨c, hca, hcb⟩ := h a b hab'
    refine ⟨c, ?_, ?_⟩
    · ext x
      change a x * c x = 0
      by_cases hx : a x = 0
      · rw [hx, zero_mul]
      · rw [hca x hx, mul_zero]
    · ext x
      change c x * b x = b x
      by_cases hx : b x = 0
      · rw [hx, mul_zero]
      · rw [hcb x hx, one_mul]

open Classical in
/-- The weak global dimension is one when the disjoint cozero sets are completely separated
and two otherwise. -/
@[dart_ring_fact]
theorem _root_.DartLean.R_68_weakGlobalDim_eq (prm : Param) :
    DartLean.weakGlobalDim (R_68 prm) = if SeparatesDisjointCozero prm.X then 1 else 2 := by
  by_cases h : SeparatesDisjointCozero prm.X
  · rw [ite_eq_left h]
    apply DartLean.weakGlobalDim_eq_one
    · exact (weakGlobalDim_le_one_iff prm.X).mpr h
    · intro hz
      have hv := (DartLean.weakGlobalDim_eq_zero_iff (R_68 prm)).mp hz
      apply not_sepZeroOne prm
      apply sepZeroOne_of_vnr
      intro f
      obtain ⟨r, hr⟩ := hv f
      exact ⟨r, by rw [pow_two, ← mul_assoc, mul_comm r f]; exact hr⟩
  · rw [ite_eq_right h]
    exact le_antisymm (DartLean.R_130.weakGlobalDim_le_two prm.X)
      (DartLean.two_le_of_not_le_one fun hw => h ((weakGlobalDim_le_one_iff prm.X).mp hw))

end DartLean.R_68
