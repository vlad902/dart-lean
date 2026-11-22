module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Localization.AsSubring

@[expose] public section

namespace DartLean

open Module Polynomial

/-! # Finiteness of integral closures from local data plus interpolation

Let `A` be a domain with fraction field `K` and `O : ι → Subalgebra A K` a family of
intermediate rings ("localizations at points") such that

1. every `O s` is a principal ideal domain;
2. `⋂ s, O s = A` (`hinter`);
3. **interpolation**: for every nonzero `d : A` and every choice of local elements `x s ∈ O s`
   there is a global `a : A` with `a - x s ∈ d • O s` for every `s` (`hinterp`).

Then for every finite separable extension `L / K` the integral closure of `A` in `L` is a finite
`A`-module (`finite_integralClosure_of_local`).  In particular `A` is N-2 (Japanese) in
characteristic `0`.  The model case is the ring of entire functions, with `O s` the localization
at the point `s ∈ ℂ` and interpolation the Mittag-Leffler theorem
(`DartLean/Slop/Rings/R_37/EntireLocal.lean`).

Proof sketch.  `A` is integrally closed, and integrality over `A` can be tested over every `O s`
(minimal polynomials over the integrally closed `O s` have coefficients in `O s`).  The integral
closure `B` sits inside the trace-dual lattice `span_A (range w)`; pick `d ≠ 0` with
`d • w i ∈ B`.  Over each PID `O s` the module `span_{O s} B` is free of rank `≤ n`, with basis
`p_s`.  Interpolating the `w`-coordinates of the `p_s j` gives global elements `γ j`, which lie in
`B` by the local criterion; interpolating local coefficients shows every `β ∈ B` lies in
`span_A {γ j} + span_A {d • w i}` up to an element whose coordinates lie in `d • O s` for every
`s`, hence (by 2) in `span_A {d • w i}`.
-/

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]

/-- Membership in the range of `algebraMap (O) K` for a subalgebra `O` is membership in `O`. -/
theorem Subalgebra.mem_range_algebraMap_iff (O : Subalgebra A K) {x : K} :
    x ∈ (algebraMap O K).range ↔ x ∈ O :=
  ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

variable [IsFractionRing A K]

section Local

variable {L : Type*} [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- Coordinates (in a `K`-basis) of an element of the `R`-span of the basis lie in `R`. -/
theorem Basis.repr_mem_range_of_mem_span {R : Type*} [CommRing R] [Algebra R K] [Module R L]
    [IsScalarTower R K L] {ι : Type*} (w : Basis ι K L) {v : L}
    (hv : v ∈ Submodule.span R (Set.range w)) (i : ι) :
    w.repr v i ∈ (algebraMap R K).range := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      classical
      rw [w.repr_self, Finsupp.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul r x _ hx =>
      rw [← algebraMap_smul K r x, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_mem ⟨r, rfl⟩ hx

/-- **Local generators.**  Over a PID `R` between `A` and `K`, the `R`-span of a subset `B` of
the lattice `span_A (range w)` is spanned by `card ι` of its own elements. -/
theorem exists_local_generators (R : Subalgebra A K) [IsPrincipalIdealRing R] {ι : Type*}
    [Fintype ι] (w : Basis ι K L) {B : Set L} (hB : B ⊆ Submodule.span A (Set.range w)) :
    ∃ p : Fin (Fintype.card ι) → L, (∀ j, p j ∈ Submodule.span R B) ∧
      Submodule.span R B ≤ Submodule.span R (Set.range p) := by
  classical
  have hle : Submodule.span R B ≤ Submodule.span R (Set.range w) := by
    rw [Submodule.span_le]
    exact hB.trans (Submodule.span_le_restrictScalars A R _)
  have hli : LinearIndependent R w :=
    (LinearIndependent.iff_fractionRing R K).mpr w.linearIndependent
  obtain ⟨k, bP⟩ := Submodule.basisOfPidOfLESpan hli hle
  have hk : k ≤ Fintype.card ι := by
    simpa using (Basis.span hli).card_le_card_of_le hle bP
  refine ⟨fun j => if h : j.val < k then (bP ⟨j, h⟩ : L) else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact (bP _).property
    · exact zero_mem _
  · intro β hβ
    have h := congrArg Subtype.val (bP.sum_repr ⟨β, hβ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Fin.castLE hk m, ?_⟩)
    simp [m.isLt]

end Local

section Abstract

variable {ι : Type*} (O : ι → Subalgebra A K) [∀ s, IsPrincipalIdealRing (O s)]

/-- `A` is integrally closed if it is the intersection of the PIDs `O s`. -/
theorem isIntegrallyClosed_of_iInf_pid
    (hinter : ∀ x : K, (∀ s, x ∈ O s) → x ∈ (algebraMap A K).range) :
    IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff K]
  intro x hx
  exact hinter x fun s => (Subalgebra.mem_range_algebraMap_iff (O s)).mp
    (IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := O s)))

variable {L : Type*} [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- **Integrality is local.**  An element of an algebraic extension `L` of `K` that is integral
over every `O s` is integral over `A = ⋂ s, O s`. -/
theorem isIntegral_of_forall_isIntegral [Algebra.IsIntegral K L]
    (hinter : ∀ x : K, (∀ s, x ∈ O s) → x ∈ (algebraMap A K).range)
    {β : L} (hβ : ∀ s, IsIntegral (O s) β) : IsIntegral A β := by
  have hK : IsIntegral K β := Algebra.IsIntegral.isIntegral β
  have hlift : minpoly K β ∈ lifts (algebraMap A K) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine hinter _ fun s => ?_
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K (hβ s), coeff_map]
    exact ((minpoly (O s) β).coeff n).property
  obtain ⟨q, hq, -, hmon⟩ := lifts_and_natDegree_eq_and_monic hlift (minpoly.monic hK)
  refine ⟨q, hmon, ?_⟩
  rw [IsScalarTower.algebraMap_eq A K L, ← eval₂_map, hq]
  exact minpoly.aeval K β

/-- **Finiteness of the integral closure from local PIDs plus interpolation.**  If `A` is the
intersection of a family of PIDs `O s ⊆ K = Frac A` and admits interpolation modulo every nonzero
`d` against the `O s`, then the integral closure of `A` in any finite separable extension of `K`
is a finite `A`-module. -/
theorem finite_integralClosure_of_local [IsDomain A]
    (hinter : ∀ x : K, (∀ s, x ∈ O s) → x ∈ (algebraMap A K).range)
    (hinterp : ∀ d : A, d ≠ 0 → ∀ x : ι → K, (∀ s, x s ∈ O s) →
      ∃ a : A, ∀ s, ∃ y ∈ O s, algebraMap A K a - x s = algebraMap A K d * y)
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Module.Finite A (integralClosure A L) := by
  classical
  have := isIntegrallyClosed_of_iInf_pid O hinter
  obtain ⟨S, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A K L
  set w := (Algebra.traceForm K L).dualBasis (traceForm_nondegenerate K L) b
  let B : Set L := {β | IsIntegral A β}
  -- The integral closure lies in the trace-dual lattice.
  have hBw : B ⊆ Submodule.span A (Set.range w) := fun β hβ =>
    IsIntegralClosure.range_le_span_dualBasis (integralClosure A L) b hb ⟨⟨β, hβ⟩, rfl⟩
  have hBwO : ∀ s, Submodule.span (O s) B ≤ Submodule.span (O s) (Set.range w) := fun s => by
    rw [Submodule.span_le]
    exact hBw.trans (Submodule.span_le_restrictScalars A (O s) _)
  -- A common denominator `d` for the dual basis.
  obtain ⟨d, hd0, hd⟩ := exists_integral_multiples A K (Finset.univ.image w)
  have hdw : ∀ i, IsIntegral A (d • w i) := fun i =>
    hd _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hdK : algebraMap A K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hd0
  have hsmul_d : ∀ (c : K) i, c • (d • w i) = (c * algebraMap A K d) • w i := fun c i => by
    rw [← algebraMap_smul K d (w i), smul_smul]
  -- Local generators.
  have hloc : ∀ s, ∃ p : Fin (Fintype.card S) → L, (∀ j, p j ∈ Submodule.span (O s) B) ∧
      Submodule.span (O s) B ≤ Submodule.span (O s) (Set.range p) :=
    fun s => exists_local_generators (O s) w hBw
  choose p hpB hpspan using hloc
  have hspanInt : ∀ s, ∀ v ∈ Submodule.span (O s) B, IsIntegral (O s) v := fun s v hv =>
    (Submodule.span_le (p := Subalgebra.toSubmodule (integralClosure (O s) L)).mpr
      (by intro β hβ; exact IsIntegral.tower_top (A := O s) (show IsIntegral A β from hβ))) hv
  have hpcoord : ∀ s j i, w.repr (p s j) i ∈ O s := fun s j i =>
    (Subalgebra.mem_range_algebraMap_iff (O s)).mp
      (Basis.repr_mem_range_of_mem_span w (hBwO s (hpB s j)) i)
  -- Interpolate the coordinates of the local generators.
  have hG : ∀ j i, ∃ g : A, ∀ s, ∃ y ∈ O s,
      algebraMap A K g - w.repr (p s j) i = algebraMap A K d * y :=
    fun j i => hinterp d hd0 _ fun s => hpcoord s j i
  choose G hG using hG
  let γ : Fin (Fintype.card S) → L := fun j => ∑ i, G j i • w i
  have hγK : ∀ j, γ j = ∑ i, algebraMap A K (G j i) • w i := fun j =>
    Finset.sum_congr rfl fun i _ => (algebraMap_smul K (G j i) (w i)).symm
  have hγrepr : ∀ j i, w.repr (γ j) i = algebraMap A K (G j i) := fun j i => by
    rw [hγK, w.repr_sum_self]
  -- The glued generators are integral.
  have hγint : ∀ j, IsIntegral A (γ j) := by
    intro j
    refine isIntegral_of_forall_isIntegral O hinter fun s => ?_
    choose y hyO hy using fun i => hG j i s
    have hγ : γ j = p s j + ∑ i, (⟨y i, hyO i⟩ : O s) • (d • w i) := by
      rw [hγK, ← w.sum_repr (p s j), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subalgebra.smul_def, hsmul_d, ← add_smul]
      congr 1
      simp only
      linear_combination hy i
    rw [hγ]
    exact (hspanInt s _ (hpB s j)).add
      (IsIntegral.sum _ fun i _ => ((hdw i).tower_top).smul _)
  -- The finite generating set.
  let Gen : Set L := Set.range γ ∪ Set.range fun i => d • w i
  have hGenB : Gen ⊆ B := by
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    exacts [hγint j, hdw i]
  have hBspan : B ⊆ Submodule.span A Gen := by
    intro β hβ
    have hβs : ∀ s, ∃ a : Fin (Fintype.card S) → O s, ∑ j, a j • p s j = β := fun s =>
      (Submodule.mem_span_range_iff_exists_fun _).mp (hpspan s (Submodule.subset_span hβ))
    choose a ha using hβs
    have hA : ∀ j, ∃ c : A, ∀ s, ∃ z ∈ O s,
        algebraMap A K c - (a s j : K) = algebraMap A K d * z :=
      fun j => hinterp d hd0 (fun s => (a s j : K)) fun s => (a s j).property
    choose c hc using hA
    set ρ := β - ∑ j, c j • γ j with hρdef
    have hρ : ∀ i s, w.repr ρ i / algebraMap A K d ∈ O s := by
      intro i s
      choose y hyO hy using fun j => hG j i s
      choose z hzO hz using fun j => hc j s
      have hβi : w.repr β i = ∑ j, (a s j : K) * w.repr (p s j) i := by
        conv_lhs => rw [← ha s]
        simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Subalgebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hρi : w.repr ρ i = algebraMap A K d * -∑ j, ((a s j : K) * y j +
          z j * w.repr (p s j) i + algebraMap A K d * z j * y j) := by
        rw [hρdef, map_sub, Finsupp.sub_apply, hβi, map_sum, Finsupp.coe_finsetSum,
          Finset.sum_apply, mul_neg, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← algebraMap_smul K (c j) (γ j), map_smul, Finsupp.smul_apply, smul_eq_mul,
          hγrepr]
        linear_combination -(algebraMap A K (c j)) * hy j -
          (w.repr (p s j) i + algebraMap A K d * y j) * hz j
      rw [hρi, mul_div_cancel_left₀ _ hdK]
      refine neg_mem (sum_mem fun j _ => add_mem (add_mem (mul_mem (a s j).property (hyO j))
        (mul_mem (hzO j) (hpcoord s j i))) (mul_mem (mul_mem ?_ (hzO j)) (hyO j)))
      exact (O s).algebraMap_mem d
    choose e he using fun i => hinter _ (hρ i)
    have hρeq : ρ = ∑ i, e i • (d • w i) := by
      conv_lhs => rw [← w.sum_repr ρ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← algebraMap_smul K (e i), hsmul_d, he i, div_mul_cancel₀ _ hdK]
    have hβeq : β = ∑ j, c j • γ j + ∑ i, e i • (d • w i) := by
      rw [← hρeq, hρdef, add_sub_cancel]
    rw [hβeq]
    exact add_mem
      (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨j, rfl⟩)))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))
  have heq : Subalgebra.toSubmodule (integralClosure A L) = Submodule.span A Gen :=
    le_antisymm hBspan (Submodule.span_le.mpr hGenB)
  have hfg : (Subalgebra.toSubmodule (integralClosure A L)).FG := by
    rw [heq]
    exact Submodule.fg_span ((Set.finite_range _).union (Set.finite_range _))
  exact Module.Finite.iff_fg.mpr hfg

end Abstract

end DartLean
