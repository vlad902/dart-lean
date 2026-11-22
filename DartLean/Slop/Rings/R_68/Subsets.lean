module

public import DartLean.Slop.Rings.R_68.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import Mathlib.Topology.ContinuousMap.Units
public import DartLean.Slop.Products.IdempotentsPi
public import Mathlib.Topology.Algebra.Indicator
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

namespace DartLean

/-- The idempotents of `C(X)` are the `0/1`-valued continuous functions. -/
theorem R_68_mem_idempotents_iff (prm : R_68.Param) (x : R_68 prm) :
    x ∈ idempotents (R_68 prm) ↔ ∀ t, (show C(prm.X, ℝ) from x) t = 0 ∨
      (show C(prm.X, ℝ) from x) t = 1 := by
  change IsIdempotentElem (show C(prm.X, ℝ) from x) ↔ _
  generalize (show C(prm.X, ℝ) from x) = y
  constructor
  · intro h t
    have := congrArg (fun f : C(prm.X, ℝ) => f t) h
    exact isIdempotentElem_iff_of_noZeroDivisors.mp (by simpa [IsIdempotentElem, ContinuousMap.mul_apply] using this)
  · intro h
    refine ContinuousMap.ext fun t => ?_
    simpa [ContinuousMap.mul_apply] using (isIdempotentElem_iff_of_noZeroDivisors.mpr (h t)).eq

/-- `idempotents (R_68 prm)` as a set (`R_68_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_68_idempotents_eq (prm : R_68.Param) :
    (idempotents (R_68 prm) : Set (R_68 prm)) =
      {x : R_68 prm | ∀ t, (show C(prm.X, ℝ) from x) t = 0 ∨ (show C(prm.X, ℝ) from x) t = 1} :=
  Set.ext fun y => R_68_mem_idempotents_iff (x := y)

/-- A continuous function is a unit of `C(X)` iff it vanishes nowhere. -/
theorem R_68_mem_units_iff (prm : R_68.Param) (f : R_68 prm) :
    f ∈ units (R_68 prm) ↔ ∀ t, (show C(prm.X, ℝ) from f) t ≠ 0 :=
  ContinuousMap.isUnit_iff_forall_ne_zero (show C(prm.X, ℝ) from f)

/-- `units (R_68 prm)` as a set (`R_68_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_68_units_eq (prm : R_68.Param) :
    (units (R_68 prm) : Set (R_68 prm)) = {f : R_68 prm | ∀ t, (show C(prm.X, ℝ) from f) t ≠ 0} :=
  Set.ext fun y => R_68_mem_units_iff (f := y)

/-- **Zero divisors** of `C(X)` for the zero-dimensional `X`: the functions whose zero set has
nonempty interior.  Such a zero set contains a nonempty clopen set, whose indicator kills `f`. -/
theorem R_68_mem_zeroDivisors_iff (prm : R_68.Param) (x : R_68 prm) :
    x ∈ zeroDivisors (R_68 prm) ↔
      (interior {t | (show C(prm.X, ℝ) from x) t = 0}).Nonempty := by
  change (show C(prm.X, ℝ) from x) ∈ zeroDivisors C(prm.X, ℝ) ↔ _
  generalize (show C(prm.X, ℝ) from x) = f
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨g, hg, hgf⟩
    obtain ⟨t, ht⟩ : ∃ t, g t ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (ContinuousMap.ext h)
    refine ⟨t, mem_interior.mpr ⟨{s | g s ≠ 0}, fun s hs => ?_,
      isOpen_ne_fun g.continuous continuous_const, ht⟩⟩
    have := congrArg (fun h : C(prm.X, ℝ) => h s) hgf
    simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hs
  · rintro ⟨t, ht⟩
    obtain ⟨C, hC, htC, hCU⟩ := prm.zeroDim.isOpen_iff.mp isOpen_interior t ht
    let g : C(prm.X, ℝ) := ⟨C.indicator 1, IsClopen.continuous_indicator hC continuous_const⟩
    refine ⟨g, fun h => ?_, ContinuousMap.ext fun s => ?_⟩
    · have := congrArg (fun h : C(prm.X, ℝ) => h t) h
      simp [g, Set.indicator_of_mem htC] at this
    · simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, g, ContinuousMap.coe_mk]
      by_cases hs : s ∈ C
      · have : s ∈ {t | f t = 0} := interior_subset (hCU hs)
        have : f s = 0 := this
        rw [this, mul_zero]
      · rw [Set.indicator_of_notMem hs, zero_mul]

/-- `zeroDivisors (R_68 prm)` as a set (`R_68_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_68_zeroDivisors_eq (prm : R_68.Param) :
    (zeroDivisors (R_68 prm) : Set (R_68 prm)) =
      {x : R_68 prm | (interior {t | (show C(prm.X, ℝ) from x) t = 0}).Nonempty} :=
  Set.ext fun y => R_68_mem_zeroDivisors_iff (x := y)

/-! ## The socle of `C(X)` for a zero-dimensional `X`

A *clopen atom* of `X` is a nonempty clopen set with no nonempty clopen proper subset.  Every
continuous real function is constant on a clopen atom (when the clopen sets form a base), so the
indicator of a clopen atom spans a minimal ideal; conversely a nonzero element `f` of a minimal
ideal satisfies `f = r f²`, so its cozero set `{f ≠ 0} = {r f = 1}` is clopen, and minimality
makes it a clopen atom.  Hence the socle consists of the functions whose cozero set is covered by
finitely many clopen atoms.  (For a Tychonoff `X` the clopen atoms are the isolated points, which
recovers the classical description of the socle of `C(X)`.) -/

section ClopenAtomSocle

variable {X : Type*} [TopologicalSpace X]

/-- A nonempty clopen set with no nonempty clopen proper subset. -/
def IsClopenAtomSet (U : Set X) : Prop :=
  IsClopen U ∧ U.Nonempty ∧ ∀ V : Set X, IsClopen V → V ⊆ U → V.Nonempty → V = U

/-- The `0/1` indicator of a clopen set, as an element of `C(X, ℝ)`. -/
noncomputable def clopenIndicatorCM {U : Set X} (hU : IsClopen U) : C(X, ℝ) :=
  ⟨U.indicator 1, hU.continuous_indicator continuous_const⟩

theorem clopenIndicatorCM_apply {U : Set X} (hU : IsClopen U) (t : X) :
    clopenIndicatorCM hU t = U.indicator 1 t := rfl

theorem IsClopenAtomSet.apply_eq
    (hb : TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s}) {U : Set X}
    (hU : IsClopenAtomSet U) (f : C(X, ℝ)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) : f x = f y := by
  by_contra hne
  obtain ⟨V, hV, hxV, hVO⟩ := hb.isOpen_iff.mp (isOpen_ne_fun f.continuous continuous_const) x hne
  have hVU := hU.2.2 (V ∩ U) ((show IsClopen V from hV).inter hU.1) Set.inter_subset_right
    ⟨x, hxV, hx⟩
  have hyV : y ∈ V := (hVU.symm ▸ hy : y ∈ V ∩ U).1
  exact (hVO hyV : f y ≠ f y) rfl

theorem mem_socle_clopenIndicatorCM
    (hb : TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s}) {U : Set X}
    (hU : IsClopenAtomSet U) : clopenIndicatorCM hU.1 ∈ Ring.socle C(X, ℝ) := by
  set e := clopenIndicatorCM hU.1 with he
  obtain ⟨u, hu⟩ := hU.2.1
  have he0 : e ≠ 0 := fun h => by
    have := congrArg (fun g : C(X, ℝ) => g u) h
    simp [e, clopenIndicatorCM_apply, Set.indicator_of_mem hu] at this
  have hatom : IsAtom (Submodule.span C(X, ℝ) {e}) := by
    refine ⟨fun h => he0 ((Submodule.span_singleton_eq_bot).mp h), fun N hN => ?_⟩
    by_contra hN0
    obtain ⟨g, hgN, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hN.le hgN)
    obtain ⟨t, ht⟩ : ∃ t, (r • e) t ≠ 0 := by
      by_contra h
      push Not at h
      exact hg0 (ContinuousMap.ext h)
    have htU : t ∈ U := by
      by_contra htU
      simp [e, smul_eq_mul, ContinuousMap.mul_apply, clopenIndicatorCM_apply,
        Set.indicator_of_notMem htU] at ht
    have hrt : r t ≠ 0 := by
      simpa [e, smul_eq_mul, ContinuousMap.mul_apply, clopenIndicatorCM_apply,
        Set.indicator_of_mem htU] using ht
    have heq : e = ContinuousMap.const X (r t)⁻¹ • (r • e) := by
      refine ContinuousMap.ext fun s => ?_
      simp only [smul_eq_mul, ContinuousMap.mul_apply, ContinuousMap.const_apply, e,
        clopenIndicatorCM_apply]
      by_cases hs : s ∈ U
      · rw [Set.indicator_of_mem hs, hU.apply_eq hb r hs htU]
        field_simp
      · simp [Set.indicator_of_notMem hs]
    have : e ∈ N := heq ▸ N.smul_mem _ hgN
    exact hN.2 ((Submodule.span_le).mpr (Set.singleton_subset_iff.mpr this))
  rw [Ring.socle_eq, socle_eq_sSup_isAtom]
  exact (le_sSup (show Submodule.span C(X, ℝ) {e} ∈ {N | IsAtom N} from hatom))
    (Submodule.mem_span_singleton_self e)

/-- The functions whose cozero set is covered by finitely many clopen atoms, as an ideal. -/
noncomputable def clopenAtomIdeal (X : Type*) [TopologicalSpace X] : Ideal C(X, ℝ) where
  carrier := {f | ∃ s : Finset (Set X), (∀ U ∈ s, IsClopenAtomSet U) ∧
    ∀ t, f t ≠ 0 → ∃ U ∈ s, t ∈ U}
  zero_mem' := ⟨∅, by simp, fun t ht => (ht rfl).elim⟩
  add_mem' := by
    classical
    rintro f g ⟨s, hs, hfs⟩ ⟨s', hs', hgs⟩
    refine ⟨s ∪ s', fun U hU => (Finset.mem_union.mp hU).elim (hs U) (hs' U), fun t ht => ?_⟩
    by_cases hf : f t = 0
    · obtain ⟨U, hU, htU⟩ := hgs t (by simpa [hf] using ht)
      exact ⟨U, Finset.mem_union_right _ hU, htU⟩
    · obtain ⟨U, hU, htU⟩ := hfs t hf
      exact ⟨U, Finset.mem_union_left _ hU, htU⟩
  smul_mem' := by
    rintro r f ⟨s, hs, hfs⟩
    refine ⟨s, hs, fun t ht => hfs t fun h => ht ?_⟩
    simp [smul_eq_mul, ContinuousMap.mul_apply, h]

/-- **The socle of `C(X, ℝ)` for a space with a base of clopen sets**: the functions whose
cozero set lies in a finite union of clopen atoms. -/
theorem mem_socle_continuousMap_iff_of_clopenBasis
    (hb : TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s}) (f : C(X, ℝ)) :
    f ∈ Ring.socle C(X, ℝ) ↔ ∃ s : Finset (Set X), (∀ U ∈ s, IsClopenAtomSet U) ∧
      ∀ t, f t ≠ 0 → ∃ U ∈ s, t ∈ U := by
  classical
  constructor
  · intro hf
    rw [Ring.socle_eq, socle_eq_sSup_isAtom] at hf
    refine (sSup_le (fun N (hN : IsAtom N) => ?_) : _ ≤ clopenAtomIdeal X) hf
    intro g hgN
    by_cases hg0 : g = 0
    · rw [hg0]; exact (clopenAtomIdeal X).zero_mem
    have hspan : ∀ h ∈ N, h ≠ 0 → Submodule.span C(X, ℝ) {h} = N := fun h hhN hh0 =>
      ((hN.le_iff).mp ((Submodule.span_singleton_le_iff_mem _ _).mpr hhN)).resolve_left
        fun hb' => hh0 ((Submodule.span_singleton_eq_bot).mp hb')
    obtain ⟨t₀, ht₀⟩ : ∃ t, g t ≠ 0 := by
      by_contra h
      push Not at h
      exact hg0 (ContinuousMap.ext h)
    have hgg0 : g * g ≠ 0 := fun h => by
      have := congrArg (fun k : C(X, ℝ) => k t₀) h
      exact ht₀ (by simpa [ContinuousMap.mul_apply] using this)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      ((hspan (g * g) (by simpa [smul_eq_mul] using N.smul_mem g hgN) hgg0).symm ▸ hgN)
    -- `g = r g²`, so `{g ≠ 0} = {r g = 1}` is clopen
    have hrg : ∀ t, g t ≠ 0 ↔ r t * g t = 1 := fun t => by
      have := congrArg (fun k : C(X, ℝ) => k t) hr
      simp only [smul_eq_mul, ContinuousMap.mul_apply] at this
      constructor
      · intro ht
        have h2 : g t * (r t * g t - 1) = 0 := by linear_combination this
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ht)
      · intro ht h0
        rw [h0, mul_zero] at ht
        exact zero_ne_one ht
    set V : Set X := {t | g t ≠ 0} with hV
    have hVc : IsClopen V := by
      refine ⟨?_, isOpen_ne_fun g.continuous continuous_const⟩
      have : V = (fun t => r t * g t) ⁻¹' {1} := Set.ext fun t => hrg t
      rw [this]
      exact isClosed_singleton.preimage (r.continuous.mul g.continuous)
    refine ⟨{V}, fun U hU => ?_, fun t ht => ⟨V, Finset.mem_singleton_self _, ht⟩⟩
    rw [Finset.mem_singleton.mp hU]
    refine ⟨hVc, ⟨t₀, ht₀⟩, fun W hW hWV ⟨w, hw⟩ => le_antisymm hWV fun t ht => ?_⟩
    set k := clopenIndicatorCM hW * g
    have hk0 : k ≠ 0 := fun h => by
      have := congrArg (fun k : C(X, ℝ) => k w) h
      exact hWV hw (by
        simpa [k, ContinuousMap.mul_apply, clopenIndicatorCM_apply, Set.indicator_of_mem hw]
          using this)
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp
      ((hspan k (N.smul_mem _ hgN) hk0).symm ▸ hgN)
    have := congrArg (fun k : C(X, ℝ) => k t) hq
    by_contra htW
    simp [k, smul_eq_mul, ContinuousMap.mul_apply, clopenIndicatorCM_apply,
      Set.indicator_of_notMem htW] at this
    exact ht this.symm
  · rintro ⟨s, hs, hfs⟩
    induction s using Finset.induction_on generalizing f with
    | empty =>
      have : f = 0 := ContinuousMap.ext fun t => by
        by_contra h
        obtain ⟨U, hU, _⟩ := hfs t h
        simp at hU
      rw [this]; exact Submodule.zero_mem _
    | insert U s hUs ih =>
      have hU := hs U (Finset.mem_insert_self U s)
      have hdec : f = f * clopenIndicatorCM hU.1 + (1 - clopenIndicatorCM hU.1) * f := by ring
      rw [hdec]
      refine Submodule.add_mem _ (Submodule.smul_mem _ f (mem_socle_clopenIndicatorCM hb hU))
        (ih _ (fun V hV => hs V (Finset.mem_insert_of_mem hV)) fun t ht => ?_)
      have htU : t ∉ U := fun htU => ht (by
        simp [ContinuousMap.mul_apply, clopenIndicatorCM_apply, Set.indicator_of_mem htU])
      have hft : f t ≠ 0 := fun h => ht (by simp [ContinuousMap.mul_apply, h])
      obtain ⟨V, hV, htV⟩ := hfs t hft
      rcases Finset.mem_insert.mp hV with rfl | hV
      · exact (htU htV).elim
      · exact ⟨V, hV, htV⟩

end ClopenAtomSocle

/-- **The socle of `R_68 = C(X)`** (`SUBSET_000008`): the functions whose cozero set is covered
by finitely many *clopen atoms* of `X` (nonempty clopen sets with no nonempty clopen proper
subset).  `C(X)` is commutative, so this is also the right socle. -/
theorem R_68_mem_socle_iff (prm : R_68.Param) (x : R_68 prm) :
    x ∈ Ring.socle (R_68 prm) ↔ ∃ s : Finset (Set prm.X), (∀ U ∈ s, IsClopenAtomSet U) ∧
      ∀ t, (show C(prm.X, ℝ) from x) t ≠ 0 → ∃ U ∈ s, t ∈ U :=
  mem_socle_continuousMap_iff_of_clopenBasis prm.zeroDim (show C(prm.X, ℝ) from x)

/-- `Ring.socle (R_68 prm)` as a set (`R_68_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_68_socle_eq (prm : R_68.Param) :
    (Ring.socle (R_68 prm) : Set (R_68 prm)) =
      {x : R_68 prm | ∃ s : Finset (Set prm.X), (∀ U ∈ s, IsClopenAtomSet U) ∧ ∀ t,
        (show C(prm.X, ℝ) from x) t ≠ 0 → ∃ U ∈ s, t ∈ U} :=
  Set.ext fun y => R_68_mem_socle_iff (x := y)

/-- The right socle of the commutative ring `R_68`, read off the left one (`R_68_socle_eq`). -/
@[dart_ring_fact]
theorem R_68_socle_op_eq (prm : R_68.Param) :
    (Ring.socle (R_68 prm)ᵐᵒᵖ : Set (R_68 prm)ᵐᵒᵖ) = MulOpposite.op ''
      {x : R_68 prm | ∃ s : Finset (Set prm.X), (∀ U ∈ s, IsClopenAtomSet U) ∧ ∀ t,
      (show C(prm.X, ℝ) from x) t ≠ 0 → ∃ U ∈ s, t ∈ U} :=
  coe_socle_op_eq _ (R_68_socle_eq prm)

end DartLean
