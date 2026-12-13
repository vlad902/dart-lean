module

public import DartLean.Slop.RingTheorems.T_102109.DenseLayers
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! # Volume packing for real valuation cuts

The volume packing estimate for real valuation cuts: thickening volumes tend to
zero, the multiplicity of a local pattern is eventually bounded, the value
classes of a cut admit a stable refinement, and the high cuts of a product are
bounded by a finitely generated submodule.
-/

-- (merged from DartLean/Slop/RingTheorems/T_102109/DensePacking.lean)

section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DartLean
namespace DensePacking

private theorem realVolume_cthickening_tendsto {Q : Set ℝ} (hQ : IsCompact Q) :
    Tendsto (fun r : ℝ => volume.real (Metric.cthickening r Q)) (𝓝 0)
      (𝓝 (volume.real Q)) :=
  (ENNReal.continuousAt_toReal hQ.measure_ne_top).tendsto.comp
    (tendsto_measure_cthickening_of_isClosed
      ⟨1, zero_lt_one, (hQ.cthickening (r := 1)).measure_ne_top⟩ hQ.isClosed)

private theorem mul_card_le_thickening {Q : Set ℝ} (hQ : IsCompact Q) {r : ℝ} (hr : 0 ≤ r) {n : ℕ}
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Q)
    (hsep : ∀ i j, i < j → x i + r ≤ x j) :
    r * n ≤ volume.real (Metric.cthickening r Q) := by
  let S : Fin n → Set ℝ := fun i => Ico (x i) (x i + r)
  have hdisj : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.disjoint_left.mpr fun y ly ry => (ly.2.not_ge ((hsep i j h).trans ry.1))
    · apply Disjoint.symm
      exact Set.disjoint_left.mpr fun y ly ry => (ly.2.not_ge ((hsep j i h).trans ry.1))
  have hvol (i : Fin n) : volume.real (S i) = r := by
    simp [S, measureReal_def, Real.volume_Ico, hr]
  have hsub : (⋃ i, S i) ⊆ Metric.cthickening r Q := by
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    exact Metric.mem_cthickening_of_dist_le y (x i) r Q (hx i) (by
      change x i ≤ y ∧ y < x i + r at hi
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi.1)]
      linarith [hi.2])
  calc
    r * n = volume.real (⋃ i, S i) := by
      rw [measureReal_iUnion_fintype hdisj (fun _ => measurableSet_Ico)
        (fun i => by simp [S, Real.volume_Ico])]
      simp [hvol, mul_comm]
    _ ≤ _ := measureReal_mono hsub (hQ.cthickening (r := r)).measure_ne_top

open Classical in
private theorem sum_volume_le_of_ae_multiplicity {ι : Type*} [Fintype ι]
    {Q : ι → Set ℝ} (hQ : ∀ i, IsCompact (Q i)) {a b : ℝ}
    (hsub : ∀ i, Q i ⊆ Icc a b) {m : ℕ}
    (hm : ∀ᵐ x ∂(volume : Measure ℝ), (Finset.univ.filter fun i => x ∈ Q i).card ≤ m) :
    (∑ i, volume.real (Q i)) ≤ m * max (b - a) 0 := by
  classical
  have hle : (∑ i, volume (Q i)) ≤ (m : ℝ≥0∞) * volume (Icc a b) := by
    rw [← lintegral_indicator_const measurableSet_Icc (m : ℝ≥0∞)]
    have hi (i : ι) :
        (∫⁻ x, (Q i).indicator (fun _ => (1 : ℝ≥0∞)) x) = volume (Q i) := by
      rw [lintegral_indicator_const (hQ i).isClosed.measurableSet, one_mul]
    simp_rw [← hi]
    rw [← lintegral_finsetSum _ (fun i _ =>
      measurable_const.indicator (hQ i).isClosed.measurableSet)]
    apply lintegral_mono_ae
    filter_upwards [hm] with x hx
    by_cases hxb : x ∈ Icc a b
    · rw [indicator_of_mem hxb]
      simp_rw [Set.indicator]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hx
    · rw [indicator_of_notMem hxb]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro i _
      exact indicator_of_notMem (fun hi => hxb (hsub i hi)) _
  have hfin : (m : ℝ≥0∞) * volume (Icc a b) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) isCompact_Icc.measure_ne_top
  simpa [measureReal_def, ENNReal.toReal_sum (fun i _ => (hQ i).measure_ne_top),
    ENNReal.toReal_mul, Real.volume_Icc, ENNReal.toReal_ofReal'] using
    ENNReal.toReal_mono hfin hle

open Classical in
/-- Finite sequences in a fixed family of compact supports can be packed with a
uniform total rescaled length when the supports have bounded multiplicity almost everywhere. -/
theorem eventually_scalar_mul_sum_le {ι : Type*} [Fintype ι]
    {Q : ι → Set ℝ} (hQ : ∀ i, IsCompact (Q i)) {a b : ℝ}
    (hsub : ∀ i, Q i ⊆ Icc a b) {m : ℕ}
    (hm : ∀ᵐ x ∂(volume : Measure ℝ), (Finset.univ.filter fun i => x ∈ Q i).card ≤ m)
    {c : ℝ} (hc : m * max (b - a) 0 < c) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ (n : ι → ℕ) (x : ∀ i, Fin (n i) → ℝ),
      0 ≤ r → (∀ i j, x i j ∈ Q i) →
      (∀ i j k, j < k → x i j + r ≤ x i k) → r * (∑ i, (n i : ℝ)) < c := by
  classical
  have ht : Tendsto (fun r => ∑ i, volume.real (Metric.cthickening r (Q i)))
      (𝓝 0) (𝓝 (∑ i, volume.real (Q i))) :=
    tendsto_finsetSum _ (fun i _ => realVolume_cthickening_tendsto (hQ i))
  filter_upwards [ht.eventually_lt_const ((sum_volume_le_of_ae_multiplicity hQ hsub hm).trans_lt hc)]
    with r hr n x hr0 hx hsep
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => mul_card_le_thickening (hQ i) hr0 (x i) (hx i) (hsep i)).trans_lt hr

private def leftIsolated (Q : Set ℝ) : Set ℝ :=
  {x | x ∈ Q ∧ ∃ y < x, Disjoint (Ioo y x) Q}

private theorem countable_leftIsolated (Q : Set ℝ) : (leftIsolated Q).Countable := by
  classical
  have hex (x : leftIsolated Q) :
      ∃ q : ℚ, (q : ℝ) < x.val ∧ Disjoint (Ioo (q : ℝ) x.val) Q := by
    obtain ⟨y, hy, hd⟩ := x.property.2
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hy
    exact ⟨q, hq₂, hd.mono_left (Ioo_subset_Ioo_left hq₁.le)⟩
  choose q hq hdisj using hex
  have hinj : Function.Injective q := by
    intro x y heq
    apply Subtype.ext
    rcases lt_trichotomy x.val y.val with h | h | h
    · exact False.elim (Set.disjoint_left.mp (hdisj y) ⟨heq ▸ hq x, h⟩ x.property.1)
    · exact h
    · exact False.elim (Set.disjoint_left.mp (hdisj x) ⟨heq.symm ▸ hq y, h⟩ y.property.1)
  exact hinj.countable.to_set

open Classical in
private theorem ae_multiplicity_of_local_pattern {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Q : ι → Set ℝ} {a b : ℝ} {d : ℕ} (hsub : ∀ i, Q i ⊆ Icc a b)
    (hlocal : ∀ x ∈ Ioc a b, ∃ y < x, ∃ active : κ → Finset ι,
      (∀ k, (active k).card ≤ d) ∧
      ∀ z ∈ Ioo y x, ∀ i, z ∈ Q i ↔ ∃ k, i ∈ active k) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      (Finset.univ.filter fun i => x ∈ Q i).card ≤ Fintype.card κ * d := by
  classical
  have hbad : (⋃ i, leftIsolated (Q i)).Countable :=
    Set.countable_iUnion fun i => countable_leftIsolated (Q i)
  have he : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∉ ({a} ∪ ⋃ i, leftIsolated (Q i)) :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using
      ((Set.countable_singleton a).union hbad).measure_zero volume)
  filter_upwards [he] with x hx
  by_cases hab : x ∈ Icc a b
  · have hax : a < x := lt_of_le_of_ne hab.1 fun h => hx (Or.inl h.symm)
    obtain ⟨y, hy, active, hcard, hpat⟩ := hlocal x ⟨hax, hab.2⟩
    have hsub' : Finset.univ.filter (fun i => x ∈ Q i) ⊆ Finset.univ.biUnion active := by
      intro i hi
      have hxi := (Finset.mem_filter.mp hi).2
      have hni : x ∉ leftIsolated (Q i) :=
        fun hi => hx (Or.inr (mem_iUnion.mpr ⟨i, hi⟩))
      have hex : ∃ z ∈ Ioo y x, z ∈ Q i := by
        by_contra! hh
        exact hni ⟨hxi, y, hy, Set.disjoint_left.mpr hh⟩
      obtain ⟨z, hz, hzi⟩ := hex
      obtain ⟨k, hk⟩ := (hpat z hz i).mp hzi
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩
    calc
      _ ≤ (Finset.univ.biUnion active).card := Finset.card_le_card hsub'
      _ ≤ ∑ k, (active k).card := Finset.card_biUnion_le
      _ ≤ _ := by simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => hcard k)
  · have hzero : (Finset.univ.filter fun i => x ∈ Q i) = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi => hab (hsub i (Finset.mem_filter.mp hi).2)
    simp [hzero]

/-- A common left-neighborhood pattern of finitely many classes bounds the total packing.
Each class may contribute at most `d` active supports on the neighborhood. -/
theorem eventually_scalar_mul_sum_le_of_local_pattern {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Q : ι → Set ℝ} (hQ : ∀ i, IsCompact (Q i)) {a b : ℝ}
    (hsub : ∀ i, Q i ⊆ Icc a b) {d : ℕ}
    (hlocal : ∀ x ∈ Ioc a b, ∃ y < x, ∃ active : κ → Finset ι,
      (∀ k, (active k).card ≤ d) ∧
      ∀ z ∈ Ioo y x, ∀ i, z ∈ Q i ↔ ∃ k, i ∈ active k)
    {c : ℝ} (hc : (Fintype.card κ * d : ℕ) * max (b - a) 0 < c) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ (n : ι → ℕ) (x : ∀ i, Fin (n i) → ℝ),
      0 ≤ r → (∀ i j, x i j ∈ Q i) →
      (∀ i j k, j < k → x i j + r ≤ x i k) → r * (∑ i, (n i : ℝ)) < c :=
  eventually_scalar_mul_sum_le hQ hsub (ae_multiplicity_of_local_pattern hsub hlocal) hc

end DensePacking
end DartLean

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/DensePackingWalk.lean)

section

open Set

namespace DartLean
namespace DensePacking

private theorem exists_signed_steps {S : Set ℝ} {a : ℝ} (ha : a ∈ AddSubgroup.closure S) :
    ∃ steps : Multiset ℝ, (∀ z ∈ steps, z ∈ S ∨ -z ∈ S) ∧ steps.sum = a := by
  induction ha using AddSubgroup.closure_induction with
  | mem z hz => exact ⟨{z}, fun a ha => Or.inl (by simpa using (Multiset.mem_singleton.mp ha).symm ▸ hz), by simp⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨X, hX, hX'⟩ := hx
      obtain ⟨Y, hY, hY'⟩ := hy
      refine ⟨X + Y, fun z hz => ?_, by rw [Multiset.sum_add, hX', hY']⟩
      rcases Multiset.mem_add.mp hz with h | h
      · exact hX z h
      · exact hY z h
  | neg x _ hx =>
      obtain ⟨X, hX, hX'⟩ := hx
      refine ⟨X.map Neg.neg, fun z hz => ?_, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
        simpa [or_comm] using hX y hy
      · simp only [Multiset.sum_map_neg', hX']

open Classical in
private theorem sum_erase_add {l : Multiset ℝ} {z : ℝ} (hz : z ∈ l) :
    z + (l.erase z).sum = l.sum := by
  rw [← Multiset.sum_cons, Multiset.cons_erase hz]

/-- Signed steps shorter than `ε` can be used without leaving
`[α - 2 * ε, β]`. A local shift-invariant function therefore agrees at
endpoints differing by an element generated by these steps. -/
theorem eq_of_sub_mem_closure_of_shift {X : Type*} (f : ℝ → X) {S : Set ℝ} {ε α β : ℝ}
    (hε : 0 < ε) (hS : S ⊆ Ioo 0 ε) (hab : α ≤ β)
    (hdiff : β - α ∈ AddSubgroup.closure S)
    (hshift : ∀ {x z : ℝ}, z ∈ S → α - 2 * ε ≤ x → x + z ≤ β → f x = f (x + z)) :
    f α = f β := by
  classical
  obtain ⟨steps, hsteps, hsum⟩ := exists_signed_steps hdiff
  suffices hh : ∀ steps : Multiset ℝ, (∀ z ∈ steps, z ∈ S ∨ -z ∈ S) →
      ∀ x, α - 2 * ε ≤ x → x ≤ β → steps.sum = β - x → f x = f β by
    exact hh steps hsteps α (by linarith) hab hsum
  intro l
  induction hn : l.card using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    intro hl x hx hxβ hsum
    by_cases hxb : x = β
    · simp [hxb]
    have hlt : x < β := lt_of_le_of_ne hxβ hxb
    have hpos : ∃ z ∈ l, 0 < z := by
      by_contra! h
      have hh := Multiset.sum_nonneg (s := l.map Neg.neg) (by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
        exact neg_nonneg.mpr (h a ha))
      simp only [Multiset.sum_map_neg', hsum, neg_sub] at hh
      linarith
    have hnext (z : ℝ) (hz : z ∈ l) (hzlo : α - 2 * ε ≤ x + z) (hzhi : x + z ≤ β) :
        f (x + z) = f β := by
      refine ih (l.erase z).card (hn ▸ Multiset.card_erase_lt_of_mem hz) (l.erase z) rfl
        (fun a ha => hl a (Multiset.mem_of_mem_erase ha)) (x + z) hzlo hzhi ?_
      linarith [sum_erase_add hz]
    by_cases hfit : ∃ z ∈ l, 0 < z ∧ x + z ≤ β
    · obtain ⟨z, hz, hzp, hzb⟩ := hfit
      have hzS : z ∈ S := (hl z hz).resolve_right (fun h => by linarith [(hS h).1])
      exact (hshift hzS hx hzb).trans (hnext z hz (by linarith) hzb)
    · push Not at hfit
      obtain ⟨p, hp, hpp⟩ := hpos
      have hpS : p ∈ S := (hl p hp).resolve_right (fun h => by linarith [(hS h).1])
      have hxlo : β - ε < x := by linarith [hfit p hp hpp, (hS hpS).2]
      have hneg : ∃ z ∈ l, z < 0 := by
        by_contra! h
        have hnne := Multiset.sum_nonneg (s := l.erase p)
          (fun z hz => h z (Multiset.mem_of_mem_erase hz))
        linarith [hfit p hp hpp, sum_erase_add hp]
      obtain ⟨z, hz, hzn⟩ := hneg
      have hzS : -z ∈ S := (hl z hz).resolve_left (fun h => by linarith [(hS h).1])
      have hbound : α - 2 * ε ≤ x + z := by linarith [(hS hzS).2]
      have he := hshift (x := x + z) hzS hbound (by linarith)
      have he' : f x = f (x + z) := by
        rw [show x + z + -z = x by ring] at he
        exact he.symm
      exact he'.trans (hnext z hz hbound (by linarith))

end DensePacking
end DartLean

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/DensePackingClasses.lean)

section

namespace DartLean
namespace DensePacking

open Set

private theorem indepChain_of_finset {B : Type*} [CommRing B]
    {ι : Type*} (N : ι → Submodule B B) (hN : ∀ i, N i ≠ ⊥)
    (hi : iSupIndep N) (s : Finset ι) :
    HasIndepChain s.card (⨆ i ∈ s, N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi' ih =>
    rw [Finset.card_insert_of_notMem hi', Nat.add_comm]
    have hdisj : Disjoint (N i) (⨆ j ∈ s, N j) :=
      hi.disjoint_biSup (y := (s : Set ι)) hi'
    have hsup : (⨆ j ∈ insert i s, N j) = N i ⊔ ⨆ j ∈ s, N j := by
      apply le_antisymm
      · refine iSup₂_le fun j hj => ?_
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact le_sup_left
        · exact (le_iSup₂ (f := fun j (_ : j ∈ s) => N j) j hj).trans le_sup_right
      · have hinc (j : ι) (hj : j ∈ insert i s) : N j ≤ ⨆ j ∈ insert i s, N j :=
          le_iSup₂ (f := fun j (_ : j ∈ insert i s) => N j) j hj
        exact sup_le (hinc i (Finset.mem_insert_self _ _))
          (iSup₂_le fun j hj => hinc j (Finset.mem_insert_of_mem hj))
    rw [hsup]
    exact ((hasIndepChain_one_iff.mpr (hN i)).add hdisj ih)

private theorem finite_card_le_udim {B : Type*} [CommRing B]
    (hd : HasFiniteUniformDimension B B) {ι : Type*} (N : ι → Submodule B B)
    (hN : ∀ i, N i ≠ ⊥) (hi : iSupIndep N) :
    Finite ι ∧ Nat.card ι ≤ (udim B B).toNat := by
  have hf : Finite ι := by
    by_contra hnf
    let : Infinite ι := not_finite_iff_infinite.mp hnf
    let f : ℕ ↪ ι := Infinite.natEmbedding ι
    exact hd ⟨N ∘ f, fun i => hN (f i), hi.comp f.injective⟩
  let : Fintype ι := Fintype.ofFinite ι
  refine ⟨hf, ?_⟩
  rw [Nat.card_eq_fintype_card]
  have h := hasIndepChain_le_udim ((indepChain_of_finset N hN hi Finset.univ).mono le_top)
  rw [udim_eq_toNat hd, Finset.card_univ] at h
  exact_mod_cast h

/-- On a set of real values, consider the equivalence relation defined by differences
in the subgroup generated by positive values below the given threshold. -/
def valueSetoid (Ω : Set ℝ) (ε : ℝ) : Setoid Ω where
  r x y := x.val - y.val ∈ AddSubgroup.closure (Ω ∩ Ioo 0 ε)
  iseqv :=
    ⟨fun x => by simp, fun {x y} hxy => by
      simpa only [neg_sub] using (AddSubgroup.closure (Ω ∩ Ioo 0 ε)).neg_mem hxy,
      fun {x y z} hxy hyz => by
        simpa only [sub_add_sub_cancel] using
          (AddSubgroup.closure (Ω ∩ Ioo 0 ε)).add_mem hxy hyz⟩

private def refine_classes (Ω : Set ℝ) {ε ε' : ℝ} (h : ε ≤ ε') :
    Quotient (valueSetoid Ω ε) → Quotient (valueSetoid Ω ε') :=
  Quotient.map id (fun _ _ hxy => AddSubgroup.closure_mono
    (inter_subset_inter_right _ (Ioo_subset_Ioo_right h)) hxy)

private theorem classes_refinement_surjective (Ω : Set ℝ) {ε ε' : ℝ} (h : ε ≤ ε') :
    Function.Surjective (refine_classes Ω h) := by
  intro q
  refine Quotient.inductionOn q fun x => ?_
  exact ⟨Quotient.mk _ x, rfl⟩

/-- A uniformly bounded family of refinements stabilizes for sufficiently small thresholds. -/
theorem exists_stable_valueSetoid {Ω : Set ℝ} {M : ℕ}
    (hbound : ∀ ε > 0, Finite (Quotient (valueSetoid Ω ε)) ∧
      Nat.card (Quotient (valueSetoid Ω ε)) ≤ M) :
    ∃ ε₀ > 0, ∀ {ε}, 0 < ε → ε ≤ ε₀ → valueSetoid Ω ε = valueSetoid Ω ε₀ := by
  classical
  let P (n : ℕ) := ∃ ε > 0, Nat.card (Quotient (valueSetoid Ω ε)) = n
  let m := Nat.findGreatest P M
  obtain ⟨ε₀, hε₀, hc₀⟩ := Nat.findGreatest_spec ((hbound 1 zero_lt_one).2)
    (show P _ from ⟨1, zero_lt_one, rfl⟩)
  refine ⟨ε₀, hε₀, fun {ε} hε hle => ?_⟩
  let f := refine_classes Ω hle
  have hf := classes_refinement_surjective Ω hle
  have := (hbound ε hε).1
  have heq : Nat.card (Quotient (valueSetoid Ω ε)) =
      Nat.card (Quotient (valueSetoid Ω ε₀)) := by
    refine le_antisymm ?_ (Nat.card_le_card_of_surjective f hf)
    rw [hc₀]
    exact Nat.le_findGreatest (hbound ε hε).2 ⟨ε, hε, rfl⟩
  have hi := ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hf, heq⟩).1
  refine Setoid.ext_iff.mpr fun x y => ⟨fun hxy => AddSubgroup.closure_mono
    (inter_subset_inter_right _ (Ioo_subset_Ioo_right hle)) hxy, fun hxy => ?_⟩
  exact Quotient.exact (hi (show f (Quotient.mk _ x) = f (Quotient.mk _ y) from Quotient.sound hxy))

section Truncation

open CompactCatenary.ValuationCuts

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (w : RealValuation R) (δ : ℝ)

local notation "D" => R ⧸ w.cut δ
local notation "v" => w.truncValue δ

/-- The nonzero values attained in one truncation. -/
def attained : Set ℝ := {r | ∃ x : D, x ≠ 0 ∧ v x = r}

theorem truncValue_le (x : D) : v x ≤ δ := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (w.truncValue_lt hx).le

theorem truncValue_add_ge (x y : D) : min (v x) (v y) ≤ v (x + y) := by
  by_cases hxy : x + y = 0
  · simpa [hxy] using (min_le_left (v x) (v y)).trans (truncValue_le w δ x)
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_add] at hxy ⊢
  rw [w.truncValue_mk hx, w.truncValue_mk hy, w.truncValue_mk hxy]
  exact w.add (fun h => hx (by simp [h])) (fun h => hy (by simp [h])) (fun h => hxy (by simp [h]))

theorem truncValue_neg (x : D) : v (-x) = v x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hn := neg_ne_zero.mpr hx
  rw [← map_neg] at hn ⊢
  rw [w.truncValue_mk hn, w.truncValue_mk hx]
  exact w.neg (fun h => hx (by simp [h]))

theorem truncValue_add_eq_left {x y : D} (h : v x < v y) : v (x + y) = v x := by
  apply le_antisymm ?_ ((min_eq_left h.le) ▸ truncValue_add_ge w δ x y)
  by_contra! h'
  have he := truncValue_add_ge w δ (x + y) (-y)
  rw [add_neg_cancel_right, truncValue_neg] at he
  exact he.not_gt (lt_min h' h)

private theorem exists_nat_add_mul_mem_Ico {x b r : ℝ} (hx : x < b) (hr : 0 < r) :
    ∃ n : ℕ, x + n * r ∈ Ico (b - r) b := by
  have h : ∃ n : ℕ, b ≤ x + n * r := by
    obtain ⟨n, hn⟩ := exists_nat_ge ((b - x) / r)
    exact ⟨n, by linarith [(div_le_iff₀ hr).mp hn]⟩
  have hpos : 0 < Nat.find h := Nat.pos_of_ne_zero fun he => by
    have hh := Nat.find_spec h
    rw [he, Nat.cast_zero, zero_mul, add_zero] at hh
    exact hx.not_ge hh
  refine ⟨Nat.find h - 1, ?_, lt_of_not_ge (Nat.find_min h (Nat.sub_lt hpos Nat.one_pos))⟩
  have hn : (↑(Nat.find h - 1) : ℝ) = Nat.find h - 1 := by simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) hpos
  have hh := Nat.find_spec h
  rw [hn, sub_mul, one_mul]
  linarith

theorem exists_truncValue_mem_Ico {x t : D} (hx : x ≠ 0) (ht : t ≠ 0) (htp : 0 < v t) :
    ∃ n : ℕ, t ^ n * x ≠ 0 ∧ v (t ^ n * x) = v x + n * v t ∧
      v (t ^ n * x) ∈ Ico (δ - v t) δ := by
  obtain ⟨n, hn⟩ := exists_nat_add_mul_mem_Ico (w.truncValue_lt hx) htp
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective t
  have ha : a ≠ 0 := fun h => hx (by simp [h])
  have hb : b ≠ 0 := fun h => ht (by simp [h])
  rw [w.truncValue_mk hx, w.truncValue_mk ht] at hn
  have hval : w.value (b ^ n * a) = w.value a + n * w.value b := by
    rw [w.mul (pow_ne_zero _ hb) ha, w.value_pow hb, add_comm]
  have hnon : Ideal.Quotient.mk (w.cut δ) (b ^ n * a) ≠ 0 := by
    intro he
    rcases w.mem_cut.mp (Ideal.Quotient.eq_zero_iff_mem.mp he) with hz | hv
    · exact (mul_ne_zero (pow_ne_zero _ hb) ha) hz
    · exact hn.2.not_ge (hval ▸ hv)
  refine ⟨n, ?_, ?_, ?_⟩
  · rwa [← map_pow, ← map_mul]
  · rw [← map_pow, ← map_mul, w.truncValue_mk hnon, w.truncValue_mk hx, w.truncValue_mk ht, hval]
  · rw [← map_pow, ← map_mul, w.truncValue_mk hnon, w.truncValue_mk ht, hval]
    exact hn

private theorem truncValue_sum_gt {ι : Type*} (s : Finset ι) (x : ι → D) {r : ℝ} (hr : r < δ)
    (hx : ∀ i ∈ s, r < v (x i)) : r < v (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (lt_min (hx i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hx j (Finset.mem_insert_of_mem hj)))).trans_le
        (truncValue_add_ge w δ _ _)

/-- The partitions of attained values by small additive steps are bounded in size by the
uniform dimension of the truncation. -/
theorem finite_valueClasses (hδ : 0 < δ) (hw : w.Dense) (hd : HasFiniteUniformDimension D D)
    {ε : ℝ} (hε : 0 < ε) : Finite (Quotient (valueSetoid (attained w δ) ε)) ∧
      Nat.card (Quotient (valueSetoid (attained w δ) ε)) ≤ (udim D D).toNat := by
  classical
  obtain ⟨a, ha, hap, hab⟩ := hw (min δ ε) (lt_min hδ hε)
  let t : D := Ideal.Quotient.mk (w.cut δ) a
  have ht : t ≠ 0 := fun h =>
    ((w.mem_cut.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)).resolve_left ha).not_gt
      (hab.trans_le (min_le_left _ _))
  have htv : v t = w.value a := w.truncValue_mk ht
  have htp : 0 < v t := htv.symm ▸ hap
  have hts : v t ∈ attained w δ ∩ Ioo 0 ε :=
    ⟨⟨t, ht, rfl⟩, htp, htv ▸ hab.trans_le (min_le_right _ _)⟩
  let G := AddSubgroup.closure (attained w δ ∩ Ioo 0 ε)
  have htG : v t ∈ G := AddSubgroup.subset_closure hts
  let C := Quotient (valueSetoid (attained w δ) ε)
  have hrep (i : C) : ∃ x : D, ∃ hx : x ≠ 0,
      δ - v t ≤ v x ∧ Quotient.mk (valueSetoid (attained w δ) ε) ⟨v x, x, hx, rfl⟩ = i := by
    refine Quotient.inductionOn i (fun r => ?_)
    obtain ⟨y, hy, hvy⟩ := r.property
    obtain ⟨n, hn, hvn, hnmem⟩ := exists_truncValue_mem_Ico w δ hy ht htp
    refine ⟨t ^ n * y, hn, hnmem.1, Quotient.sound ?_⟩
    change v (t ^ n * y) - r.val ∈ G
    rw [hvn, hvy, add_sub_cancel_left]
    simpa [nsmul_eq_mul] using G.nsmul_mem htG n
  choose x hx htop hclass using hrep
  let N (i : C) : Submodule D D := D ∙ x i
  have hN (i : C) : N i ≠ ⊥ := fun h => hx i (Submodule.span_singleton_eq_bot.mp h)
  have hmul {i : C} {y : D} (hy : y ∈ N i) (hyn : y ≠ 0) :
      Quotient.mk (valueSetoid (attained w δ) ε) ⟨v y, y, hyn, rfl⟩ = i := by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy
    change r * x i = y at hr
    have hrx : r * x i ≠ 0 := fun h => hyn (hr.symm ▸ h)
    have hvr : v y = v r + v (x i) := hr ▸ w.truncValue_mul_of_ne_zero hrx
    have hrt : v r < v t := by linarith [w.truncValue_lt hyn, htop i]
    have hrG : v r ∈ G := by
      rcases (w.truncValue_nonneg hδ.le r).eq_or_lt with h | h
      · rw [← h]
        exact G.zero_mem
      · exact AddSubgroup.subset_closure
          ⟨⟨r, left_ne_zero_of_mul hrx, rfl⟩, h, hrt.trans hts.2.2⟩
    rw [← hclass i]
    apply Quotient.sound
    change v y - v (x i) ∈ G
    rw [hvr, add_sub_cancel_right]
    exact hrG
  apply finite_card_le_udim hd N hN
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s y hy hsum j hj
  by_contra hj0
  let s' := s.filter fun i => y i ≠ 0
  have hne : s'.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hj0⟩⟩
  obtain ⟨i, hi, hmini⟩ := Finset.exists_min_image s' (fun k => v (y k)) hne
  have hiy := Finset.mem_filter.mp hi
  have vlt : v (y i) < δ := w.truncValue_lt hiy.2
  have hlt : ∀ k ∈ s.erase i, v (y i) < v (y k) := by
    intro k hk
    have hki := Finset.mem_erase.mp hk
    by_cases hk0 : y k = 0
    · simpa [hk0] using vlt
    have hmin := hmini k (Finset.mem_filter.mpr ⟨hki.2, hk0⟩)
    apply lt_of_le_of_ne hmin
    intro he
    apply hki.1
    have hiq := hmul (hy i hiy.1) hiy.2
    have hkq := hmul (hy k hki.2) hk0
    exact hkq.symm.trans ((congrArg (Quotient.mk _) (Subtype.ext he.symm)).trans hiq)
  have htail := truncValue_sum_gt w δ (s.erase i) y vlt hlt
  rw [← Finset.add_sum_erase _ _ hiy.1] at hsum
  have he := truncValue_add_eq_left w δ htail
  rw [hsum, w.truncValue_zero] at he
  exact vlt.ne he.symm

/-- Real numbers in the specified class of attained values. -/
def valuesInClass {ε : ℝ} (k : Quotient (valueSetoid (attained w δ) ε)) : Set ℝ :=
  {r | ∃ h : r ∈ attained w δ, Quotient.mk _ ⟨r, h⟩ = k}

theorem mem_attained_iff_exists_class (ε r : ℝ) :
    r ∈ attained w δ ↔ ∃ k : Quotient (valueSetoid (attained w δ) ε), r ∈ valuesInClass w δ k := by
  constructor
  · intro h
    exact ⟨Quotient.mk _ ⟨r, h⟩, h, rfl⟩
  · rintro ⟨_, h, _⟩
    exact h

theorem sub_mem_closure_of_mem_class {ε : ℝ} {k : Quotient (valueSetoid (attained w δ) ε)}
    {r r' : ℝ} (hr : r ∈ valuesInClass w δ k) (hr' : r' ∈ valuesInClass w δ k) :
    r - r' ∈ AddSubgroup.closure (attained w δ ∩ Ioo 0 ε) := by
  obtain ⟨h, hk⟩ := hr
  obtain ⟨h', hk'⟩ := hr'
  exact Quotient.exact (hk.trans hk'.symm)

theorem mem_class_of_sub_mem_closure {ε : ℝ} {k : Quotient (valueSetoid (attained w δ) ε)}
    {r r' : ℝ} (hr : r ∈ attained w δ) (hr' : r' ∈ valuesInClass w δ k)
    (h : r - r' ∈ AddSubgroup.closure (attained w δ ∩ Ioo 0 ε)) : r ∈ valuesInClass w δ k := by
  obtain ⟨h', hk⟩ := hr'
  exact ⟨hr, (Quotient.sound (s := valueSetoid (attained w δ) ε)
    (show (valueSetoid (attained w δ) ε).r ⟨r, hr⟩ ⟨r', h'⟩ from h)).trans hk⟩

/-- An upper division range makes every class of attained values dense within that range. -/
theorem exists_in_class_Ioo (hw : w.Dense) {γ σ ε a b : ℝ} (hσ : 0 < σ) (hε : 0 < ε)
    (hγ : γ ≤ a) (ha : a < b) (hb : b ≤ δ) (hδ : 0 < δ)
    (hdiv : ∀ {t x : D}, t ≠ 0 → 0 < v t → v t < σ →
      x ≠ 0 → γ ≤ v x → ∃ y : D, t * y = x)
    (k : Quotient (valueSetoid (attained w δ) ε)) :
    ∃ r ∈ Ioo a b, r ∈ valuesInClass w δ k := by
  classical
  let G := AddSubgroup.closure (attained w δ ∩ Ioo 0 ε)
  let m := min (min δ σ) (min ε (b - a))
  have hm : 0 < m := lt_min (lt_min hδ hσ) (lt_min hε (sub_pos.mpr ha))
  obtain ⟨t₀, ht₀, htv₀, htm⟩ := hw m hm
  let t : D := Ideal.Quotient.mk (w.cut δ) t₀
  have htδ : w.value t₀ < δ := (htm.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have ht : t ≠ 0 := fun h =>
    htδ.not_ge ((w.mem_cut.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)).resolve_left ht₀)
  have htv : v t = w.value t₀ := w.truncValue_mk ht
  have htp : 0 < v t := htv.symm ▸ htv₀
  have htσ : v t < σ := htv ▸ (htm.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have htε : v t < ε := htv ▸ (htm.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have htl : v t < b - a := htv ▸ (htm.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have htG : v t ∈ G := AddSubgroup.subset_closure ⟨⟨t, ht, rfl⟩, htp, htε⟩
  have hk : ∃ r : ℝ, r ∈ valuesInClass w δ k := by
    refine Quotient.inductionOn k (fun x => ?_)
    exact ⟨x.val, x.property, rfl⟩
  obtain ⟨r, hr⟩ := hk
  obtain ⟨x, hx, hvx⟩ := (show r ∈ attained w δ from hr.choose)
  obtain ⟨j, hj, hjv, hjtop⟩ := exists_truncValue_mem_Ico w δ hx ht htp
  let r' := v (t ^ j * x)
  have hr' : r' ∈ valuesInClass w δ k := by
    apply mem_class_of_sub_mem_closure w δ ⟨t ^ j * x, hj, rfl⟩ hr
    change v (t ^ j * x) - r ∈ G
    rw [hjv, hvx, add_sub_cancel_left]
    simpa [nsmul_eq_mul] using G.nsmul_mem htG j
  have har' : a < r' := by
    have hh : δ - v t ≤ r' := hjtop.1
    linarith
  obtain ⟨n, hn⟩ := exists_nat_add_mul_mem_Ico (show -r' < -a by linarith) htp
  have hn_a : a < r' - n * v t := by linarith [hn.2]
  have hn_b : r' - n * v t < b := by linarith [hn.1]
  have hdown : ∀ i : ℕ, i ≤ n → r' - i * v t ∈ attained w δ := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using hr'.choose
    | succ i ih =>
      intro hin
      obtain ⟨y, hy, hvy⟩ := ih (Nat.le_of_succ_le hin)
      have hnv : (i : ℝ) * v t ≤ (n : ℝ) * v t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le hin) htp.le
      obtain ⟨z, hz⟩ := hdiv ht htp htσ hy (by linarith)
      have htz : t * z ≠ 0 := hz ▸ hy
      refine ⟨z, right_ne_zero_of_mul htz, ?_⟩
      have hval := w.truncValue_mul_of_ne_zero htz
      rw [hz, hvy] at hval
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  refine ⟨r' - n * v t, ⟨hn_a, hn_b⟩, ?_⟩
  apply mem_class_of_sub_mem_closure w δ (hdown n le_rfl) hr'
  have hG := G.neg_mem (G.nsmul_mem htG n)
  change r' - n * v t - r' ∈ G
  convert hG using 1
  simp only [nsmul_eq_mul]
  ring

end Truncation

end DensePacking
end DartLean

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/DensePackingWitness.lean)

section

namespace DartLean.DensePacking

open CompactCatenary.ValuationCuts Set

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (w : RealValuation R) (δ : ℝ)

local notation "D" => R ⧸ w.cut δ
local notation "v" => w.truncValue δ

/-- Linear compactness makes the largest value of a nonzero quotient class attainable. -/
theorem exists_trunc_bestLift (hD : IsLinearlyCompact D D) (L : Ideal D) {x : D} (hx : x ∉ L) :
    ∃ y : D, y - x ∈ L ∧ ∀ z, z - x ∈ L → v z ≤ v y := by
  classical
  let E := {z : D // z - x ∈ L}
  let N : Option E → Ideal D := fun i => i.elim L (fun z => w.truncCut δ (v z.val))
  let C : Option E → D := fun i => i.elim x (fun _ => 0)
  have he : Nonempty E := ⟨⟨x, by simp⟩⟩
  have hfin (s : Finset (Option E)) : ∃ z, ∀ i ∈ s, z - C i ∈ N i := by
    let l := s.filterMap id (by rintro x y u hx hy; simp_all)
    obtain ⟨y, hymax⟩ : ∃ y : E, ∀ z ∈ l, v z.val ≤ v y.val := by
      by_cases hl : l.Nonempty
      · obtain ⟨y, _, hle⟩ := Finset.exists_max_image l (fun z => v z.val) hl
        exact ⟨y, hle⟩
      · exact ⟨Classical.choice he, fun z hz => (hl ⟨z, hz⟩).elim⟩
    refine ⟨y.val, ?_⟩
    rintro (_ | z) hi
    · exact y.property
    · simpa only [C, N, Option.elim, sub_zero, w.mem_truncCut] using
        (Or.inr (hymax z (by simp [l, hi])) : y.val = 0 ∨ v z.val ≤ v y.val)
  obtain ⟨y, hy⟩ := hD.system N C hfin
  have hyL : y - x ∈ L := hy none
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hx (neg_mem_iff.mp (by simpa using hyL))
  refine ⟨y, hyL, fun z hz => ?_⟩
  have hh := hy (some (⟨z, hz⟩ : E))
  change y - 0 ∈ w.truncCut δ (v z) at hh
  rw [sub_zero, w.mem_truncCut] at hh
  exact hh.resolve_left hy0

/-- Values of maximal representatives of nonzero classes in an ideal interval. -/
def factorSupport (L U : Ideal D) : Set ℝ :=
  {b | ∃ x ∈ U, x ∉ L ∧ v x = b ∧ ∀ y, y - x ∈ L → v y ≤ b}

theorem factorSupport_subset_Ico {L U : Ideal D} {γ : ℝ} (hU : U ≤ w.truncCut δ γ) :
    factorSupport w δ L U ⊆ Ico γ δ := by
  rintro b ⟨x, hx, hxL, rfl, _⟩
  have hx0 : x ≠ 0 := fun h => hxL (h.symm ▸ zero_mem _)
  exact ⟨(w.mem_truncCut.mp (hU hx)).resolve_left hx0, w.truncValue_lt hx0⟩

/-- A nonzero scalar index gives a string of maximal representatives whose values are separated
by at least the scalar value. -/
theorem exists_separated_factorSupport (hD : IsLinearlyCompact D D) {L U : Ideal D}
    (hLU : L ≤ U) {t : D} (ht : 0 ≤ v t) :
    ∃ b : Fin (scalarIndex t L U) → ℝ, (∀ i, b i ∈ factorSupport w δ L U) ∧
      ∀ i j, i < j → b i + v t ≤ b j := by
  classical
  by_cases hn : scalarIndex t L U = 0
  · have hfalse (i : Fin (scalarIndex t L U)) : False := by simpa [hn] using i.isLt
    exact ⟨fun i => (hfalse i).elim, fun i => (hfalse i).elim, fun i => (hfalse i).elim⟩
  have hp := Nat.pos_of_ne_zero hn
  obtain ⟨x, hx, hlast⟩ := exists_not_mem_of_scalarIndex_pred hp (t := t) (L := L) (U := U)
  change t ^ (scalarIndex t L U - 1) * x ∉ L at hlast
  have hnot (i : Fin (scalarIndex t L U)) : t ^ i.val * x ∉ L := by
    intro hi
    have hle : i.val ≤ scalarIndex t L U - 1 := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    apply hlast
    rw [hk, pow_add, mul_comm (t ^ i.val), mul_assoc]
    exact L.mul_mem_left _ hi
  choose y hy hymax using fun i => exists_trunc_bestLift w δ hD L (hnot i)
  have hU (i : Fin (scalarIndex t L U)) : y i ∈ U := by
    have hh := add_mem (hLU (hy i)) (U.mul_mem_left (t ^ i.val) hx)
    rwa [sub_add_cancel] at hh
  have hyL (i : Fin (scalarIndex t L U)) : y i ∉ L := by
    intro hi
    apply hnot i
    have hh := sub_mem hi (hy i)
    rwa [sub_sub_cancel] at hh
  refine ⟨fun i => v (y i), fun i => ⟨y i, hU i, hyL i, rfl, ?_⟩, ?_⟩
  · intro z hz
    apply hymax i z
    have hh := add_mem hz (hy i)
    rwa [sub_add_sub_cancel] at hh
  · intro i j hij
    have hstep {a b : ℕ} (hab : a ≤ b) (hb : b < scalarIndex t L U) :
        v (y ⟨a, hab.trans_lt hb⟩) ≤ v (y ⟨b, hb⟩) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hh : t ^ k * y ⟨a, hab.trans_lt hb⟩ - t ^ (a + k) * x ∈ L := by
        rw [pow_add, mul_comm (t ^ a), mul_assoc, ← mul_sub]
        exact L.mul_mem_left _ (hy ⟨a, hab.trans_lt hb⟩)
      have hnon : t ^ k * y ⟨a, hab.trans_lt hb⟩ ≠ 0 := by
        intro h
        rw [h, zero_sub, neg_mem_iff] at hh
        exact hnot ⟨a + k, hb⟩ hh
      have hv := hymax ⟨a + k, hb⟩ _ hh
      rw [w.truncValue_mul_of_ne_zero hnon] at hv
      have hδ : 0 ≤ δ := ht.trans (truncValue_le w δ t)
      linarith [w.truncValue_nonneg hδ (t ^ k)]
    have hi : i.val + 1 < scalarIndex t L U := (Nat.succ_le_of_lt hij).trans_lt j.isLt
    have hh : t * y i - t ^ (i.val + 1) * x ∈ L := by
      rw [pow_succ, mul_comm (t ^ i.val), mul_assoc, ← mul_sub]
      exact L.mul_mem_left _ (hy i)
    have hnon : t * y i ≠ 0 := by
      intro h
      rw [h, zero_sub, neg_mem_iff] at hh
      exact hnot ⟨i.val + 1, hi⟩ hh
    have hv := hymax ⟨i.val + 1, hi⟩ _ hh
    rw [w.truncValue_mul_of_ne_zero hnon, add_comm] at hv
    exact hv.trans (hstep (Nat.succ_le_of_lt hij) j.isLt)

end DartLean.DensePacking

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/DensePackingLayers.lean)

section

namespace DartLean.DensePacking

open CompactCatenary.ValuationCuts IsLocalRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (w : RealValuation R)

local notation "k" => R ⧸ maximalIdeal R
noncomputable local instance : Field k := Ideal.Quotient.field _

/-- The layer of an ideal in a truncated ring, realized inside the base layer. -/
def idealLayer {δ : ℝ} (A : Ideal (R ⧸ w.cut δ)) (β : ℝ) : Submodule k (w.Layer β) where
  carrier := {z | ∃ x : w.cut β, Ideal.Quotient.mk (w.cut δ) (x : R) ∈ A ∧ w.layerMk β x = z}
  zero_mem' := ⟨0, by simp, map_zero _⟩
  add_mem' := by
    rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a + b, ?_, map_add _ _ _⟩
    simpa only [Submodule.coe_add, map_add] using A.add_mem ha hb
  smul_mem' r := by
    rintro x ⟨a, ha, rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨r • a, ?_, ?_⟩
    · change Ideal.Quotient.mk (w.cut _) (r * (a : R)) ∈ A
      rw [map_mul]
      exact A.mul_mem_left _ ha
    · rw [w.mk_smul_layer, map_smul]

theorem idealLayer_mono {δ : ℝ} {L U : Ideal (R ⧸ w.cut δ)} (hLU : L ≤ U) (β : ℝ) :
    idealLayer w L β ≤ idealLayer w U β := by
  rintro z ⟨x, hx, rfl⟩
  exact ⟨x, hLU hx, rfl⟩

private theorem layerMk_eq_iff {β : ℝ} {x y : w.cut β} :
    w.layerMk β x = w.layerMk β y ↔ (x : R) - (y : R) ∈ w.strictCut β :=
  Submodule.Quotient.eq _

theorem idealLayer_map_truncMap {δ s β : ℝ} (hs : s ≤ δ) (hβ : β < s)
    (A : Ideal (R ⧸ w.cut δ)) :
    idealLayer w (A.map (w.truncMap hs)) β = idealLayer w A β := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hey⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (w.truncMap_surjective hs)).mp hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [w.truncMap_mk] at hey
    have hh := w.cut_le_strictCut hβ (Ideal.Quotient.eq.mp hey)
    have ham : a ∈ w.cut β := by
      have hh' := (w.cut β).add_mem (w.strictCut_le_cut β hh) x.property
      rwa [sub_add_cancel] at hh'
    exact ⟨⟨a, ham⟩, hy, (layerMk_eq_iff w).mpr hh⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, by simpa only [w.truncMap_mk] using Ideal.mem_map_of_mem (w.truncMap hs) hx, rfl⟩

/-- An ideal-specific upper shift induces an isomorphism on the two layers. -/
theorem idealLayer_finrank_shift {δ α : ℝ}
    (A : Ideal (R ⧸ w.cut δ)) {a : R} (ha : a ≠ 0)
    (hβ : α + w.value a < δ)
    (hdiv : ∀ x ∈ A, x ∈ w.truncCut δ (α + w.value a) →
      ∃ y ∈ A, y ∈ w.truncCut δ α ∧ Ideal.Quotient.mk (w.cut δ) a * y = x) :
    Module.finrank k (idealLayer w A α) = Module.finrank k (idealLayer w A (α + w.value a)) := by
  let f := w.layerMul a ha α
  have hmap : (idealLayer w A α).map f = idealLayer w A (α + w.value a) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨w.cutMul a ha α x, ?_, w.layerMul_mk a ha α x⟩
      change Ideal.Quotient.mk (w.cut δ) (a * (x : R)) ∈ A
      rw [map_mul]
      exact A.mul_mem_left _ hx
    · rintro ⟨x, hx, rfl⟩
      have hxm : Ideal.Quotient.mk (w.cut δ) (x : R) ∈ w.truncCut δ (α + w.value a) :=
        Ideal.mem_map_of_mem _ x.property
      obtain ⟨y, hy, hyt, heq⟩ := hdiv _ hx hxm
      obtain ⟨b, hb, hby⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hyt
      let u : w.cut α := ⟨b, hb⟩
      refine ⟨w.layerMk α u, ⟨u, hby.symm ▸ hy, rfl⟩, ?_⟩
      change w.layerMul a ha α (w.layerMk α u) = _
      rw [w.layerMul_mk, layerMk_eq_iff]
      apply w.cut_le_strictCut hβ
      apply Ideal.Quotient.eq.mp
      change Ideal.Quotient.mk (w.cut δ) (a * b) = _
      rwa [map_mul, hby]
  rw [← hmap]
  exact ((idealLayer w A α).equivMapOfInjective f (w.layerMul_injective a ha α)).finrank_eq

theorem idealLayer_finrank_shift_at_smaller {δ s β : ℝ} (hs : s ≤ δ)
    (A : Ideal (R ⧸ w.cut δ)) {t : R ⧸ w.cut δ} (htz : t ≠ 0)
    (htp : 0 < w.truncValue δ t) (hts : w.truncValue δ t < s) (hβ : β < s)
    (hdiv : ∀ x ∈ A.map (w.truncMap hs), x ∈ w.truncCut s β →
      ∃ y ∈ A.map (w.truncMap hs), y ∈ w.truncCut s (β - w.truncValue δ t) ∧
        w.truncMap hs t * y = x) :
    Module.finrank k (idealLayer w A (β - w.truncValue δ t)) =
      Module.finrank k (idealLayer w A β) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
  have ha : a ≠ 0 := fun h => htz (by rw [h, map_zero])
  have hav := w.truncValue_mk htz
  have he : β - w.truncValue δ (Ideal.Quotient.mk (w.cut δ) a) + w.value a = β := by
    rw [hav, sub_add_cancel]
  have hβ' : β - w.truncValue δ (Ideal.Quotient.mk (w.cut δ) a) < s := by linarith
  rw [← idealLayer_map_truncMap w hs hβ A, ← idealLayer_map_truncMap w hs hβ' A]
  have h := idealLayer_finrank_shift w (A.map (w.truncMap hs)) ha (he.symm ▸ hβ) (by
    simp only [he]
    simpa only [w.truncMap_mk] using hdiv)
  rwa [he] at h


/-- A class with a best representative at a given value contributes a strict jump
between the corresponding ideal layers, and every strict jump is obtained this way. -/
theorem mem_factorSupport_iff_idealLayer_lt {δ β : ℝ} {L U : Ideal (R ⧸ w.cut δ)}
    (hLU : L ≤ U) :
    β ∈ factorSupport w δ L U ↔ idealLayer w L β < idealLayer w U β := by
  let q := Ideal.Quotient.mk (w.cut δ)
  constructor
  · rintro ⟨x, hx, hxL, hv, hbest⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx0 : q r ≠ 0 := fun h => hxL (h.symm ▸ zero_mem _)
    have hsv := (w.truncValue_mk hx0).symm.trans hv
    let u : w.cut β := ⟨r, Or.inr hsv.ge⟩
    refine lt_of_le_not_ge (idealLayer_mono w hLU _) (fun h => ?_)
    obtain ⟨y, hy, hye⟩ := h (show w.layerMk β u ∈ idealLayer w U β from ⟨u, hx, rfl⟩)
    have hh := (layerMk_eq_iff w).mp hye.symm
    let z := q r - q (y : R)
    have hzL : z - q r ∈ L := by
      change q r - q (y : R) - q r ∈ L
      rw [show q r - q (y : R) - q r = -(q (y : R)) by abel]
      exact L.neg_mem hy
    have hz0 : z ≠ 0 := fun h => hxL (sub_eq_zero.mp h ▸ hy)
    have hzv := (w.mem_strictCut.mp hh).resolve_left (fun h => hz0 (by
      change q r - q (y : R) = 0
      rw [← map_sub, h, map_zero]))
    have hvz : w.truncValue δ z = w.value (r - (y : R)) := by
      change w.truncValue δ (q r - q (y : R)) = _
      rw [← map_sub]
      exact w.truncValue_mk (by simpa only [map_sub] using hz0)
    exact hzv.not_ge (hvz ▸ hbest z hzL)
  · intro h
    obtain ⟨z, hzU, hzL⟩ := exists_mem_notMem_of_lt h
    obtain ⟨x, hxU, rfl⟩ := hzU
    have hx : q (x : R) ∉ L := fun hh => hzL ⟨x, hh, rfl⟩
    have hx0 : q (x : R) ≠ 0 := fun h => hx (h.symm ▸ zero_mem _)
    have hxR0 : (x : R) ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    have hv : w.value (x : R) = β := by
      apply le_antisymm ?_ (x.property.resolve_left hxR0)
      by_contra! hlt
      have hz := (w.layerMk_eq_zero x).mpr (Or.inr hlt)
      exact hzL (hz.symm ▸ zero_mem _)
    refine ⟨q (x : R), hxU, hx, (w.truncValue_mk hx0).trans hv, fun y hy => ?_⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_sub, neg_mem_iff] at hy
      exact hx hy
    by_contra! hyβ
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hb0 : b ≠ 0 := fun h => hy0 (by rw [h, map_zero])
    have hbs : b ∈ w.strictCut β := Or.inr ((w.truncValue_mk hy0) ▸ hyβ)
    have hbw := w.strictCut_le_cut β hbs
    let a : w.cut β := x - ⟨b, hbw⟩
    apply hzL
    refine ⟨a, ?_, (layerMk_eq_iff w).mpr ?_⟩
    · change q ((x : R) - b) ∈ L
      rw [map_sub]
      exact neg_mem_iff.mp (by rwa [neg_sub])
    · change (x : R) - b - (x : R) ∈ w.strictCut β
      rw [show (x : R) - b - (x : R) = -b by abel]
      exact (w.strictCut β).neg_mem hbs

end DartLean.DensePacking

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/DensePackingBound.lean)

section

namespace DartLean.DensePacking

open CompactCatenary.ValuationCuts IsLocalRing Set Filter
open scoped Topology

private theorem card_active_le {n d : ℕ} (f : ℕ → ℕ) (hf : Monotone f) (hn : f n ≤ d) :
    (Finset.univ.filter fun i : Fin n => f i < f (i.val + 1)).card ≤ d := by
  classical
  calc
    _ ≤ (Finset.range d).card := by
      apply Finset.card_le_card_of_injOn (fun i : Fin n => f i)
      · intro i hi
        exact Finset.mem_range.mpr
          (((Finset.mem_filter.mp hi).2).trans_le ((hf (Nat.succ_le_of_lt i.isLt)).trans hn))
      · intro i hi j hj he
        apply Fin.ext
        rcases lt_trichotomy i.val j.val with h | h | h
        · exact (((Finset.mem_filter.mp hi).2).trans_le (hf (Nat.succ_le_of_lt h))).ne he |>.elim
        · exact h
        · exact (((Finset.mem_filter.mp hj).2).trans_le (hf (Nat.succ_le_of_lt h))).ne he.symm |>.elim
    _ = _ := Finset.card_range d

private theorem local_closure_pattern {κ : Type*} {n d : ℕ}
    (C : κ → Set ℝ) (P : Fin n → Set ℝ) (f : ℕ → ℝ → ℕ)
    {γ l s : ℝ} (hlγ : γ ≤ l) (hls : l < s)
    (hmono : ∀ z, Monotone (fun i => f i z))
    (hwidth : ∀ z ∈ Ioo l s, f n z ≤ d)
    (hdense : ∀ k a b, γ ≤ a → a < b → b ≤ s → ∃ z ∈ Ioo a b, z ∈ C k)
    (hloc : ∀ k z z', z ∈ Ioo l s → z' ∈ Ioo l s → z ∈ C k → z' ∈ C k →
      ∀ i ≤ n, f i z = f i z')
    (hP : ∀ z ∈ Ioo l s, ∀ i, z ∈ P i ↔ (∃ k, z ∈ C k) ∧ f i z < f (i.val + 1) z) :
    ∃ active : κ → Finset (Fin n), (∀ k, (active k).card ≤ d) ∧
      ∀ z ∈ Ioo l s, ∀ i, z ∈ closure (P i) ↔ ∃ k, i ∈ active k := by
  classical
  choose r hr hrC using fun k => hdense k l s hlγ hls le_rfl
  let act (k : κ) : Finset (Fin n) :=
    Finset.univ.filter fun i => f i (r k) < f (i.val + 1) (r k)
  refine ⟨act, fun k => card_active_le _ (hmono (r k)) (hwidth _ (hr k)), ?_⟩
  have hact (i : Fin n) (k : κ) {z : ℝ} (hz : z ∈ Ioo l s) (hzk : z ∈ C k) :
      i ∈ act k ↔ f i z < f (i.val + 1) z := by
    simp only [act, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hloc k _ _ (hr k) hz (hrC k) hzk _ i.isLt.le,
      hloc k _ _ (hr k) hz (hrC k) hzk _ (Nat.succ_le_of_lt i.isLt)]
  intro z hz i
  constructor
  · intro hm
    obtain ⟨x, hx, hxi⟩ := (mem_closure_iff.mp hm) (Ioo l s) isOpen_Ioo hz
    obtain ⟨⟨k, hk⟩, hlt⟩ := (hP x hx i).mp hxi
    exact ⟨k, (hact i k hx hk).mpr hlt⟩
  · rintro ⟨k, hik⟩
    rw [mem_closure_iff]
    intro o ho hzo
    obtain ⟨a, b, hab, hs⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp ((ho.inter isOpen_Ioo).mem_nhds (show z ∈ o ∩ Ioo l s from ⟨hzo, hz⟩))
    let a' := max a l
    let b' := min b s
    have haz : a' < z := max_lt hab.1 hz.1
    have hzb : z < b' := lt_min hab.2 hz.2
    obtain ⟨y, hy, hyC⟩ := hdense k a' b' (hlγ.trans (le_max_right _ _)) (haz.trans hzb) (min_le_right _ _)
    have hyo := hs (show y ∈ Ioo a b from ⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩)
    exact ⟨y, hyo.1, (hP y hyo.2 i).mpr ⟨⟨k, hyC⟩, (hact i k hyo.2 hyC).mp hik⟩⟩

section Truncation

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (w : RealValuation R)

local notation "k" => R ⧸ maximalIdeal R
noncomputable local instance : Field k := Ideal.Quotient.field _

/-- Each ideal of each smaller cut admits multiplication shifts in an interval below its top. -/
def HasUpperShifts (δ : ℝ) : Prop :=
  ∀ s, 0 < s → s ≤ δ → ∀ A : Ideal (R ⧸ w.cut s),
    ∃ γ ε : ℝ, 0 < γ ∧ γ < s ∧ 0 < ε ∧
      ∀ {β : ℝ}, γ ≤ β → β < s → ∀ {t : R ⧸ w.cut s},
      0 < w.truncValue s t → w.truncValue s t < ε →
      ∀ x ∈ A, x ∈ w.truncCut s β →
        ∃ y ∈ A, y ∈ w.truncCut s (β - w.truncValue s t) ∧ t * y = x

private theorem exists_left_layer_constancy {δ γ ε₀ : ℝ}
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hsh : HasUpperShifts w δ)
    (hstable : ∀ {ε}, 0 < ε → ε ≤ ε₀ →
      valueSetoid (attained w δ) ε = valueSetoid (attained w δ) ε₀)
    {n : ℕ} (A : ℕ → Ideal (R ⧸ w.cut δ)) {s : ℝ} (hs : s ∈ Ioc γ δ) :
    ∃ l ∈ Ico γ s, ∀ (c : Quotient (valueSetoid (attained w δ) ε₀)) r r',
      r ∈ Ioo l s → r' ∈ Ioo l s → r ∈ valuesInClass w δ c → r' ∈ valuesInClass w δ c →
      ∀ i ≤ n, Module.finrank k (idealLayer w (A i) r) = Module.finrank k (idealLayer w (A i) r') := by
  classical
  have hs0 : 0 < s := hγ.trans hs.1
  let B (i : Fin (n + 1)) := (A i).map (w.truncMap hs.2)
  choose g e hg hgs he hshift using fun i => hsh s hs0 hs.2 (B i)
  let N := (Finset.univ : Finset (Fin (n + 1)))
  have hN : N.Nonempty := Finset.univ_nonempty
  let G := max γ (N.sup' hN g)
  let E := N.inf' hN e
  have hG : G < s := max_lt hs.1 ((Finset.sup'_lt_iff hN).mpr fun i _ => hgs i)
  have hE : 0 < E := (Finset.lt_inf'_iff hN).mpr fun i _ => he i
  let l := (G + s) / 2
  let ε := min ε₀ (min E ((s - G) / 8))
  have hε : 0 < ε := lt_min hε₀ (lt_min hE (by linarith))
  have hε₁ : ε ≤ ε₀ := min_le_left _ _
  have hεE : ε ≤ E := (min_le_right _ _).trans (min_le_left _ _)
  have hεG : ε ≤ (s - G) / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hγG : γ ≤ G := le_max_left _ _
  have hlG : G < l := by dsimp [l]; linarith
  have hls : l < s := by dsimp [l]; linarith
  refine ⟨l, ⟨hγG.trans hlG.le, hls⟩, ?_⟩
  have hstep {r r' : ℝ} {c : Quotient (valueSetoid (attained w δ) ε₀)}
      (hr : r ∈ Ioo l s) (hr' : r' ∈ Ioo l s)
      (hc : r ∈ valuesInClass w δ c) (hc' : r' ∈ valuesInClass w δ c)
      (hrr' : r ≤ r') (i : ℕ) (hi : i ≤ n) :
      Module.finrank k (idealLayer w (A i) r) = Module.finrank k (idealLayer w (A i) r') := by
    let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have he' : r' - r ∈ AddSubgroup.closure (attained w δ ∩ Ioo 0 ε) := by
      obtain ⟨h, hc₀⟩ := hc
      obtain ⟨h', hc₁⟩ := hc'
      have hrel := Quotient.exact (hc₁.trans hc₀.symm)
      rw [← hstable hε hε₁] at hrel
      exact hrel
    refine eq_of_sub_mem_closure_of_shift (fun x => Module.finrank k (idealLayer w (A i) x))
      hε inter_subset_right hrr' he' (fun {x z} hz hx hxr => ?_)
    obtain ⟨⟨t, htz, htv⟩, hzp, hzε⟩ := hz
    have hβs : x + z < s := hxr.trans_lt hr'.2
    have hGx : G ≤ x := by dsimp [l] at hr; linarith [hr.1]
    have hgj : g j ≤ G :=
      (Finset.le_sup' g (Finset.mem_univ j)).trans (le_max_right _ _)
    have htE : w.truncValue δ t < e j := by
      rw [htv]
      exact hzε.trans_le (hεE.trans (Finset.inf'_le e (Finset.mem_univ j)))
    have hts : w.truncValue δ t < s := by rw [htv]; linarith
    have htpos : 0 < w.truncValue δ t := htv.symm ▸ hzp
    have hpt := w.truncValue_truncMap hs.2 ((w.truncMap_ne_zero_iff hs.2).mpr ⟨htz, hts⟩)
    have hshift' := idealLayer_finrank_shift_at_smaller w hs.2 (A i) htz htpos hts hβs (by
      have hh := hshift j ((hgj.trans hGx).trans (le_add_of_nonneg_right hzp.le)) hβs
        (hpt.symm ▸ htpos) (hpt.symm ▸ htE)
      simpa only [hpt] using hh)
    rwa [htv, add_sub_cancel_right] at hshift'
  intro c r r' hr hr' hc hc' i hi
  rcases le_total r r' with h | h
  · exact hstep hr hr' hc hc' h i hi
  · exact (hstep hr' hr hc' hc h i hi).symm

/-- A fixed finite ideal chain in the high cut has a uniform bound on the rescaled total
scalar index as the positive scalar value tends to zero. -/
theorem exists_high_cut_bound {δ : ℝ} (hδ : 0 < δ) (hw : w.Dense)
    (hD : IsLinearlyCompact (R ⧸ w.cut δ) (R ⧸ w.cut δ))
    (hsh : HasUpperShifts w δ) {d : ℕ}
    (hfinite : ∀ β, Module.Finite k (w.Layer β))
    (hwidth : ∀ β, 0 ≤ β → β < δ → Module.finrank k (w.Layer β) ≤ d) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < δ ∧ 0 ≤ M ∧
      ∀ (n : ℕ) (A : ℕ →o Ideal (R ⧸ w.cut δ)), A n ≤ w.truncCut δ γ →
      ∀ η > 0, ∃ ε > 0, ∀ t : R ⧸ w.cut δ,
        0 < w.truncValue δ t → w.truncValue δ t < ε →
        w.truncValue δ t * (↑(∑ i ∈ Finset.range n, scalarIndex t (A i) (A (i + 1))) : ℝ)
          ≤ M + η := by
  classical
  obtain ⟨γ, σ, hγ, hγδ, hσ, htop⟩ := hsh δ hδ le_rfl ⊤
  have hDfin := AB5Ring.P_85_left hD.isAB5Star
  obtain ⟨ε₀, hε₀, hstable⟩ :=
    exists_stable_valueSetoid fun ε hε => finite_valueClasses w δ hδ hw hDfin hε
  let κ := Quotient (valueSetoid (attained w δ) ε₀)
  have : Finite κ := (finite_valueClasses w δ hδ hw hDfin hε₀).1
  let : Fintype κ := Fintype.ofFinite κ
  let M := (Fintype.card κ * d : ℕ) * (δ - γ)
  refine ⟨γ, M, hγ, hγδ, mul_nonneg (by positivity) (sub_nonneg.mpr hγδ.le), ?_⟩
  intro n A hAn η hη
  let P (i : Fin n) := factorSupport w δ (A i) (A (i.val + 1))
  let Q (i : Fin n) := closure (P i)
  have hsub (i : Fin n) : Q i ⊆ Icc γ δ :=
    closure_minimal ((factorSupport_subset_Ico w δ
      ((A.monotone (Nat.succ_le_of_lt i.isLt)).trans hAn)).trans Ico_subset_Icc_self)
      isClosed_Icc
  have hQ (i : Fin n) : IsCompact (Q i) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (hsub i)
  have hdiv {t x : R ⧸ w.cut δ} (_ht : t ≠ 0) (htp : 0 < w.truncValue δ t)
      (htσ : w.truncValue δ t < σ) (hx : x ≠ 0) (hxγ : γ ≤ w.truncValue δ x) :
      ∃ y, t * y = x := by
    obtain ⟨y, _, _, h⟩ := htop hxγ (w.truncValue_lt hx) htp htσ x (Submodule.mem_top)
      (w.mem_truncCut.mpr (Or.inr le_rfl))
    exact ⟨y, h⟩
  let f (i : ℕ) (β : ℝ) := Module.finrank k (idealLayer w (A i) β)
  have hmono (β : ℝ) : Monotone (fun i => f i β) := by
    let := hfinite β
    exact fun _ _ h => Submodule.finrank_mono (idealLayer_mono w (A.monotone h) β)
  have hlocal (s : ℝ) (hs : s ∈ Ioc γ δ) :
      ∃ l < s, ∃ active : κ → Finset (Fin n), (∀ c, (active c).card ≤ d) ∧
        ∀ z ∈ Ioo l s, ∀ i, z ∈ Q i ↔ ∃ c, i ∈ active c := by
    obtain ⟨l, hl, hloc⟩ := exists_left_layer_constancy w hγ hε₀ hsh hstable A hs (n := n)
    refine ⟨l, hl.2, local_closure_pattern (valuesInClass w δ) P f hl.1 hl.2 hmono
      (fun z hz => ?_) (fun c a b ha hab hbs => ?_) hloc (fun z hz i => ?_)⟩
    · let := hfinite z
      exact (idealLayer w (A n) z).finrank_le.trans
        (hwidth z (hγ.le.trans (hl.1.trans hz.1.le)) (hz.2.trans_le hs.2))
    · exact exists_in_class_Ioo w δ hw hσ hε₀ ha hab (hbs.trans hs.2) hδ hdiv c
    · let := hfinite z
      have hh := idealLayer_mono w (A.monotone (Nat.le_succ i.val)) z
      have he : z ∈ P i ↔ f i z < f (i.val + 1) z := by
        rw [show z ∈ P i ↔ _ from mem_factorSupport_iff_idealLayer_lt w
          (A.monotone (Nat.le_succ i.val))]
        constructor
        · exact Submodule.finrank_lt_finrank_of_lt
        · intro h
          exact lt_of_le_of_ne hh (fun e => h.ne (congrArg (fun p : Submodule k (w.Layer z) =>
            Module.finrank k p) e))
      constructor
      · intro hp
        have hlt := he.mp hp
        obtain ⟨x, _, hx, hv, _⟩ := hp
        have hx0 : x ≠ 0 := fun h => hx (h.symm ▸ zero_mem _)
        refine ⟨(mem_attained_iff_exists_class w δ ε₀ z).mp ⟨x, hx0, hv⟩, hlt⟩
      · exact fun hz => he.mpr hz.2
  have hη' : (Fintype.card κ * d : ℕ) * max (δ - γ) 0 < M + η := by
    rw [max_eq_left (sub_nonneg.mpr hγδ.le)]
    exact lt_add_of_pos_right _ hη
  have hpack := eventually_scalar_mul_sum_le_of_local_pattern hQ hsub hlocal hη'
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hpack
  refine ⟨ε, hε, fun t ht htε => ?_⟩
  let I (i : Fin n) := scalarIndex t (A i) (A (i.val + 1))
  choose b hb hbsep using fun i : Fin n =>
    exists_separated_factorSupport w δ hD (A.monotone (Nat.le_succ i.val)) ht.le
  have hgood := hεball (show w.truncValue δ t ∈ Metric.ball 0 ε by
    simpa [Real.dist_eq, abs_of_pos ht] using htε) I b ht.le
      (fun i j => subset_closure (hb i j)) hbsep
  rw [Nat.cast_sum]
  apply le_of_lt
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    (scalarIndex t (A i) (A (i + 1)) : ℝ)) n]
  exact hgood


end Truncation
end DartLean.DensePacking

end
