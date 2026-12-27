module

public import DartLean.Slop.Modules.CountablyGeneratedModule
public import DartLean.Slop.Dimension.CountablyPresentedFlat

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

/-! # Jensen's Theorem 1 at weak dimension `≤ 1`: countably generated left ideals

C. U. Jensen, *On homological dimensions of rings with countably generated ideals*, Math. Scand.
**18** (1966) 97–105, **Theorem 1**: if every left ideal of `R` is countably generated then
`l.gl.dim R ≤ w.gl.dim R + 1`.  `CountablyPresentedFlat.lean` proves Jensen's Lemma 2 (a flat
module with a countably generated presentation kernel over `ℕ →₀ R` has `pd ≤ 1`) and the case
`w.gl.dim ≤ 1` for a *countable* ring.  This file removes the countability of the ring:

* `CountablyGeneratedIdeals.countablyGeneratedSubmodules_finsupp` — if every left ideal is
  countably generated, so is every submodule of `ℕ →₀ R` (Jensen, proof of Theorem 1; induction
  on the support bound via the last coordinate, then a countable union);
* `CountablyGeneratedIdeals.globalDimension_le_two_of_weakGlobalDim_le_one` — every left ideal
  countably generated and `w.gl.dim R ≤ 1` ⟹ `l.gl.dim R ≤ 2`. -/

namespace CountablyGeneratedIdeals

variable {R : Type u} [Ring R]

/-- One step of the filtration: if every submodule below `X` is countably spanned, every
submodule of `N` is countably generated, and `f : M → N` has `Y ⊓ ker f ≤ X`, then every
submodule below `Y` is countably spanned. -/
theorem countablyGeneratedBelow_of_map {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {X Y : Submodule R M} (f : M →ₗ[R] N)
    (hX : CountablyGeneratedBelow R X) (hN : CountablyGeneratedSubmodules R N)
    (hYX : Y ⊓ LinearMap.ker f ≤ X) : CountablyGeneratedBelow R Y := by
  classical
  intro P hPY
  obtain ⟨s₁, hs₁, hspan₁⟩ := hX (P ⊓ LinearMap.ker f)
    (le_trans (inf_le_inf_right _ hPY) hYX)
  obtain ⟨s₂, hs₂, hspan₂⟩ := hN (P.map f)
  have hmem : ∀ z : s₂, ∃ y : M, y ∈ P ∧ f y = (z : N) := by
    rintro ⟨z, hz⟩
    have : z ∈ P.map f := by rw [← hspan₂]; exact Submodule.subset_span hz
    obtain ⟨y, hy, rfl⟩ := this
    exact ⟨y, hy, rfl⟩
  choose lift hliftP hliftEq using hmem
  have hcount : (Set.range lift).Countable := by
    have : Countable s₂ := hs₂.to_subtype
    exact Set.countable_range lift
  refine ⟨s₁ ∪ Set.range lift, hs₁.union hcount, ?_⟩
  have hsub₁ : Submodule.span R s₁ ≤ P := hspan₁ ▸ inf_le_left
  have hsub₂ : Submodule.span R (Set.range lift) ≤ P := by
    rw [Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    exact hliftP z
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_union]
    exact sup_le hsub₁ hsub₂
  · intro x hx
    have hximg : f x ∈ Submodule.map f (Submodule.span R (Set.range lift)) := by
      rw [Submodule.map_span]
      have himg : f '' Set.range lift = s₂ := by
        refine Set.Subset.antisymm ?_ ?_
        · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
          rw [hliftEq z]
          exact z.property
        · intro z hz
          exact ⟨lift ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, hliftEq ⟨z, hz⟩⟩
      rw [himg, hspan₂]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hximg
    have hdiff : x - y ∈ P ⊓ LinearMap.ker f :=
      ⟨P.sub_mem hx (hsub₂ hy), by simp [LinearMap.mem_ker, hxy]⟩
    have hx' : x = (x - y) + y := by abel
    rw [hx', Submodule.span_union]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hspan₁ ▸ hdiff))
      (Submodule.mem_sup_right hy)

/-- The finitely supported sequences vanishing from index `n` on. -/
abbrev stageSub (R : Type u) [Ring R] (n : ℕ) : Submodule R (ℕ →₀ R) :=
  Finsupp.supported R R (Set.Iio n)

theorem countablyGeneratedBelow_stageSub (h : CountablyGeneratedSubmodules R R) (n : ℕ) :
    CountablyGeneratedBelow R (stageSub R n) := by
  induction n with
  | zero =>
    intro P hP
    refine ⟨∅, Set.countable_empty, ?_⟩
    rw [Submodule.span_empty]
    refine le_antisymm bot_le fun x hx ↦ ?_
    have hx' : x ∈ Finsupp.supported R R (Set.Iio 0) := hP hx
    rw [Finsupp.mem_supported] at hx'
    have : x.support = ∅ := by
      ext i
      simpa using fun hi ↦ (Nat.not_lt_zero i (hx' hi))
    simp [Finsupp.support_eq_empty.mp this]
  | succ n ih =>
    refine countablyGeneratedBelow_of_map (FunLike.evalLinearMap R (ℕ →₀ R) n) ih h ?_
    rintro x ⟨hx, hx0⟩
    have hx : x ∈ Finsupp.supported R R (Set.Iio (n + 1)) := hx
    have hx0 : x ∈ LinearMap.ker (FunLike.evalLinearMap R (ℕ →₀ R) n) := hx0
    change x ∈ Finsupp.supported R R (Set.Iio n)
    rw [Finsupp.mem_supported] at hx ⊢
    intro i hi
    have hlt : i < n + 1 := hx hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | rfl
    · exact h'
    · exact absurd (by simpa using hx0) (Finsupp.mem_support_iff.mp hi)

/-- **Jensen (proof of Theorem 1)**: if every left ideal of `R` is countably generated, so is
every submodule of the countable free module `ℕ →₀ R`. -/
theorem countablyGeneratedSubmodules_finsupp (h : CountablyGeneratedSubmodules R R) :
    CountablyGeneratedSubmodules R (ℕ →₀ R) := by
  intro P
  choose s hs hspan using fun n : ℕ ↦
    countablyGeneratedBelow_stageSub h n (P ⊓ stageSub R n) inf_le_right
  refine ⟨⋃ n, s n, Set.countable_iUnion hs, ?_⟩
  rw [Submodule.span_iUnion]
  simp_rw [hspan]
  refine le_antisymm (iSup_le fun n ↦ inf_le_left) fun x hx ↦ ?_
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i ∈ x.support, i < m :=
    ⟨x.support.sup id + 1, fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
  exact Submodule.mem_iSup_of_mem m ⟨hx, (Finsupp.mem_supported R x).mpr fun i hi ↦ hm i hi⟩

/-- A countably spanned submodule is the span of the range of a sequence. -/
theorem exists_seq_of_countable {M : Type*} [AddCommGroup M] [Module R M] {s : Set M}
    (hs : s.Countable) : ∃ b : ℕ → M, Submodule.span R (Set.range b) = Submodule.span R s := by
  have hs0 : (insert 0 s).Countable := hs.insert 0
  obtain ⟨b, hb⟩ := (Set.countable_iff_exists_surjective (Set.insert_nonempty 0 s)).mp hs0
  refine ⟨fun n ↦ (b n : M), ?_⟩
  have hr : Set.range (fun n ↦ (b n : M)) = insert 0 s := by
    ext y
    refine ⟨fun ⟨n, hn⟩ ↦ hn ▸ (b n).property, fun hy ↦ ?_⟩
    obtain ⟨n, hn⟩ := hb ⟨y, hy⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  rw [hr, Submodule.span_insert_zero]

/-- **Jensen, Lemma 2 for ideals**: if every left ideal of `R` is countably generated, a flat
left ideal has projective dimension `≤ 1`. -/
theorem hasProjectiveDimensionLE_one_ideal (h : CountablyGeneratedSubmodules R R) (I : Ideal R)
    (hI : IsFlat R I) : HasProjectiveDimensionLE (ModuleCat.of R I) 1 := by
  obtain ⟨s, hs, hspan⟩ := h I
  obtain ⟨b, hb⟩ := exists_seq_of_countable (R := R) hs
  have hbI : ∀ n, b n ∈ I := fun n ↦ by
    rw [← hspan, ← hb]; exact Submodule.subset_span ⟨n, rfl⟩
  let m : ℕ → I := fun n ↦ ⟨b n, hbI n⟩
  set φ : (ℕ →₀ R) →ₗ[R] I := Finsupp.linearCombination R m
  have hφ : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    refine Submodule.map_injective_of_injective I.injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_top, I.range_subtype, ← Set.range_comp]
    exact hb.trans hspan
  obtain ⟨t, ht, htspan⟩ := countablyGeneratedSubmodules_finsupp h (LinearMap.ker φ)
  obtain ⟨c, hc⟩ := exists_seq_of_countable (R := R) ht
  exact CountablyPresentedFlat.hasProjectiveDimensionLE_one_of_isFlat hI φ hφ c (hc.trans htspan)

/-- **Jensen's Theorem 1 at weak dimension `≤ 1`**: if every left ideal of `R` is countably
generated and `w.gl.dim R ≤ 1`, then `l.gl.dim R ≤ 2`. -/
theorem globalDimension_le_two_of_weakGlobalDim_le_one (h : CountablyGeneratedSubmodules R R)
    (hw : weakGlobalDim R ≤ 1) : globalDimension.{u} R ≤ 2 := by
  have := globalDimension_le_succ_of_forall_ideal R 1 fun I ↦
    hasProjectiveDimensionLE_one_ideal h I (isFlat_ideal_of_weakGlobalDim_le_one hw I)
  simpa using this

end CountablyGeneratedIdeals

end DartLean
