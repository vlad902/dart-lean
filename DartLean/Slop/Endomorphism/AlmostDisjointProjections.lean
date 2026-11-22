module

public import DartLean.Slop.Endomorphism.EndFinsupp
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

namespace DartLean

/-! # Almost-disjoint coordinate projections on `ℕ →₀ ℚ`

`B x` (`x : ℕ → Bool`) is the set of codes of the finite prefixes of the branch `x`: a family of
`𝔠` infinite subsets of `ℕ`, pairwise with finite intersection.  `proj s` is the coordinate
projection of `ℕ →₀ ℚ` onto `s`; `proj s * proj t = proj (s ∩ t)`, and `proj s` has finite rank
iff `s` is finite.  `embed β` / `restrict β` are the partial-permutation matrices of an injection
`β : ℕ → ℕ`, with `restrict β * proj s * embed β = 1` whenever `range β ⊆ s`.

Used for `R_58` and `R_174` (`PROP_000148`; see `MaxRingIND.not_P_148_left_of_dual`). -/

namespace AlmostDisjointProj

/-- Code of the length-`n` prefix of the branch `x`. -/
def pre (x : ℕ → Bool) (n : ℕ) : ℕ := Encodable.encode ((List.range n).map x)

theorem pre_eq {x y : ℕ → Bool} {n m : ℕ} (h : pre x n = pre y m) :
    n = m ∧ ∀ i < n, x i = y i := by
  have hl : (List.range n).map x = (List.range m).map y := Encodable.encode_injective h
  have hnm : n = m := by simpa using congrArg List.length hl
  subst hnm
  refine ⟨rfl, fun i hi => ?_⟩
  have := congrArg (fun l => l[i]?) hl
  simpa [List.getElem?_map, List.getElem?_range hi] using this

theorem pre_injective (x : ℕ → Bool) : Function.Injective (pre x) :=
  fun _ _ h => (pre_eq h).1

/-- The branch set of `x`. -/
def B (x : ℕ → Bool) : Set ℕ := Set.range (pre x)

theorem B_infinite (x : ℕ → Bool) : (B x).Infinite :=
  Set.infinite_range_of_injective (pre_injective x)

/-- Distinct branches share only finitely many prefixes. -/
theorem B_inter_finite {x y : ℕ → Bool} (hxy : x ≠ y) : (B x ∩ B y).Finite := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hxy
  refine ((Set.finite_Iic k).image (pre x)).subset ?_
  rintro _ ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
  refine ⟨n, ?_, rfl⟩
  obtain ⟨rfl, h⟩ := pre_eq hm.symm
  by_contra hn
  exact hk (h k (by simp at hn; omega))

open Classical in
/-- The coordinate projection of `ℕ →₀ ℚ` onto the coordinates in `s`. -/
noncomputable def proj (s : Set ℕ) : Module.End ℚ (ℕ →₀ ℚ) where
  toFun f := f.filter (· ∈ s)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

open Classical in
theorem proj_apply (s : Set ℕ) (f : ℕ →₀ ℚ) (i : ℕ) :
    proj s f i = if i ∈ s then f i else 0 :=
  rfl

theorem proj_mul (s t : Set ℕ) : proj s * proj t = proj (s ∩ t) := by
  classical
  refine LinearMap.ext fun f => Finsupp.ext fun i => ?_
  rw [mul_apply_eq_comp, proj_apply, proj_apply, proj_apply]
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

theorem range_proj_le (s : Set ℕ) :
    LinearMap.range (proj s) ≤ Finsupp.supported ℚ ℚ s := by
  rintro _ ⟨f, rfl⟩
  rw [Finsupp.mem_supported]
  intro i hi
  by_contra hs
  exact (Finsupp.mem_support_iff.mp hi) (by rw [proj_apply]; simp [hs])

theorem fg_range_proj {s : Set ℕ} (hs : s.Finite) : (LinearMap.range (proj s)).FG := by
  refine Submodule.FG.of_le ?_ (range_proj_le s)
  rw [Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (hs.image _)

theorem not_fg_range_proj {s : Set ℕ} (hs : s.Infinite) : ¬ (LinearMap.range (proj s)).FG := by
  classical
  rintro ⟨G, hG⟩
  have hle : LinearMap.range (proj s) ≤ Finsupp.supported ℚ ℚ (↑(G.sup Finsupp.support)) := by
    rw [← hG, Submodule.span_le]
    intro g hg
    rw [SetLike.mem_coe, Finsupp.mem_supported]
    exact Finset.le_sup (f := Finsupp.support) hg
  refine hs ((G.sup Finsupp.support).finite_toSet.subset fun i hi => ?_)
  have hmem : Finsupp.single i (1 : ℚ) ∈ LinearMap.range (proj s) := by
    refine ⟨Finsupp.single i 1, ?_⟩
    ext j
    rw [proj_apply]
    by_cases hj : j ∈ s
    · simp [hj]
    · simp [hj, show i ≠ j by rintro rfl; exact hj hi]
  have := (Finsupp.mem_supported _ _).mp (hle hmem)
  exact this (by simp)


/-- The column-embedding `e_j ↦ e_{β j}` of an injection `β`. -/
noncomputable def embed (β : ℕ → ℕ) : Module.End ℚ (ℕ →₀ ℚ) := Finsupp.lmapDomain ℚ ℚ β

/-- The left inverse `v ↦ v ∘ β` of `embed β`. -/
noncomputable def restrict (β : ℕ → ℕ) (hβ : Function.Injective β) : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lcomapDomain β hβ

theorem restrict_mul_proj_mul_embed {β : ℕ → ℕ} (hβ : Function.Injective β) {s : Set ℕ}
    (hs : Set.range β ⊆ s) : restrict β hβ * proj s * embed β = 1 := by
  refine LinearMap.ext fun v => ?_
  have hp : proj s (embed β v) = embed β v := by
    refine Finsupp.ext fun i => ?_
    rw [proj_apply]
    split_ifs with hi
    · rfl
    · exact (Finsupp.mapDomain_of_notMem_range v i fun h => hi (hs h)).symm
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hp]
  exact Finsupp.leftInverse_lcomapDomain_mapDomain β hβ v

theorem entry_embed (β : ℕ → ℕ) (i j : ℕ) :
    EndFinsupp.entry (embed β) i j = (Finsupp.single (β j) (1 : ℚ)) i := by
  rw [EndFinsupp.entry_def]
  simp [embed, Finsupp.mapDomain_single]

theorem entry_restrict {β : ℕ → ℕ} (hβ : Function.Injective β) (i j : ℕ) :
    EndFinsupp.entry (restrict β hβ) i j = (Finsupp.single j (1 : ℚ)) (β i) := by
  rw [EndFinsupp.entry_def]
  simp [restrict, Finsupp.lcomapDomain, Finsupp.comapDomain_apply]

open Classical in
theorem entry_proj (s : Set ℕ) (i j : ℕ) :
    EndFinsupp.entry (proj s) i j = if i ∈ s then (Finsupp.single j (1 : ℚ)) i else 0 := by
  rw [EndFinsupp.entry_def, proj_apply]

end AlmostDisjointProj

end DartLean
