module

public import DartLean.Slop.Rings.R_58.Def
public import DartLean.Slop.Endomorphism.AlmostDisjointProjections

@[expose] public section

namespace DartLean

/-! # Lifting bookkeeping for `R_58 = End_ℚ(ℚ^(ℕ)) / (finite rank)`

* `R_58.mk_eq_zero_iff_fg`, `mk_mul`: the quotient map in the `Module.End` language.
* `exists_finset_of_mk_eq_zero` / `mk_eq_zero_of_finset`: a map has finite rank iff all its values
  vanish outside one finite set of coordinates.
* `exists_branch_fixed`: every rule `h : ℕ → Bool` reading the code of the current prefix has a
  branch `x` with `x n = h (pre x n)` (diagonalization along the binary tree).
* `exists_split`: beyond some level, the prefixes of `x` are not prefixes of finitely many other
  branches. -/

namespace R_58

open AlmostDisjointProj

/-- `[f] = 0` in `R_58` iff `f` has finite rank. -/
theorem mk_eq_zero_iff_fg {f : Module.End ℚ (ℕ →₀ ℚ)} :
    R_58.mk f = 0 ↔ (LinearMap.range f).FG :=
  R_58.mk_eq_zero_iff.trans mem_R_58S

theorem mk_mul (f g : Module.End ℚ (ℕ →₀ ℚ)) :
    R_58.mk f * R_58.mk g = R_58.mk (f * g) :=
  (map_mul R_58.mk f g).symm

/-- An FG subspace of `ℕ →₀ ℚ` vanishes outside a finite set of coordinates. -/
theorem exists_finset_of_fg {W : Submodule ℚ (ℕ →₀ ℚ)} (hW : W.FG) :
    ∃ s : Finset ℕ, ∀ w ∈ W, ∀ i ∉ s, w i = 0 := by
  classical
  obtain ⟨G, rfl⟩ := hW
  refine ⟨G.sup Finsupp.support, fun w hw i hi => ?_⟩
  have hle : Submodule.span ℚ (G : Set (ℕ →₀ ℚ)) ≤
      Finsupp.supported ℚ ℚ (↑(G.sup Finsupp.support)) := by
    rw [Submodule.span_le]
    intro g hg
    rw [SetLike.mem_coe, Finsupp.mem_supported]
    exact Finset.le_sup (f := Finsupp.support) hg
  have := (Finsupp.mem_supported' _ _).mp (hle hw) i (by simpa using hi)
  exact this

/-- A subspace vanishing outside a finite set of coordinates is FG. -/
theorem fg_of_finset {W : Submodule ℚ (ℕ →₀ ℚ)} (s : Finset ℕ)
    (h : ∀ w ∈ W, ∀ i ∉ s, w i = 0) : W.FG := by
  refine Submodule.FG.of_le (T := Finsupp.supported ℚ ℚ (↑s : Set ℕ)) ?_ ?_
  · rw [Finsupp.supported_eq_span_single]
    exact Submodule.fg_span (s.finite_toSet.image _)
  · intro w hw
    exact (Finsupp.mem_supported' _ _).mpr fun i hi => h w hw i (by simpa using hi)

theorem exists_finset_of_mk_eq_zero {f : Module.End ℚ (ℕ →₀ ℚ)} (hf : R_58.mk f = 0) :
    ∃ s : Finset ℕ, ∀ v, ∀ i ∉ s, f v i = 0 := by
  obtain ⟨s, hs⟩ := exists_finset_of_fg (mk_eq_zero_iff_fg.mp hf)
  exact ⟨s, fun v i hi => hs _ ⟨v, rfl⟩ i hi⟩

theorem mk_eq_zero_of_finset {f : Module.End ℚ (ℕ →₀ ℚ)} (s : Finset ℕ)
    (h : ∀ v, ∀ i ∉ s, f v i = 0) : R_58.mk f = 0 := by
  refine mk_eq_zero_iff_fg.mpr (fg_of_finset s ?_)
  rintro _ ⟨v, rfl⟩ i hi
  exact h v i hi

/-- An injective `a : ℕ → ℕ` leaves some value outside any finite set, also avoiding a second
finite set of indices. -/
theorem exists_notMem_of_injective {a : ℕ → ℕ} (ha : Function.Injective a) (s t : Finset ℕ) :
    ∃ n, n ∉ t ∧ a n ∉ s := by
  have hfin : (a ⁻¹' (s : Set ℕ) ∪ (t : Set ℕ)).Finite :=
    (s.finite_toSet.preimage ha.injOn).union t.finite_toSet
  obtain ⟨n, hn⟩ := hfin.exists_notMem
  simp only [Set.mem_union, Set.mem_preimage, Finset.mem_coe, not_or] at hn
  exact ⟨n, hn.2, hn.1⟩

/-- The prefix list built by iterating a rule `h` on prefix codes. -/
def branchList (h : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => branchList h n ++ [h (Encodable.encode (branchList h n))]

/-- **Diagonalization along the tree**: a branch whose `n`-th bit is `h` of the code of its
length-`n` prefix. -/
theorem exists_branch_fixed (h : ℕ → Bool) : ∃ x : ℕ → Bool, ∀ n, x n = h (pre x n) := by
  set x : ℕ → Bool := fun n => h (Encodable.encode (branchList h n)) with hx
  have hL : ∀ n, (List.range n).map x = branchList h n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, ih]; rfl
  refine ⟨x, fun n => ?_⟩
  rw [pre, hL n]

/-- Beyond some level `N`, no prefix of `x` is a prefix of another branch in `s`. -/
theorem exists_split (x : ℕ → Bool) (s : Finset (ℕ → Bool)) :
    ∃ N, ∀ y ∈ s, y ≠ x → ∀ n ≥ N, ∀ m, pre x n ≠ pre y m := by
  have key : ∀ y : ℕ → Bool, ∃ N, y ≠ x → ∀ n ≥ N, ∀ m, pre x n ≠ pre y m := by
    intro y
    by_cases hyx : y = x
    · exact ⟨0, fun h => (h hyx).elim⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hyx
    refine ⟨k + 1, fun _ n hn m hpre => hk ?_⟩
    exact ((pre_eq hpre).2 k (by omega)).symm
  choose N hN using key
  exact ⟨s.sup N, fun y hy hyx n hn => hN y hyx n (le_trans (Finset.le_sup hy) hn)⟩

end R_58

end DartLean
