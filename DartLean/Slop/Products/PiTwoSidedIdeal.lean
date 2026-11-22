module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

universe u

namespace DartLean

/-! # Two-sided ideals of a product of rings

DART-unrecorded infrastructure for `MP_5`/`MP_6`, used by
`PROP_000016` (fully semiprime).

`PiIdealLattice.lean` covers the one-sided (`Ideal`) case; this file is its `TwoSidedIdeal`
counterpart, in the shape the "every proper two-sided ideal has property `X`" family needs.

Two facts, with sharply different hypotheses:

* **`PiTwoSidedIdeal.proj I i`** — the `i`-th coordinate image of a two-sided ideal of `∏ⱼRⱼ` is a
  two-sided ideal of `Rᵢ`, for **any** index type.  It is the literal image (not the span of the
  image, which is what Mathlib's `TwoSidedIdeal.map` would give); that works because the
  evaluation map is split by `Pi.single`, so absorbing a scalar `x : Rᵢ` on either side is
  absorbing `Pi.single i x` upstairs.
* **`PiTwoSidedIdeal.mem_of_forall_mem_proj`** — an element all of whose coordinates lie in the
  corresponding projections lies in the ideal.  This needs **`Finite ι`**: it writes
  `x = ∑ᵢ (Pi.single i 1) · y⁽ⁱ⁾` with `y⁽ⁱ⁾ ∈ I`, and the sum has to be finite.  It is exactly the
  step that fails for an infinite index type (the finitely-supported tuples in `∏_ℕ 𝔽₂` project
  onto everything but are a proper ideal), which is why the properties built on it get `MP_5` and
  not `MP_6`.
-/

namespace PiTwoSidedIdeal

variable {ι : Type u} {R : ι → Type u} [∀ i, Ring (R i)] [DecidableEq ι]

/-- The `i`-th coordinate image of a two-sided ideal of `∏ⱼRⱼ`, as a two-sided ideal of `Rᵢ`.
No finiteness: `Pi.single i` splits the evaluation map, so the image absorbs multiplication on
both sides. -/
def proj (I : TwoSidedIdeal (∀ j, R j)) (i : ι) : TwoSidedIdeal (R i) :=
  TwoSidedIdeal.mk' {x : R i | ∃ y ∈ I, y i = x}
    ⟨0, I.zero_mem, rfl⟩
    (by
      rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
      exact ⟨y + z, I.add_mem hy hz, rfl⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨-y, I.neg_mem hy, rfl⟩)
    (by
      rintro x _ ⟨y, hy, rfl⟩
      exact ⟨Pi.single i x * y, I.mul_mem_left _ _ hy, by simp⟩)
    (by
      rintro _ x ⟨y, hy, rfl⟩
      exact ⟨y * Pi.single i x, I.mul_mem_right _ _ hy, by simp⟩)

@[simp]
theorem mem_proj_iff {I : TwoSidedIdeal (∀ j, R j)} {i : ι} {x : R i} :
    x ∈ proj I i ↔ ∃ y ∈ I, y i = x := by
  simp [proj]

theorem mem_proj_of_mem {I : TwoSidedIdeal (∀ j, R j)} {y : ∀ j, R j} (hy : y ∈ I) (i : ι) :
    y i ∈ proj I i :=
  mem_proj_iff.mpr ⟨y, hy, rfl⟩

/-- **The coordinate projections determine the ideal — for a finite index type.**  Realize each
coordinate by some `y⁽ⁱ⁾ ∈ I`, cut it down with the central coordinate idempotent
`Pi.single i 1`, and sum over the (finitely many) coordinates. -/
theorem mem_of_forall_mem_proj [Finite ι] {I : TwoSidedIdeal (∀ j, R j)} {x : ∀ j, R j}
    (h : ∀ i, x i ∈ proj I i) : x ∈ I := by
  classical
  cases nonempty_fintype ι
  choose y hyI hy using fun i => mem_proj_iff.mp (h i)
  have hsum : x = ∑ i : ι, (Pi.single i (1 : R i) : ∀ j, R j) * y i := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simpa using (hy j).symm
    · intro b _ hb
      simp [hb.symm]
    · simp
  rw [← TwoSidedIdeal.mem_asIdeal, hsum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [TwoSidedIdeal.mem_asIdeal]
  exact I.mul_mem_left _ _ (hyI i)

end PiTwoSidedIdeal

end DartLean
