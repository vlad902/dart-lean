module

public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import Mathlib.Algebra.Module.Torsion.Basic

@[expose] public section

universe u

namespace DartLean

/-! # Independence of ideals from orthogonality, in a reduced commutative ring

Two refuters that turn *element-level* orthogonality into *ideal-level* independence, using only
reducedness.  The single mechanism is:

> in a reduced commutative ring, if `z ∈ (a)` and `z * a = 0` then `z = 0`
> (`z = r a`, so `z * a = r a² = 0`, so `z² = (r a) (r a) = r (r a²) = 0`).

so the principal ideal `(a)` meets the annihilator of `a` trivially.  Consequently:

* `not_P_105_of_isReduced_of_mul_eq_zero` — a **reduced ring with a zero divisor is not uniform**
  (`PROP_000105`).  This is strictly cheaper than exhibiting two explicit principal ideals with
  zero intersection, which is how DART usually words this cell: any pair `x y ≠ 0` with `x y = 0`
  already gives `(x) ⊓ ann(x) = ⊥`.  Equivalently: *a uniform reduced commutative ring is a
  domain*.

* `not_P_85_of_isReduced_of_orthogonal` — a **reduced ring with an infinite family of pairwise
  orthogonal nonzero elements has infinite uniform dimension** (`PROP_000085` fails).  The spans
  `(aₙ)` are then independent, because everything in `⨆ m ≠ n, (aₘ)` annihilates `aₙ`.

Neither needs Noetherian/Goldie theory or the `udim` API of `DartLean/Slop/ChainConditions/GoldieDimension.lean`;
`P_85`'s predicate is literally "no `ℕ`-indexed independent family of nonzero ideals". -/

section

variable {R : Type u} [CommRing R]

/-- The annihilator of a single element of a commutative ring is Mathlib's `Ideal.torsionOf`
at `M = R`: `x ∈ Ideal.torsionOf R R a ↔ x * a = 0`. -/
theorem mem_torsionOf_self_iff {a x : R} : x ∈ Ideal.torsionOf R R a ↔ x * a = 0 := by
  rw [Ideal.mem_torsionOf_iff, smul_eq_mul]

/-- **The key square trick.**  In a reduced commutative ring, an element of `(a)` killing `a` is
zero. -/
theorem eq_zero_of_mem_span_of_mul_eq_zero [IsReduced R] {a z : R}
    (hz : z ∈ Ideal.span ({a} : Set R)) (hza : z * a = 0) : z = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have h2 : (r * a) * (r * a) = 0 := by
    have : (r * a) * (r * a) = r * ((r * a) * a) := by ring
    rw [this, hza, mul_zero]
  exact IsReduced.eq_zero _ ⟨2, by rw [pow_two]; exact h2⟩

/-- `(a) ⊓ ann(a) = ⊥` in a reduced commutative ring. -/
theorem span_inf_torsionOf_eq_bot [IsReduced R] (a : R) :
    Ideal.span ({a} : Set R) ⊓ Ideal.torsionOf R R a = ⊥ := by
  rw [eq_bot_iff]
  rintro z ⟨hz1, hz2⟩
  simpa using eq_zero_of_mem_span_of_mul_eq_zero hz1 (mem_torsionOf_self_iff.mp hz2)

/-- **A reduced commutative ring with a zero divisor is not uniform** (`PROP_000105`).

`(x)` and `ann(x)` are both nonzero (`x ∈ (x)`, `y ∈ ann(x)`) and meet in `⊥`. -/
theorem not_P_105_of_isReduced_of_mul_eq_zero [IsReduced R] {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x * y = 0) : ¬ P_105.left R := by
  rintro ⟨-, h⟩
  refine h (Ideal.span ({x} : Set R)) (Ideal.torsionOf R R x) ?_ ?_ (span_inf_torsionOf_eq_bot x)
  · intro hcon
    exact hx (by simpa [hcon] using Ideal.subset_span (Set.mem_singleton x))
  · intro hcon
    refine hy ?_
    have : y ∈ Ideal.torsionOf R R x := mem_torsionOf_self_iff.mpr (by rw [mul_comm]; exact hxy)
    simpa [hcon] using this

/-- **A uniform reduced commutative ring is a domain.** -/
theorem isDomain_of_P_105_of_isReduced [IsReduced R] (h : P_105.left R) : IsDomain R := by
  have hnt : Nontrivial R := h.1
  have hnzd : NoZeroDivisors R := ⟨fun {x y} hxy => by
    by_contra hcon
    push Not at hcon
    exact not_P_105_of_isReduced_of_mul_eq_zero hcon.1 hcon.2 hxy h⟩
  exact NoZeroDivisors.to_isDomain R

/-- **An infinite orthogonal family of nonzero elements in a reduced commutative ring refutes
`PROP_000085`** ("finite uniform dimension").

The family of principal ideals `(aₙ)` is independent: every `x ∈ (aₘ)` with `m ≠ n` satisfies
`x * aₙ = 0`, so the whole supremum `⨆ m ≠ n, (aₘ)` lies in `ann(aₙ)`, and
`(aₙ) ⊓ ann(aₙ) = ⊥` by `span_inf_torsionOf_eq_bot`. -/
theorem not_P_85_of_isReduced_of_orthogonal [IsReduced R] (a : ℕ → R) (ha : ∀ n, a n ≠ 0)
    (horth : ∀ m n, m ≠ n → a m * a n = 0) : ¬ P_85.left R := by
  intro h
  refine h ⟨fun n => Ideal.span ({a n} : Set R), fun n hcon => ?_, ?_⟩
  · exact ha n (by simpa [hcon] using Ideal.subset_span (Set.mem_singleton (a n)))
  · intro n
    rw [Submodule.disjoint_def]
    intro z hz hzsup
    have hle : (⨆ (m : ℕ) (_ : m ≠ n), Ideal.span ({a m} : Set R)) ≤ Ideal.torsionOf R R (a n) := by
      refine iSup_le fun m => iSup_le fun hm => ?_
      rw [Ideal.span_le]
      rintro w hw
      rw [Set.mem_singleton_iff] at hw
      subst hw
      exact mem_torsionOf_self_iff.mpr (horth m n hm)
    exact eq_zero_of_mem_span_of_mul_eq_zero hz (mem_torsionOf_self_iff.mp (hle hzsup))

end

end DartLean
