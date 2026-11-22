module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace DartLean

/-! # `R⟪Xᵢ⟫`: formal power series in noncommuting variables

Mathlib has the *free algebra* `FreeAlgebra R α` (equivalently `MonoidAlgebra R (FreeMonoid α)`,
finitely supported) and the commutative power series rings `PowerSeries`/`MvPowerSeries`, but no
ring of formal power series in **noncommuting** variables.  `RING_000042` is defined as a
quotient of one, so it is built here.

## Design

A word is a `List α` and a series is an arbitrary family of coefficients indexed by words,
`FreeSeries R α = List α → R`, with convolution

  `(f g) w = ∑_{u ++ v = w} f u · g v`,

a finite sum because a word has exactly `|w| + 1` factorizations (`splits w`).  Everything is
`List.append_assoc`: `mul_assoc` is the reindexing of the sum over triples `u ++ v ++ z = w`,
and there is no arithmetic anywhere.

`FreeSeries R α` is *not* `MonoidAlgebra R (FreeMonoid α)`: the support may be infinite.  It is
the `(Xᵢ)`-adic completion of the free algebra; the presentation here is by coefficients rather
than as an inverse limit (contrast `Rings/R_192/Def.lean`), which is what makes the constant-term
homomorphism and its kernel immediate. -/

/-- Formal power series over `R` in the noncommuting variables indexed by `α`: one coefficient
per word, with no finiteness condition. -/
def FreeSeries (R : Type*) (α : Type*) : Type _ := List α → R

namespace FreeSeries

variable {R : Type*} {α : Type*}

/-- The coefficient of the word `w`. -/
def coeff (f : FreeSeries R α) (w : List α) : R := f w

@[ext] theorem ext {f g : FreeSeries R α} (h : ∀ w, coeff f w = coeff g w) : f = g := funext h

/-! ### The factorizations of a word -/

/-- The `|w| + 1` factorizations `w = u ++ v` of a word, as a `Finset` (no `DecidableEq α`
needed: the list of factorizations is visibly duplicate-free, the lengths of the first components
being `0, 1, …, |w|`). -/
def splits (w : List α) : Finset (List α × List α) :=
  ⟨((List.range (w.length + 1)).map fun i => (w.take i, w.drop i) : List _), by
    refine List.Nodup.map_on ?_ (List.nodup_range)
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    have h := congrArg (fun p => p.1.length) hij
    simpa [List.length_take, Nat.min_eq_left, Nat.lt_succ_iff.mp hi,
      Nat.lt_succ_iff.mp hj] using h⟩

@[simp] theorem mem_splits {w : List α} {p : List α × List α} :
    p ∈ splits w ↔ p.1 ++ p.2 = w := by
  constructor
  · intro h
    simp only [splits, Finset.mem_mk, Multiset.mem_coe, List.mem_map, List.mem_range] at h
    obtain ⟨i, -, rfl⟩ := h
    exact List.take_append_drop i w
  · rintro rfl
    simp only [splits, Finset.mem_mk, Multiset.mem_coe, List.mem_map, List.mem_range]
    exact ⟨p.1.length, by simp; omega, by simp⟩

theorem splits_nil : splits ([] : List α) = {([], [])} := by
  ext p
  rw [mem_splits, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
    exact Prod.ext h1 h2
  · rintro rfl; rfl

/-! ### The ring structure -/

instance [AddCommGroup R] : AddCommGroup (FreeSeries R α) :=
  inferInstanceAs (AddCommGroup (List α → R))

@[simp] theorem coeff_zero [AddCommGroup R] (w : List α) :
    coeff (0 : FreeSeries R α) w = 0 := rfl

@[simp] theorem coeff_add [AddCommGroup R] (f g : FreeSeries R α) (w : List α) :
    coeff (f + g) w = coeff f w + coeff g w := rfl

@[simp] theorem coeff_neg [AddCommGroup R] (f : FreeSeries R α) (w : List α) :
    coeff (-f) w = -coeff f w := rfl

variable [Ring R]

instance : One (FreeSeries R α) := ⟨fun w => if w = [] then 1 else 0⟩

@[simp] theorem coeff_one (w : List α) :
    coeff (1 : FreeSeries R α) w = if w = [] then 1 else 0 := rfl

instance : Mul (FreeSeries R α) :=
  ⟨fun f g w => ∑ p ∈ splits w, coeff f p.1 * coeff g p.2⟩

theorem coeff_mul (f g : FreeSeries R α) (w : List α) :
    coeff (f * g) w = ∑ p ∈ splits w, coeff f p.1 * coeff g p.2 := rfl

/-- The constant term of a product is the product of the constant terms: the empty word factors
only as `[] ++ []`. -/
@[simp] theorem coeff_nil_mul (f g : FreeSeries R α) :
    coeff (f * g) [] = coeff f [] * coeff g [] := by
  rw [coeff_mul, splits_nil, Finset.sum_singleton]

theorem one_mul' (f : FreeSeries R α) : 1 * f = f := by
  ext w
  rw [coeff_mul, Finset.sum_eq_single ([], w)]
  · simp
  · rintro ⟨u, v⟩ hp hne
    have hu : u ≠ [] := by
      rintro rfl
      exact hne (Prod.ext rfl (by simpa using mem_splits.mp hp))
    simp [hu]
  · intro h
    exact absurd (mem_splits.mpr (by simp)) h

theorem mul_one' (f : FreeSeries R α) : f * 1 = f := by
  ext w
  rw [coeff_mul, Finset.sum_eq_single (w, [])]
  · simp
  · rintro ⟨u, v⟩ hp hne
    have hv : v ≠ [] := by
      rintro rfl
      exact hne (Prod.ext (by simpa using mem_splits.mp hp) rfl)
    simp [hv]
  · intro h
    exact absurd (mem_splits.mpr (by simp)) h

/-- **Associativity**: both products expand to the sum of `f u · g v · h z` over the triples
`u ++ v ++ z = w`, and the two indexings differ by `List.append_assoc`. -/
theorem mul_assoc' (f g h : FreeSeries R α) : f * g * h = f * (g * h) := by
  ext w
  have hL : coeff (f * g * h) w =
      ∑ ac ∈ splits w, ∑ uv ∈ splits ac.1,
        coeff f uv.1 * coeff g uv.2 * coeff h ac.2 := by
    rw [coeff_mul]
    exact Finset.sum_congr rfl fun ac _ => by rw [coeff_mul, Finset.sum_mul]
  have hR : coeff (f * (g * h)) w =
      ∑ ub ∈ splits w, ∑ vc ∈ splits ub.2,
        coeff f ub.1 * (coeff g vc.1 * coeff h vc.2) := by
    rw [coeff_mul]
    exact Finset.sum_congr rfl fun ub _ => by rw [coeff_mul, Finset.mul_sum]
  rw [hL, hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (i := fun x => ⟨(x.2.1, x.2.2 ++ x.1.2), (x.2.2, x.1.2)⟩)
    (j := fun y => ⟨(y.1.1 ++ y.2.1, y.2.2), (y.1.1, y.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, c⟩, ⟨u, v⟩⟩ hx
    obtain ⟨hac, huv⟩ := Finset.mem_sigma.mp hx
    rw [mem_splits] at hac huv
    exact Finset.mem_sigma.mpr
      ⟨mem_splits.mpr (by rw [← List.append_assoc, huv, hac]), mem_splits.mpr rfl⟩
  · rintro ⟨⟨u, b⟩, ⟨v, c⟩⟩ hy
    obtain ⟨hub, hvc⟩ := Finset.mem_sigma.mp hy
    rw [mem_splits] at hub hvc
    exact Finset.mem_sigma.mpr
      ⟨mem_splits.mpr (by rw [List.append_assoc, hvc, hub]), mem_splits.mpr rfl⟩
  · rintro ⟨⟨a, c⟩, ⟨u, v⟩⟩ hx
    obtain ⟨-, huv⟩ := Finset.mem_sigma.mp hx
    rw [mem_splits] at huv
    dsimp only at huv ⊢
    subst huv
    rfl
  · rintro ⟨⟨u, b⟩, ⟨v, c⟩⟩ hy
    obtain ⟨-, hvc⟩ := Finset.mem_sigma.mp hy
    rw [mem_splits] at hvc
    dsimp only at hvc ⊢
    subst hvc
    rfl
  · rintro ⟨⟨a, c⟩, ⟨u, v⟩⟩ _
    exact mul_assoc _ _ _

instance : Ring (FreeSeries R α) :=
  { (inferInstance : AddCommGroup (FreeSeries R α)),
    (inferInstance : Mul (FreeSeries R α)),
    (inferInstance : One (FreeSeries R α)) with
    left_distrib := fun f g h => by
      ext w
      simp only [coeff_mul, coeff_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [mul_add]
    right_distrib := fun f g h => by
      ext w
      simp only [coeff_mul, coeff_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [add_mul]
    zero_mul := fun f => by ext w; simp [coeff_mul]
    mul_zero := fun f => by ext w; simp [coeff_mul]
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := mul_one' }

instance [Nontrivial R] : Nontrivial (FreeSeries R α) :=
  ⟨1, 0, fun h => one_ne_zero (α := R) (by simpa using congrArg (fun f => coeff f []) h)⟩

/-! ### Variables and the constant term -/

/-- The variable `Xᵢ`. -/
def X [DecidableEq α] (i : α) : FreeSeries R α := fun w => if w = [i] then 1 else 0

@[simp] theorem coeff_X [DecidableEq α] (i : α) (w : List α) :
    coeff (X i : FreeSeries R α) w = if w = [i] then 1 else 0 := rfl

@[simp] theorem coeff_nil_X [DecidableEq α] (i : α) : coeff (X i : FreeSeries R α) [] = 0 := by
  simp

/-- **The constant term**, as a ring homomorphism. -/
def constantCoeffHom : FreeSeries R α →+* R where
  toFun f := coeff f []
  map_one' := by simp
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' f g := coeff_nil_mul f g

@[simp] theorem constantCoeffHom_apply (f : FreeSeries R α) :
    constantCoeffHom f = coeff f [] := rfl

end FreeSeries

end DartLean
