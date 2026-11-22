module

public import DartLean.Slop.Rings.R_59.Def
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.MonoidAlgebra.Support

@[expose] public section

namespace DartLean

/-! # First- and last-letter invariants of Malcev's monoid `M_59`

Malcev's three relations `ax = by`, `cx = dy`, `au = bv` are all between words of length `2`.
Reading them as rewriting rules one sees:

* no relation word **ends** in `a, b, c, d`, so the *last letter* of a word can only ever be
  changed among `{x, y}` and among `{u, v}`;
* no relation word **starts** with `x, y, u, v`, so the *first letter* can only ever be changed
  among `{a, b}` and among `{c, d}`.

Both statements are packaged as monoid homomorphisms out of `M_59` into a *right-zero* (resp.
*left-zero*) semigroup with an identity adjoined, whose multiplication remembers exactly the
last (resp. first) letter of a word, up to the identifications forced by the relations.
-/

/-! ### The two "remember one letter" monoids -/

/-- `Option (Fin 6)` with `x * y = y` unless `y = 1`: the free monoid maps onto it by
"remember the last letter". -/
def LastM : Type := Option (Fin 6)

namespace LastM
/-- The letter `j`, as an element of `LastM`. -/
def of (j : Fin 6) : LastM := (some j : Option (Fin 6))

instance : One LastM := ⟨(none : Option (Fin 6))⟩
instance : Mul LastM :=
  ⟨fun x y => match (y : Option (Fin 6)) with | none => x | some j => some j⟩

instance : Monoid LastM where
  mul_assoc a b c := by cases (c : Option (Fin 6)) <;> rfl
  one_mul a := by cases (a : Option (Fin 6)) <;> rfl
  mul_one _ := rfl

theorem mul_of (x : LastM) (j : Fin 6) : x * of j = of j := rfl

theorem of_injective : Function.Injective of := fun _ _ h => Option.some_injective _ h
end LastM

/-- `Option (Fin 6)` with `x * y = x` unless `x = 1`: the free monoid maps onto it by
"remember the first letter". -/
def FirstM : Type := Option (Fin 6)

namespace FirstM
/-- The letter `i`, as an element of `FirstM`. -/
def of (i : Fin 6) : FirstM := (some i : Option (Fin 6))

instance : One FirstM := ⟨(none : Option (Fin 6))⟩
instance : Mul FirstM :=
  ⟨fun x y => match (x : Option (Fin 6)) with | none => y | some i => some i⟩

instance : Monoid FirstM where
  mul_assoc a _ _ := by cases (a : Option (Fin 6)) <;> rfl
  one_mul _ := rfl
  mul_one a := by cases (a : Option (Fin 6)) <;> rfl

theorem of_mul (i : Fin 6) (y : FirstM) : of i * y = of i := rfl

theorem of_injective : Function.Injective of := fun _ _ h => Option.some_injective _ h
end FirstM

/-! ### The two invariants -/

/-- Last-letter classes: `a, b, c, d` are separated, `x ~ y` and `u ~ v` are identified. -/
def lastCls : Fin 8 → Fin 6 := ![0, 1, 2, 3, 4, 4, 5, 5]

/-- First-letter classes: `a ~ b` and `c ~ d` are identified, `x, y, u, v` are separated. -/
def firstCls : Fin 8 → Fin 6 := ![0, 0, 1, 1, 2, 3, 4, 5]

theorem lastM_rel (a b : FreeMonoid (Fin 8)) (h : Rel59 a b) :
    FreeMonoid.lift (fun i => LastM.of (lastCls i)) a
      = FreeMonoid.lift (fun i => LastM.of (lastCls i)) b := by
  cases h <;> · simp only [g59, map_mul, FreeMonoid.lift_eval_of]; rfl

theorem firstM_rel (a b : FreeMonoid (Fin 8)) (h : Rel59 a b) :
    FreeMonoid.lift (fun i => FirstM.of (firstCls i)) a
      = FreeMonoid.lift (fun i => FirstM.of (firstCls i)) b := by
  cases h <;> · simp only [g59, map_mul, FreeMonoid.lift_eval_of]; rfl

/-- The last-letter invariant of `M_59`. -/
def m59Last : M_59 →* LastM :=
  PresentedMonoid.lift (rels := Rel59) (fun i => LastM.of (lastCls i)) lastM_rel

/-- The first-letter invariant of `M_59`. -/
def m59First : M_59 →* FirstM :=
  PresentedMonoid.lift (rels := Rel59) (fun i => FirstM.of (firstCls i)) firstM_rel

@[simp] theorem m59Last_of (i : Fin 8) : m59Last (m59 i) = LastM.of (lastCls i) := rfl
@[simp] theorem m59First_of (i : Fin 8) : m59First (m59 i) = FirstM.of (firstCls i) := rfl

/-! ### Consequences in the monoid ring -/

/-- The monomial `1 · [i]` of `R_59`. -/
noncomputable def gen59 (i : Fin 8) : R_59 := MonoidAlgebra.single (m59 i) (1 : ℚ)

theorem coeff_support_gen59 (i : Fin 8) :
    (gen59 i : MonoidAlgebra ℚ M_59).coeff.support = {m59 i} := by
  rw [gen59, MonoidAlgebra.coeff_single]
  exact Finsupp.support_single _ one_ne_zero

/-- Every monomial of a *left* multiple of the generator `i` has last-letter class
`lastCls i`. -/
theorem m59Last_of_mem_support_mul (f : R_59) (i : Fin 8) {n : M_59}
    (hn : n ∈ (f * gen59 i : MonoidAlgebra ℚ M_59).coeff.support) :
    m59Last n = LastM.of (lastCls i) := by
  classical
  have h := MonoidAlgebra.support_coeff_mul_single_subset f (1 : ℚ) (m59 i) hn
  rw [Finset.mem_image] at h
  obtain ⟨p, -, rfl⟩ := h
  rw [map_mul, m59Last_of, LastM.mul_of]

/-- Every monomial of a *right* multiple of the generator `i` has first-letter class
`firstCls i`. -/
theorem m59First_of_mem_support_mul (f : R_59) (i : Fin 8) {n : M_59}
    (hn : n ∈ (gen59 i * f : MonoidAlgebra ℚ M_59).coeff.support) :
    m59First n = FirstM.of (firstCls i) := by
  classical
  have h := MonoidAlgebra.support_coeff_single_mul_subset f (1 : ℚ) (m59 i) hn
  rw [Finset.mem_image] at h
  obtain ⟨p, -, rfl⟩ := h
  rw [map_mul, m59First_of, FirstM.of_mul]

theorem coeff_support_nonempty {x : R_59} (hx : x ≠ 0) :
    (x : MonoidAlgebra ℚ M_59).coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr (fun h => hx (MonoidAlgebra.coeff_eq_zero.mp h))

/-- Left multiples of two generators with different last-letter classes meet only in `0`. -/
theorem eq_zero_of_mul_gen_eq (i j : Fin 8) (hij : lastCls i ≠ lastCls j) (f g : R_59)
    (h : f * gen59 i = g * gen59 j) : f * gen59 i = 0 := by
  classical
  by_contra hne
  obtain ⟨n, hn⟩ := coeff_support_nonempty hne
  have h1 := m59Last_of_mem_support_mul f i hn
  have h2 := m59Last_of_mem_support_mul g j (by rwa [← h])
  rw [h1] at h2
  exact hij (LastM.of_injective h2)

/-- Right multiples of two generators with different first-letter classes meet only in `0`. -/
theorem eq_zero_of_gen_mul_eq (i j : Fin 8) (hij : firstCls i ≠ firstCls j) (f g : R_59)
    (h : gen59 i * f = gen59 j * g) : gen59 i * f = 0 := by
  classical
  by_contra hne
  obtain ⟨n, hn⟩ := coeff_support_nonempty hne
  have h1 := m59First_of_mem_support_mul f i hn
  have h2 := m59First_of_mem_support_mul g j (by rwa [← h])
  rw [h1] at h2
  exact hij (FirstM.of_injective h2)

theorem gen59_ne_zero (i : Fin 8) : gen59 i ≠ 0 := by
  rw [gen59, Ne, MonoidAlgebra.single_eq_zero]
  exact one_ne_zero

end DartLean
