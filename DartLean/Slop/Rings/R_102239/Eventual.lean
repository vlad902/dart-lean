module

public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.Distributive.DistributiveSemiprimeSquareZero

@[expose] public section

/-! # Finite edits of a diagonal ring -/

namespace DartLean.R102239

open MulOpposite

variable {V B : Type*} {C : V → Type*} [Ring B] [∀ v, Ring (C v)]

/-- A tuple of coordinate values, together with a diagonal value from which it differs in
only finitely many coordinates. Each coordinate map is repeated at every natural number. -/
def eventual (j : ∀ v, B →+* C v) : Subring (B × ((i : V × ℕ) → C i.1)) where
  carrier := {x | {i | x.2 i ≠ j i.1 x.1}.Finite}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := (hx.union hy).subset fun i hi => by
    by_contra hn
    have h : x.2 i = j i.1 x.1 ∧ y.2 i = j i.1 y.1 := by simpa using hn
    exact hi (by simp [h.1, h.2])
  mul_mem' {x y} hx hy := (hx.union hy).subset fun i hi => by
    by_contra hn
    have h : x.2 i = j i.1 x.1 ∧ y.2 i = j i.1 y.1 := by simpa using hn
    exact hi (by simp [h.1, h.2])
  neg_mem' {x} hx := hx.subset fun i hi => by
    by_contra hn
    have h : x.2 i = j i.1 x.1 := by simpa using hn
    exact hi (by simp [h])

variable (j : ∀ v, B →+* C v)

def diagonal : B →+* eventual j where
  toFun b := ⟨(b, fun i => j i.1 b), by simp [eventual]⟩
  map_zero' := Subtype.ext (Prod.ext rfl (funext fun i => map_zero (j i.1)))
  map_one' := Subtype.ext (Prod.ext rfl (funext fun i => map_one (j i.1)))
  map_add' x y := Subtype.ext (Prod.ext rfl (funext fun i => map_add (j i.1) x y))
  map_mul' x y := Subtype.ext (Prod.ext rfl (funext fun i => map_mul (j i.1) x y))

def symbol : eventual j →+* B := (RingHom.fst _ _).comp (eventual j).subtype

theorem symbol_surjective : Function.Surjective (symbol j) := fun b => ⟨diagonal j b, rfl⟩

def coordinate (i : V × ℕ) : eventual j →+* C i.1 :=
  (Pi.evalRingHom _ i).comp ((RingHom.snd _ _).comp (eventual j).subtype)

theorem eventual_ext {x y : eventual j} (hb : symbol j x = symbol j y)
    (hi : ∀ i, coordinate j i x = coordinate j i y) : x = y :=
  Subtype.ext (Prod.ext hb (funext hi))

def exceptions (x : eventual j) : Set (V × ℕ) :=
  {i | coordinate j i x ≠ j i.1 (symbol j x)}

theorem exceptions_finite (x : eventual j) : (exceptions j x).Finite := x.property

theorem exists_good (S : Set (V × ℕ)) (hS : S.Finite) (v : V) :
    ∃ n : ℕ, (v, n) ∉ S := by
  by_contra! h
  have hinj : Function.Injective (fun n : ℕ => (v, n)) := fun _ _ hab => congrArg Prod.snd hab
  have hf : (Set.univ : Set ℕ).Finite :=
    (hS.preimage (f := fun n => (v, n)) hinj.injOn).subset
      fun n _ => h n
  exact Set.infinite_univ hf

/-- The diagonal value is determined by the coordinates when each map is injective. -/
theorem coordinateProduct_injective [Nonempty V]
    (hj : ∀ v, Function.Injective (j v)) :
    Function.Injective ((RingHom.snd _ _).comp (eventual j).subtype) := by
  intro x y h
  have hi (i : V × ℕ) : coordinate j i x = coordinate j i y := congrFun h i
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨n, hn⟩ := exists_good (exceptions j x ∪ exceptions j y)
    ((exceptions_finite j x).union (exceptions_finite j y)) v
  have hg : coordinate j (v, n) x = j v (symbol j x) ∧
      coordinate j (v, n) y = j v (symbol j y) := by
    simpa [exceptions] using hn
  exact eventual_ext j (hj v (hg.1.symm.trans ((hi (v, n)).trans hg.2))) hi

/-- Replace a finite set of coordinates of the diagonal value. -/
noncomputable def edit (b : B) (S : Set (V × ℕ)) (hS : S.Finite)
    (z : (i : V × ℕ) → C i.1) : eventual j := by
  classical
  refine ⟨(b, fun i => if i ∈ S then z i else j i.1 b), hS.subset ?_⟩
  intro i hi
  by_contra hn
  exact hi (ite_eq_right hn)

@[simp] theorem symbol_edit (b : B) (S : Set (V × ℕ)) (hS : S.Finite) (z) :
    symbol j (edit j b S hS z) = b := rfl

open Classical in
theorem coordinate_edit (b : B) (S : Set (V × ℕ)) (hS : S.Finite) (z) (i) :
    coordinate j i (edit j b S hS z) = (if _ : i ∈ S then z i else j i.1 b) := by
  classical
  rfl

noncomputable def atCoordinate (i : V × ℕ) (u : C i.1) : eventual j :=
  by
    classical
    exact edit j 0 {i} (Set.finite_singleton i) (Function.update 0 i u)

@[simp] theorem symbol_atCoordinate (i : V × ℕ) (u : C i.1) :
    symbol j (atCoordinate j i u) = 0 := rfl

@[simp] theorem coordinate_atCoordinate_same (i : V × ℕ) (u : C i.1) :
    coordinate j i (atCoordinate j i u) = u := by
  classical
  simp [atCoordinate, coordinate_edit]

theorem coordinate_atCoordinate_of_ne {i k : V × ℕ} (h : k ≠ i) (u : C i.1) :
    coordinate j k (atCoordinate j i u) = 0 := by
  classical
  simp [atCoordinate, coordinate_edit, h]

theorem principal_injective_left (hc : ∀ v, P_95.left (C v))
    (hr : ∀ a b : B, (∀ v, ∃ d : C v, j v b = j v a * d) → ∃ d : B, b = a * d) :
    P_95.left (eventual j) := by
  classical
  apply (P_95_iff _).mpr
  intro a b hab
  have hcoord (i : V × ℕ) : ∃ d, coordinate j i b = coordinate j i a * d := by
    apply (P_95_iff _).mp (hc i.1)
    intro u hu
    have hzero : atCoordinate j i u * a = 0 := by
      apply eventual_ext j
      · simp
      · intro k
        by_cases h : k = i
        · subst k
          simpa using hu
        · simp [coordinate_atCoordinate_of_ne j h]
    simpa using congrArg (coordinate j i) (hab _ hzero)
  let S := exceptions j a ∪ exceptions j b
  have hS : S.Finite := (exceptions_finite j a).union (exceptions_finite j b)
  have hgood {i} (hi : i ∉ S) :
      coordinate j i a = j i.1 (symbol j a) ∧ coordinate j i b = j i.1 (symbol j b) := by
    simpa [S, exceptions] using hi
  obtain ⟨d, hd⟩ := hr (symbol j a) (symbol j b) fun v => by
    obtain ⟨n, hn⟩ := exists_good S hS v
    simpa only [(hgood hn).1, (hgood hn).2] using hcoord (v, n)
  choose q hq using hcoord
  refine ⟨edit j d S hS q, eventual_ext j ?_ ?_⟩
  · simpa using hd
  · intro i
    by_cases hi : i ∈ S
    · simpa [coordinate_edit, hi] using hq i
    · simp [coordinate_edit, hi, (hgood hi).1, (hgood hi).2, hd]

theorem principal_injective_right (hc : ∀ v, P_95.right (C v))
    (hr : ∀ a b : B, (∀ v, ∃ d : C v, j v b = d * j v a) → ∃ d : B, b = d * a) :
    P_95.right (eventual j) := by
  classical
  apply (P_95_iff (eventual j)ᵐᵒᵖ).mpr
  intro a b hab
  have hcoord (i : V × ℕ) : ∃ d, coordinate j i b.unop = d * coordinate j i a.unop := by
    have h := (P_95_iff (C i.1)ᵐᵒᵖ).mp (hc i.1)
      (op (coordinate j i a.unop)) (op (coordinate j i b.unop))
    obtain ⟨d, hd⟩ := h fun u hu => by
      have hzero : a.unop * atCoordinate j i u.unop = 0 := by
        apply eventual_ext j
        · simp
        · intro k
          by_cases h : k = i
          · subst k
            have := congrArg unop hu
            simpa using this
          · simp [coordinate_atCoordinate_of_ne j h]
      have := congrArg (fun z => coordinate j i (unop z))
        (hab (op (atCoordinate j i u.unop)) (congrArg op hzero))
      exact unop_injective (by simpa using this)
    exact ⟨d.unop, congrArg unop hd⟩
  let S := exceptions j a.unop ∪ exceptions j b.unop
  have hS : S.Finite := (exceptions_finite j a.unop).union (exceptions_finite j b.unop)
  have hgood {i} (hi : i ∉ S) :
      coordinate j i a.unop = j i.1 (symbol j a.unop) ∧
        coordinate j i b.unop = j i.1 (symbol j b.unop) := by
    simpa [S, exceptions] using hi
  obtain ⟨d, hd⟩ := hr (symbol j a.unop) (symbol j b.unop) fun v => by
    obtain ⟨n, hn⟩ := exists_good S hS v
    simpa only [(hgood hn).1, (hgood hn).2] using hcoord (v, n)
  choose q hq using hcoord
  refine ⟨op (edit j d S hS q), unop_injective (eventual_ext j ?_ ?_)⟩
  · simpa using hd
  · intro i
    by_cases hi : i ∈ S
    · simpa [coordinate_edit, hi] using hq i
    · simp [coordinate_edit, hi, (hgood hi).1, (hgood hi).2, hd]

private theorem stephenson_of_chain {A : Type*} [Ring A]
    (h : ∀ a b : A, (∃ c, a = c * b) ∨ ∃ c, b = c * a) (a b : A) :
    ∃ s t u : A, s * a = t * b ∧ (1 - s) * b = u * a := by
  rcases h a b with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨1, c, 0, by simpa using hc, by simp⟩
  · exact ⟨0, 0, c, by simp, by simpa using hc⟩

theorem distributive_left
    (hb : ∀ a b : B, (∃ c, a = c * b) ∨ ∃ c, b = c * a)
    (hc : ∀ v (a b : C v), (∃ c, a = c * b) ∨ ∃ c, b = c * a) :
    P_104.left (eventual j) := by
  classical
  apply DistributiveSemiprimeSquareZero.P_104_left_of_stephenson
  intro a b
  obtain ⟨s, t, u, hst, hsu⟩ := stephenson_of_chain hb (symbol j a) (symbol j b)
  have hc' (i : V × ℕ) :=
    stephenson_of_chain (hc i.1) (coordinate j i a) (coordinate j i b)
  choose si ti ui hci using hc'
  let S := exceptions j a ∪ exceptions j b
  have hS : S.Finite := (exceptions_finite j a).union (exceptions_finite j b)
  have hgood {i} (hi : i ∉ S) :
      coordinate j i a = j i.1 (symbol j a) ∧ coordinate j i b = j i.1 (symbol j b) := by
    simpa [S, exceptions] using hi
  refine ⟨edit j s S hS si, edit j t S hS ti, edit j u S hS ui, ?_, ?_⟩
  · apply eventual_ext j
    · simpa using hst
    · intro i
      by_cases hi : i ∈ S
      · simpa [coordinate_edit, hi] using (hci i).1
      · simpa [coordinate_edit, hi, (hgood hi).1, (hgood hi).2] using congrArg (j i.1) hst
  · apply eventual_ext j
    · simpa using hsu
    · intro i
      by_cases hi : i ∈ S
      · simpa [coordinate_edit, hi] using (hci i).2
      · simpa [coordinate_edit, hi, (hgood hi).1, (hgood hi).2] using congrArg (j i.1) hsu

end DartLean.R102239
