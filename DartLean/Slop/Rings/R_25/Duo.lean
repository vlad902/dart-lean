module

public import DartLean.Slop.Rings.R_25.Def

@[expose] public section

/-! # `x · g ∈ R · x` for `𝔽₂[Q₈]`

The Bool-coordinate case analysis behind `R_25.Aux.mul_single_mem_span`: in `𝔽₂[Q₈]` every
element `x` satisfies `x g ∈ R x` for all `g ∈ Q₈` (Marks's duo computation). -/

namespace DartLean

namespace R_25.Aux

open QuaternionGroup

/-! ### `𝔽₂` as `Bool`, and `Q₈` in coordinates -/

/-- `𝔽₂ = ZMod 2` presented as `Bool`.  Deciding the finite case analysis below over `Bool`
rather than over `ZMod 2` keeps every intermediate term a primitive constructor instead of a
projection out of `ZMod.commRing`, which is what made the earlier `decide` attempts blow up. -/
def b2 : Bool → ZMod 2 := fun b => bif b then 1 else 0

theorem b2_inj : Function.Injective b2 := by decide

theorem b2_and (x y : Bool) : b2 (x && y) = b2 x * b2 y := by decide +revert

theorem b2_xor (x y : Bool) : b2 (xor x y) = b2 x + b2 y := by decide +revert

theorem b2_surj (z : ZMod 2) : ∃ b, b2 b = z := by decide +revert

/-- Case analysis on the eight elements of `Q₈`. -/
theorem forall_q8 {P : QuaternionGroup 2 → Prop}
    (h0 : P (a 0)) (h1 : P (a 1)) (h2 : P (a 2)) (h3 : P (a 3))
    (h4 : P (xa 0)) (h5 : P (xa 1)) (h6 : P (xa 2)) (h7 : P (xa 3)) : ∀ x, P x := by
  rintro (i | i) <;> fin_cases i <;> assumption

theorem a_inv (i : ZMod 4) : (a i : QuaternionGroup 2)⁻¹ = a (-i) := rfl

theorem xa_inv (i : ZMod 4) : (xa i : QuaternionGroup 2)⁻¹ = xa (2 + i) := rfl

/-- A sum over `Q₈` as a literal eight-term sum: no `Fintype`, no `Multiset`, no `Quot`. -/
theorem sum_q8 {M : Type*} [AddCommMonoid M] (f : QuaternionGroup 2 → M) :
    ∑ u, f u = f (a 0) + (f (a 1) + (f (a 2) + (f (a 3)
                + (f (xa 0) + (f (xa 1) + (f (xa 2) + f (xa 3))))))) := by
  rw [show (Finset.univ : Finset (QuaternionGroup 2))
        = {a 0, a 1, a 2, a 3, xa 0, xa 1, xa 2, xa 3} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-! ### The finite case analysis, over `Bool` -/

/-- Bounded universal quantifier over `Bool`, as a `Bool`. -/
def allB (p : Bool → Bool) : Bool := p false && p true

/-- Bounded existential quantifier over `Bool`, as a `Bool`. -/
def exB (p : Bool → Bool) : Bool := p false || p true

theorem allB_elim {p : Bool → Bool} (h : allB p = true) (b : Bool) : p b = true := by
  unfold allB at h
  cases b
  · exact (Bool.and_eq_true_iff.mp h).1
  · exact (Bool.and_eq_true_iff.mp h).2

theorem exB_elim {p : Bool → Bool} (h : exB p = true) : ∃ b, p b = true := by
  unfold exB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

/-- The eight coefficients of `c · x = x · a 0`, as a `Bool`. -/
def duoEq0 (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Bool) : Bool :=
  (a0 == (xor (c0 && a0) (xor (c1 && a3) (xor (c2 && a2) (xor (c3 && a1)
        (xor (c4 && a6) (xor (c5 && a7) (xor (c6 && a4) (c7 && a5))))))))) &&
    ((a1 == (xor (c0 && a1) (xor (c1 && a0) (xor (c2 && a3) (xor (c3 && a2)
        (xor (c4 && a7) (xor (c5 && a4) (xor (c6 && a5) (c7 && a6))))))))) &&
    ((a2 == (xor (c0 && a2) (xor (c1 && a1) (xor (c2 && a0) (xor (c3 && a3)
        (xor (c4 && a4) (xor (c5 && a5) (xor (c6 && a6) (c7 && a7))))))))) &&
    ((a3 == (xor (c0 && a3) (xor (c1 && a2) (xor (c2 && a1) (xor (c3 && a0)
        (xor (c4 && a5) (xor (c5 && a6) (xor (c6 && a7) (c7 && a4))))))))) &&
    ((a4 == (xor (c0 && a4) (xor (c1 && a5) (xor (c2 && a6) (xor (c3 && a7)
        (xor (c4 && a0) (xor (c5 && a3) (xor (c6 && a2) (c7 && a1))))))))) &&
    ((a5 == (xor (c0 && a5) (xor (c1 && a6) (xor (c2 && a7) (xor (c3 && a4)
        (xor (c4 && a1) (xor (c5 && a0) (xor (c6 && a3) (c7 && a2))))))))) &&
    ((a6 == (xor (c0 && a6) (xor (c1 && a7) (xor (c2 && a4) (xor (c3 && a5)
        (xor (c4 && a2) (xor (c5 && a1) (xor (c6 && a0) (c7 && a3))))))))) &&
    ((a7 == (xor (c0 && a7) (xor (c1 && a4) (xor (c2 && a5) (xor (c3 && a6)
        (xor (c4 && a3) (xor (c5 && a2) (xor (c6 && a1) (c7 && a0))))))))))))))))

/-- The eight coefficients of `c · x = x · a 1`, as a `Bool`. -/
def duoEq1 (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Bool) : Bool :=
  (a3 == (xor (c0 && a0) (xor (c1 && a3) (xor (c2 && a2) (xor (c3 && a1)
        (xor (c4 && a6) (xor (c5 && a7) (xor (c6 && a4) (c7 && a5))))))))) &&
    ((a0 == (xor (c0 && a1) (xor (c1 && a0) (xor (c2 && a3) (xor (c3 && a2)
        (xor (c4 && a7) (xor (c5 && a4) (xor (c6 && a5) (c7 && a6))))))))) &&
    ((a1 == (xor (c0 && a2) (xor (c1 && a1) (xor (c2 && a0) (xor (c3 && a3)
        (xor (c4 && a4) (xor (c5 && a5) (xor (c6 && a6) (c7 && a7))))))))) &&
    ((a2 == (xor (c0 && a3) (xor (c1 && a2) (xor (c2 && a1) (xor (c3 && a0)
        (xor (c4 && a5) (xor (c5 && a6) (xor (c6 && a7) (c7 && a4))))))))) &&
    ((a7 == (xor (c0 && a4) (xor (c1 && a5) (xor (c2 && a6) (xor (c3 && a7)
        (xor (c4 && a0) (xor (c5 && a3) (xor (c6 && a2) (c7 && a1))))))))) &&
    ((a4 == (xor (c0 && a5) (xor (c1 && a6) (xor (c2 && a7) (xor (c3 && a4)
        (xor (c4 && a1) (xor (c5 && a0) (xor (c6 && a3) (c7 && a2))))))))) &&
    ((a5 == (xor (c0 && a6) (xor (c1 && a7) (xor (c2 && a4) (xor (c3 && a5)
        (xor (c4 && a2) (xor (c5 && a1) (xor (c6 && a0) (c7 && a3))))))))) &&
    ((a6 == (xor (c0 && a7) (xor (c1 && a4) (xor (c2 && a5) (xor (c3 && a6)
        (xor (c4 && a3) (xor (c5 && a2) (xor (c6 && a1) (c7 && a0))))))))))))))))

/-- The eight coefficients of `c · x = x · a 2`, as a `Bool`. -/
def duoEq2 (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Bool) : Bool :=
  (a2 == (xor (c0 && a0) (xor (c1 && a3) (xor (c2 && a2) (xor (c3 && a1)
        (xor (c4 && a6) (xor (c5 && a7) (xor (c6 && a4) (c7 && a5))))))))) &&
    ((a3 == (xor (c0 && a1) (xor (c1 && a0) (xor (c2 && a3) (xor (c3 && a2)
        (xor (c4 && a7) (xor (c5 && a4) (xor (c6 && a5) (c7 && a6))))))))) &&
    ((a0 == (xor (c0 && a2) (xor (c1 && a1) (xor (c2 && a0) (xor (c3 && a3)
        (xor (c4 && a4) (xor (c5 && a5) (xor (c6 && a6) (c7 && a7))))))))) &&
    ((a1 == (xor (c0 && a3) (xor (c1 && a2) (xor (c2 && a1) (xor (c3 && a0)
        (xor (c4 && a5) (xor (c5 && a6) (xor (c6 && a7) (c7 && a4))))))))) &&
    ((a6 == (xor (c0 && a4) (xor (c1 && a5) (xor (c2 && a6) (xor (c3 && a7)
        (xor (c4 && a0) (xor (c5 && a3) (xor (c6 && a2) (c7 && a1))))))))) &&
    ((a7 == (xor (c0 && a5) (xor (c1 && a6) (xor (c2 && a7) (xor (c3 && a4)
        (xor (c4 && a1) (xor (c5 && a0) (xor (c6 && a3) (c7 && a2))))))))) &&
    ((a4 == (xor (c0 && a6) (xor (c1 && a7) (xor (c2 && a4) (xor (c3 && a5)
        (xor (c4 && a2) (xor (c5 && a1) (xor (c6 && a0) (c7 && a3))))))))) &&
    ((a5 == (xor (c0 && a7) (xor (c1 && a4) (xor (c2 && a5) (xor (c3 && a6)
        (xor (c4 && a3) (xor (c5 && a2) (xor (c6 && a1) (c7 && a0))))))))))))))))

/-- The eight coefficients of `c · x = x · a 3`, as a `Bool`. -/
def duoEq3 (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Bool) : Bool :=
  (a1 == (xor (c0 && a0) (xor (c1 && a3) (xor (c2 && a2) (xor (c3 && a1)
        (xor (c4 && a6) (xor (c5 && a7) (xor (c6 && a4) (c7 && a5))))))))) &&
    ((a2 == (xor (c0 && a1) (xor (c1 && a0) (xor (c2 && a3) (xor (c3 && a2)
        (xor (c4 && a7) (xor (c5 && a4) (xor (c6 && a5) (c7 && a6))))))))) &&
    ((a3 == (xor (c0 && a2) (xor (c1 && a1) (xor (c2 && a0) (xor (c3 && a3)
        (xor (c4 && a4) (xor (c5 && a5) (xor (c6 && a6) (c7 && a7))))))))) &&
    ((a0 == (xor (c0 && a3) (xor (c1 && a2) (xor (c2 && a1) (xor (c3 && a0)
        (xor (c4 && a5) (xor (c5 && a6) (xor (c6 && a7) (c7 && a4))))))))) &&
    ((a5 == (xor (c0 && a4) (xor (c1 && a5) (xor (c2 && a6) (xor (c3 && a7)
        (xor (c4 && a0) (xor (c5 && a3) (xor (c6 && a2) (c7 && a1))))))))) &&
    ((a6 == (xor (c0 && a5) (xor (c1 && a6) (xor (c2 && a7) (xor (c3 && a4)
        (xor (c4 && a1) (xor (c5 && a0) (xor (c6 && a3) (c7 && a2))))))))) &&
    ((a7 == (xor (c0 && a6) (xor (c1 && a7) (xor (c2 && a4) (xor (c3 && a5)
        (xor (c4 && a2) (xor (c5 && a1) (xor (c6 && a0) (c7 && a3))))))))) &&
    ((a4 == (xor (c0 && a7) (xor (c1 && a4) (xor (c2 && a5) (xor (c3 && a6)
        (xor (c4 && a3) (xor (c5 && a2) (xor (c6 && a1) (c7 && a0))))))))))))))))

/-- The eight coefficients of `c · x = x · xa 0`, as a `Bool`. -/
def duoEq4 (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Bool) : Bool :=
  (a6 == (xor (c0 && a0) (xor (c1 && a3) (xor (c2 && a2) (xor (c3 && a1)
        (xor (c4 && a6) (xor (c5 && a7) (xor (c6 && a4) (c7 && a5))))))))) &&
    ((a5 == (xor (c0 && a1) (xor (c1 && a0) (xor (c2 && a3) (xor (c3 && a2)
        (xor (c4 && a7) (xor (c5 && a4) (xor (c6 && a5) (c7 && a6))))))))) &&
    ((a4 == (xor (c0 && a2) (xor (c1 && a1) (xor (c2 && a0) (xor (c3 && a3)
        (xor (c4 && a4) (xor (c5 && a5) (xor (c6 && a6) (c7 && a7))))))))) &&
    ((a7 == (xor (c0 && a3) (xor (c1 && a2) (xor (c2 && a1) (xor (c3 && a0)
        (xor (c4 && a5) (xor (c5 && a6) (xor (c6 && a7) (c7 && a4))))))))) &&
    ((a0 == (xor (c0 && a4) (xor (c1 && a5) (xor (c2 && a6) (xor (c3 && a7)
        (xor (c4 && a0) (xor (c5 && a3) (xor (c6 && a2) (c7 && a1))))))))) &&
    ((a3 == (xor (c0 && a5) (xor (c1 && a6) (xor (c2 && a7) (xor (c3 && a4)
        (xor (c4 && a1) (xor (c5 && a0) (xor (c6 && a3) (c7 && a2))))))))) &&
    ((a2 == (xor (c0 && a6) (xor (c1 && a7) (xor (c2 && a4) (xor (c3 && a5)
        (xor (c4 && a2) (xor (c5 && a1) (xor (c6 && a0) (c7 && a3))))))))) &&
    ((a1 == (xor (c0 && a7) (xor (c1 && a4) (xor (c2 && a5) (xor (c3 && a6)
        (xor (c4 && a3) (xor (c5 && a2) (xor (c6 && a1) (c7 && a0))))))))))))))))

/-- The eight coefficients of `c · x = x · xa 1`, as a `Bool`. -/
def duoEq5 (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Bool) : Bool :=
  (a7 == (xor (c0 && a0) (xor (c1 && a3) (xor (c2 && a2) (xor (c3 && a1)
        (xor (c4 && a6) (xor (c5 && a7) (xor (c6 && a4) (c7 && a5))))))))) &&
    ((a6 == (xor (c0 && a1) (xor (c1 && a0) (xor (c2 && a3) (xor (c3 && a2)
        (xor (c4 && a7) (xor (c5 && a4) (xor (c6 && a5) (c7 && a6))))))))) &&
    ((a5 == (xor (c0 && a2) (xor (c1 && a1) (xor (c2 && a0) (xor (c3 && a3)
        (xor (c4 && a4) (xor (c5 && a5) (xor (c6 && a6) (c7 && a7))))))))) &&
    ((a4 == (xor (c0 && a3) (xor (c1 && a2) (xor (c2 && a1) (xor (c3 && a0)
        (xor (c4 && a5) (xor (c5 && a6) (xor (c6 && a7) (c7 && a4))))))))) &&
    ((a1 == (xor (c0 && a4) (xor (c1 && a5) (xor (c2 && a6) (xor (c3 && a7)
        (xor (c4 && a0) (xor (c5 && a3) (xor (c6 && a2) (c7 && a1))))))))) &&
    ((a0 == (xor (c0 && a5) (xor (c1 && a6) (xor (c2 && a7) (xor (c3 && a4)
        (xor (c4 && a1) (xor (c5 && a0) (xor (c6 && a3) (c7 && a2))))))))) &&
    ((a3 == (xor (c0 && a6) (xor (c1 && a7) (xor (c2 && a4) (xor (c3 && a5)
        (xor (c4 && a2) (xor (c5 && a1) (xor (c6 && a0) (c7 && a3))))))))) &&
    ((a2 == (xor (c0 && a7) (xor (c1 && a4) (xor (c2 && a5) (xor (c3 && a6)
        (xor (c4 && a3) (xor (c5 && a2) (xor (c6 && a1) (c7 && a0))))))))))))))))

/-- The eight coefficients of `c · x = x · xa 2`, as a `Bool`. -/
def duoEq6 (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Bool) : Bool :=
  (a4 == (xor (c0 && a0) (xor (c1 && a3) (xor (c2 && a2) (xor (c3 && a1)
        (xor (c4 && a6) (xor (c5 && a7) (xor (c6 && a4) (c7 && a5))))))))) &&
    ((a7 == (xor (c0 && a1) (xor (c1 && a0) (xor (c2 && a3) (xor (c3 && a2)
        (xor (c4 && a7) (xor (c5 && a4) (xor (c6 && a5) (c7 && a6))))))))) &&
    ((a6 == (xor (c0 && a2) (xor (c1 && a1) (xor (c2 && a0) (xor (c3 && a3)
        (xor (c4 && a4) (xor (c5 && a5) (xor (c6 && a6) (c7 && a7))))))))) &&
    ((a5 == (xor (c0 && a3) (xor (c1 && a2) (xor (c2 && a1) (xor (c3 && a0)
        (xor (c4 && a5) (xor (c5 && a6) (xor (c6 && a7) (c7 && a4))))))))) &&
    ((a2 == (xor (c0 && a4) (xor (c1 && a5) (xor (c2 && a6) (xor (c3 && a7)
        (xor (c4 && a0) (xor (c5 && a3) (xor (c6 && a2) (c7 && a1))))))))) &&
    ((a1 == (xor (c0 && a5) (xor (c1 && a6) (xor (c2 && a7) (xor (c3 && a4)
        (xor (c4 && a1) (xor (c5 && a0) (xor (c6 && a3) (c7 && a2))))))))) &&
    ((a0 == (xor (c0 && a6) (xor (c1 && a7) (xor (c2 && a4) (xor (c3 && a5)
        (xor (c4 && a2) (xor (c5 && a1) (xor (c6 && a0) (c7 && a3))))))))) &&
    ((a3 == (xor (c0 && a7) (xor (c1 && a4) (xor (c2 && a5) (xor (c3 && a6)
        (xor (c4 && a3) (xor (c5 && a2) (xor (c6 && a1) (c7 && a0))))))))))))))))

/-- The eight coefficients of `c · x = x · xa 3`, as a `Bool`. -/
def duoEq7 (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Bool) : Bool :=
  (a5 == (xor (c0 && a0) (xor (c1 && a3) (xor (c2 && a2) (xor (c3 && a1)
        (xor (c4 && a6) (xor (c5 && a7) (xor (c6 && a4) (c7 && a5))))))))) &&
    ((a4 == (xor (c0 && a1) (xor (c1 && a0) (xor (c2 && a3) (xor (c3 && a2)
        (xor (c4 && a7) (xor (c5 && a4) (xor (c6 && a5) (c7 && a6))))))))) &&
    ((a7 == (xor (c0 && a2) (xor (c1 && a1) (xor (c2 && a0) (xor (c3 && a3)
        (xor (c4 && a4) (xor (c5 && a5) (xor (c6 && a6) (c7 && a7))))))))) &&
    ((a6 == (xor (c0 && a3) (xor (c1 && a2) (xor (c2 && a1) (xor (c3 && a0)
        (xor (c4 && a5) (xor (c5 && a6) (xor (c6 && a7) (c7 && a4))))))))) &&
    ((a3 == (xor (c0 && a4) (xor (c1 && a5) (xor (c2 && a6) (xor (c3 && a7)
        (xor (c4 && a0) (xor (c5 && a3) (xor (c6 && a2) (c7 && a1))))))))) &&
    ((a2 == (xor (c0 && a5) (xor (c1 && a6) (xor (c2 && a7) (xor (c3 && a4)
        (xor (c4 && a1) (xor (c5 && a0) (xor (c6 && a3) (c7 && a2))))))))) &&
    ((a1 == (xor (c0 && a6) (xor (c1 && a7) (xor (c2 && a4) (xor (c3 && a5)
        (xor (c4 && a2) (xor (c5 && a1) (xor (c6 && a0) (c7 && a3))))))))) &&
    ((a0 == (xor (c0 && a7) (xor (c1 && a4) (xor (c2 && a5) (xor (c3 && a6)
        (xor (c4 && a3) (xor (c5 && a2) (xor (c6 && a1) (c7 && a0))))))))))))))))

/-- Search for a cofactor `c` with `c · x = x · a 0`. -/
def duoG0 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : Bool :=
  exB fun c0 => exB fun c1 => exB fun c2 => exB fun c3 =>
  exB fun c4 => exB fun c5 => exB fun c6 => exB fun c7 =>
    duoEq0 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7

/-- Search for a cofactor `c` with `c · x = x · a 1`. -/
def duoG1 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : Bool :=
  exB fun c0 => exB fun c1 => exB fun c2 => exB fun c3 =>
  exB fun c4 => exB fun c5 => exB fun c6 => exB fun c7 =>
    duoEq1 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7

/-- Search for a cofactor `c` with `c · x = x · a 2`. -/
def duoG2 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : Bool :=
  exB fun c0 => exB fun c1 => exB fun c2 => exB fun c3 =>
  exB fun c4 => exB fun c5 => exB fun c6 => exB fun c7 =>
    duoEq2 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7

/-- Search for a cofactor `c` with `c · x = x · a 3`. -/
def duoG3 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : Bool :=
  exB fun c0 => exB fun c1 => exB fun c2 => exB fun c3 =>
  exB fun c4 => exB fun c5 => exB fun c6 => exB fun c7 =>
    duoEq3 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7

/-- Search for a cofactor `c` with `c · x = x · xa 0`. -/
def duoG4 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : Bool :=
  exB fun c0 => exB fun c1 => exB fun c2 => exB fun c3 =>
  exB fun c4 => exB fun c5 => exB fun c6 => exB fun c7 =>
    duoEq4 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7

/-- Search for a cofactor `c` with `c · x = x · xa 1`. -/
def duoG5 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : Bool :=
  exB fun c0 => exB fun c1 => exB fun c2 => exB fun c3 =>
  exB fun c4 => exB fun c5 => exB fun c6 => exB fun c7 =>
    duoEq5 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7

/-- Search for a cofactor `c` with `c · x = x · xa 2`. -/
def duoG6 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : Bool :=
  exB fun c0 => exB fun c1 => exB fun c2 => exB fun c3 =>
  exB fun c4 => exB fun c5 => exB fun c6 => exB fun c7 =>
    duoEq6 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7

/-- Search for a cofactor `c` with `c · x = x · xa 3`. -/
def duoG7 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : Bool :=
  exB fun c0 => exB fun c1 => exB fun c2 => exB fun c3 =>
  exB fun c4 => exB fun c5 => exB fun c6 => exB fun c7 =>
    duoEq7 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7

/-- The whole of Marks's case analysis: for every one of the `256` elements `x` of `𝔽₂Q₈` and
every one of the eight `g ∈ Q₈` there is a `c` with `x · g = c · x`. -/
def duoCheck : Bool :=
  allB fun a0 => allB fun a1 => allB fun a2 => allB fun a3 =>
  allB fun a4 => allB fun a5 => allB fun a6 => allB fun a7 =>
  (duoG0 a0 a1 a2 a3 a4 a5 a6 a7 &&
   (duoG1 a0 a1 a2 a3 a4 a5 a6 a7 &&
   (duoG2 a0 a1 a2 a3 a4 a5 a6 a7 &&
   (duoG3 a0 a1 a2 a3 a4 a5 a6 a7 &&
   (duoG4 a0 a1 a2 a3 a4 a5 a6 a7 &&
   (duoG5 a0 a1 a2 a3 a4 a5 a6 a7 &&
   (duoG6 a0 a1 a2 a3 a4 a5 a6 a7 &&
   (duoG7 a0 a1 a2 a3 a4 a5 a6 a7))))))))

theorem duoCheck_true : duoCheck = true := by decide +kernel

theorem duo_ex0 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 : Bool,
      duoEq0 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 = true := by
  have h := duoCheck_true
  unfold duoCheck at h
  replace h := allB_elim h a0
  replace h := allB_elim h a1
  replace h := allB_elim h a2
  replace h := allB_elim h a3
  replace h := allB_elim h a4
  replace h := allB_elim h a5
  replace h := allB_elim h a6
  replace h := allB_elim h a7
  replace h := (Bool.and_eq_true_iff.mp h).1
  unfold duoG0 at h
  obtain ⟨c0, h⟩ := exB_elim h
  obtain ⟨c1, h⟩ := exB_elim h
  obtain ⟨c2, h⟩ := exB_elim h
  obtain ⟨c3, h⟩ := exB_elim h
  obtain ⟨c4, h⟩ := exB_elim h
  obtain ⟨c5, h⟩ := exB_elim h
  obtain ⟨c6, h⟩ := exB_elim h
  obtain ⟨c7, h⟩ := exB_elim h
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, h⟩

theorem duo_ex1 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 : Bool,
      duoEq1 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 = true := by
  have h := duoCheck_true
  unfold duoCheck at h
  replace h := allB_elim h a0
  replace h := allB_elim h a1
  replace h := allB_elim h a2
  replace h := allB_elim h a3
  replace h := allB_elim h a4
  replace h := allB_elim h a5
  replace h := allB_elim h a6
  replace h := allB_elim h a7
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).1
  unfold duoG1 at h
  obtain ⟨c0, h⟩ := exB_elim h
  obtain ⟨c1, h⟩ := exB_elim h
  obtain ⟨c2, h⟩ := exB_elim h
  obtain ⟨c3, h⟩ := exB_elim h
  obtain ⟨c4, h⟩ := exB_elim h
  obtain ⟨c5, h⟩ := exB_elim h
  obtain ⟨c6, h⟩ := exB_elim h
  obtain ⟨c7, h⟩ := exB_elim h
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, h⟩

theorem duo_ex2 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 : Bool,
      duoEq2 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 = true := by
  have h := duoCheck_true
  unfold duoCheck at h
  replace h := allB_elim h a0
  replace h := allB_elim h a1
  replace h := allB_elim h a2
  replace h := allB_elim h a3
  replace h := allB_elim h a4
  replace h := allB_elim h a5
  replace h := allB_elim h a6
  replace h := allB_elim h a7
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).1
  unfold duoG2 at h
  obtain ⟨c0, h⟩ := exB_elim h
  obtain ⟨c1, h⟩ := exB_elim h
  obtain ⟨c2, h⟩ := exB_elim h
  obtain ⟨c3, h⟩ := exB_elim h
  obtain ⟨c4, h⟩ := exB_elim h
  obtain ⟨c5, h⟩ := exB_elim h
  obtain ⟨c6, h⟩ := exB_elim h
  obtain ⟨c7, h⟩ := exB_elim h
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, h⟩

theorem duo_ex3 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 : Bool,
      duoEq3 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 = true := by
  have h := duoCheck_true
  unfold duoCheck at h
  replace h := allB_elim h a0
  replace h := allB_elim h a1
  replace h := allB_elim h a2
  replace h := allB_elim h a3
  replace h := allB_elim h a4
  replace h := allB_elim h a5
  replace h := allB_elim h a6
  replace h := allB_elim h a7
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).1
  unfold duoG3 at h
  obtain ⟨c0, h⟩ := exB_elim h
  obtain ⟨c1, h⟩ := exB_elim h
  obtain ⟨c2, h⟩ := exB_elim h
  obtain ⟨c3, h⟩ := exB_elim h
  obtain ⟨c4, h⟩ := exB_elim h
  obtain ⟨c5, h⟩ := exB_elim h
  obtain ⟨c6, h⟩ := exB_elim h
  obtain ⟨c7, h⟩ := exB_elim h
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, h⟩

theorem duo_ex4 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 : Bool,
      duoEq4 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 = true := by
  have h := duoCheck_true
  unfold duoCheck at h
  replace h := allB_elim h a0
  replace h := allB_elim h a1
  replace h := allB_elim h a2
  replace h := allB_elim h a3
  replace h := allB_elim h a4
  replace h := allB_elim h a5
  replace h := allB_elim h a6
  replace h := allB_elim h a7
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).1
  unfold duoG4 at h
  obtain ⟨c0, h⟩ := exB_elim h
  obtain ⟨c1, h⟩ := exB_elim h
  obtain ⟨c2, h⟩ := exB_elim h
  obtain ⟨c3, h⟩ := exB_elim h
  obtain ⟨c4, h⟩ := exB_elim h
  obtain ⟨c5, h⟩ := exB_elim h
  obtain ⟨c6, h⟩ := exB_elim h
  obtain ⟨c7, h⟩ := exB_elim h
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, h⟩

theorem duo_ex5 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 : Bool,
      duoEq5 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 = true := by
  have h := duoCheck_true
  unfold duoCheck at h
  replace h := allB_elim h a0
  replace h := allB_elim h a1
  replace h := allB_elim h a2
  replace h := allB_elim h a3
  replace h := allB_elim h a4
  replace h := allB_elim h a5
  replace h := allB_elim h a6
  replace h := allB_elim h a7
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).1
  unfold duoG5 at h
  obtain ⟨c0, h⟩ := exB_elim h
  obtain ⟨c1, h⟩ := exB_elim h
  obtain ⟨c2, h⟩ := exB_elim h
  obtain ⟨c3, h⟩ := exB_elim h
  obtain ⟨c4, h⟩ := exB_elim h
  obtain ⟨c5, h⟩ := exB_elim h
  obtain ⟨c6, h⟩ := exB_elim h
  obtain ⟨c7, h⟩ := exB_elim h
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, h⟩

theorem duo_ex6 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 : Bool,
      duoEq6 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 = true := by
  have h := duoCheck_true
  unfold duoCheck at h
  replace h := allB_elim h a0
  replace h := allB_elim h a1
  replace h := allB_elim h a2
  replace h := allB_elim h a3
  replace h := allB_elim h a4
  replace h := allB_elim h a5
  replace h := allB_elim h a6
  replace h := allB_elim h a7
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).1
  unfold duoG6 at h
  obtain ⟨c0, h⟩ := exB_elim h
  obtain ⟨c1, h⟩ := exB_elim h
  obtain ⟨c2, h⟩ := exB_elim h
  obtain ⟨c3, h⟩ := exB_elim h
  obtain ⟨c4, h⟩ := exB_elim h
  obtain ⟨c5, h⟩ := exB_elim h
  obtain ⟨c6, h⟩ := exB_elim h
  obtain ⟨c7, h⟩ := exB_elim h
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, h⟩

theorem duo_ex7 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 : Bool,
      duoEq7 a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 = true := by
  have h := duoCheck_true
  unfold duoCheck at h
  replace h := allB_elim h a0
  replace h := allB_elim h a1
  replace h := allB_elim h a2
  replace h := allB_elim h a3
  replace h := allB_elim h a4
  replace h := allB_elim h a5
  replace h := allB_elim h a6
  replace h := allB_elim h a7
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  replace h := (Bool.and_eq_true_iff.mp h).2
  unfold duoG7 at h
  obtain ⟨c0, h⟩ := exB_elim h
  obtain ⟨c1, h⟩ := exB_elim h
  obtain ⟨c2, h⟩ := exB_elim h
  obtain ⟨c3, h⟩ := exB_elim h
  obtain ⟨c4, h⟩ := exB_elim h
  obtain ⟨c5, h⟩ := exB_elim h
  obtain ⟨c6, h⟩ := exB_elim h
  obtain ⟨c7, h⟩ := exB_elim h
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, h⟩

end R_25.Aux

open QuaternionGroup R_25.Aux in
/-- **`x · g ∈ R · x` in coordinates**, for every coefficient vector and every group element.
This is Marks's case analysis, run by the kernel over `Bool` (see `R_25.Aux.duoCheck`). -/
theorem q8_tuple_duo :
    ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : ZMod 2) (g : QuaternionGroup 2),
      ∃ c0 c1 c2 c3 c4 c5 c6 c7 : ZMod 2, ∀ h,
        mkQ a0 a1 a2 a3 a4 a5 a6 a7 (h * g⁻¹)
          = ∑ u, mkQ c0 c1 c2 c3 c4 c5 c6 c7 u * mkQ a0 a1 a2 a3 a4 a5 a6 a7 (u⁻¹ * h) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  obtain ⟨x0, rfl⟩ := b2_surj a0
  obtain ⟨x1, rfl⟩ := b2_surj a1
  obtain ⟨x2, rfl⟩ := b2_surj a2
  obtain ⟨x3, rfl⟩ := b2_surj a3
  obtain ⟨x4, rfl⟩ := b2_surj a4
  obtain ⟨x5, rfl⟩ := b2_surj a5
  obtain ⟨x6, rfl⟩ := b2_surj a6
  obtain ⟨x7, rfl⟩ := b2_surj a7
  refine forall_q8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `g = a 0`
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, hc⟩ := duo_ex0 x0 x1 x2 x3 x4 x5 x6 x7
    simp only [duoEq0, Bool.and_eq_true_iff, beq_iff_eq] at hc
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hc
    refine ⟨b2 y0, b2 y1, b2 y2, b2 y3, b2 y4, b2 y5, b2 y6, b2 y7, ?_⟩
    refine forall_q8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e0
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e1
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e2
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e3
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e4
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e5
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e6
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e7
  · -- `g = a 1`
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, hc⟩ := duo_ex1 x0 x1 x2 x3 x4 x5 x6 x7
    simp only [duoEq1, Bool.and_eq_true_iff, beq_iff_eq] at hc
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hc
    refine ⟨b2 y0, b2 y1, b2 y2, b2 y3, b2 y4, b2 y5, b2 y6, b2 y7, ?_⟩
    refine forall_q8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e0
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e1
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e2
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e3
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e4
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e5
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e6
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e7
  · -- `g = a 2`
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, hc⟩ := duo_ex2 x0 x1 x2 x3 x4 x5 x6 x7
    simp only [duoEq2, Bool.and_eq_true_iff, beq_iff_eq] at hc
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hc
    refine ⟨b2 y0, b2 y1, b2 y2, b2 y3, b2 y4, b2 y5, b2 y6, b2 y7, ?_⟩
    refine forall_q8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e0
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e1
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e2
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e3
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e4
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e5
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e6
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e7
  · -- `g = a 3`
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, hc⟩ := duo_ex3 x0 x1 x2 x3 x4 x5 x6 x7
    simp only [duoEq3, Bool.and_eq_true_iff, beq_iff_eq] at hc
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hc
    refine ⟨b2 y0, b2 y1, b2 y2, b2 y3, b2 y4, b2 y5, b2 y6, b2 y7, ?_⟩
    refine forall_q8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e0
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e1
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e2
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e3
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e4
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e5
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e6
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_a, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e7
  · -- `g = xa 0`
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, hc⟩ := duo_ex4 x0 x1 x2 x3 x4 x5 x6 x7
    simp only [duoEq4, Bool.and_eq_true_iff, beq_iff_eq] at hc
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hc
    refine ⟨b2 y0, b2 y1, b2 y2, b2 y3, b2 y4, b2 y5, b2 y6, b2 y7, ?_⟩
    refine forall_q8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e0
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e1
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e2
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e3
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e4
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e5
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e6
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e7
  · -- `g = xa 1`
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, hc⟩ := duo_ex5 x0 x1 x2 x3 x4 x5 x6 x7
    simp only [duoEq5, Bool.and_eq_true_iff, beq_iff_eq] at hc
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hc
    refine ⟨b2 y0, b2 y1, b2 y2, b2 y3, b2 y4, b2 y5, b2 y6, b2 y7, ?_⟩
    refine forall_q8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e0
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e1
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e2
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e3
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e4
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e5
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e6
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e7
  · -- `g = xa 2`
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, hc⟩ := duo_ex6 x0 x1 x2 x3 x4 x5 x6 x7
    simp only [duoEq6, Bool.and_eq_true_iff, beq_iff_eq] at hc
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hc
    refine ⟨b2 y0, b2 y1, b2 y2, b2 y3, b2 y4, b2 y5, b2 y6, b2 y7, ?_⟩
    refine forall_q8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e0
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e1
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e2
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e3
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e4
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e5
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e6
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e7
  · -- `g = xa 3`
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, hc⟩ := duo_ex7 x0 x1 x2 x3 x4 x5 x6 x7
    simp only [duoEq7, Bool.and_eq_true_iff, beq_iff_eq] at hc
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hc
    refine ⟨b2 y0, b2 y1, b2 y2, b2 y3, b2 y4, b2 y5, b2 y6, b2 y7, ?_⟩
    refine forall_q8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e0
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e1
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e2
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_a, a_mul_xa, xa_mul_a, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e3
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e4
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e5
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e6
    · rw [sum_q8]
      simp +decide only [a_inv, xa_inv, a_mul_xa, xa_mul_xa, mkQ, reduceIte,
        ← b2_and, ← b2_xor]
      exact congrArg b2 e7


theorem q8_coeff_duo (A : QuaternionGroup 2 → ZMod 2) (g : QuaternionGroup 2) :
    ∃ C : QuaternionGroup 2 → ZMod 2, ∀ h, A (h * g⁻¹) = ∑ u, C u * A (u⁻¹ * h) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hc⟩ := q8_tuple_duo
    (A (.a 0)) (A (.a 1)) (A (.a 2)) (A (.a 3))
    (A (.xa 0)) (A (.xa 1)) (A (.xa 2)) (A (.xa 3)) g
  rw [R_25.Aux.mkQ_eta A] at hc
  exact ⟨R_25.Aux.mkQ c0 c1 c2 c3 c4 c5 c6 c7, hc⟩

theorem R_25.Aux.mul_single_mem_span (x : R_25.Aux.A) (g : QuaternionGroup 2) :
    x * MonoidAlgebra.single g 1 ∈ Ideal.span ({x} : Set R_25.Aux.A) := by
  obtain ⟨C, hC⟩ := q8_coeff_duo (fun u => x.coeff u) g
  obtain ⟨c, hc⟩ := R_25.Aux.exists_of_coeff C
  have hEq : x * MonoidAlgebra.single g 1 = c * x := by
    refine R_25.Aux.ext_coeff fun h => ?_
    rw [MonoidAlgebra.coeff_mul_single_apply, mul_one, R_25.Aux.coeff_mul_univ]
    simpa [hc] using hC h
  rw [hEq]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

end DartLean
