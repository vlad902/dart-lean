module

public import Mathlib.Algebra.Ring.Subring.MulOpposite
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.GroupTheory.OreLocalization.OreSet
public import Mathlib.RingTheory.Nilpotent.Defs

@[expose] public section

/-! # Sequences that lie in a subring at almost all coordinates

For a ring `S` and a subring `T`, `R_100919.ring T` is the subring of `ℕ → S` of the
sequences `x` with `xₙ ∈ T` for all but finitely many `n`. This is the shape of the rings in
D. Herbera, P. Menal, *On rings whose finitely generated faithful modules are generators*,
J. Algebra **122** (1989) 425–438, Prop. 1.5.

This file has the basic API: the elements `single n d` (supported at `n`), the central idempotents
`e n = single n 1`, reducedness, the isomorphism `(ring T)ᵐᵒᵖ ≃+* ring T.op`, and a criterion
for failure of the right Ore condition (`not_oreSet_op`). -/

namespace DartLean

namespace R_100919

universe u

variable {S : Type u} [Ring S] (T : Subring S)

/-- The sequences in `ℕ → S` whose terms lie in `T` at all but finitely many coordinates. -/
def ring : Subring (ℕ → S) where
  carrier := {x | {n | x n ∉ T}.Finite}
  mul_mem' {x y} hx hy := (hx.union hy).subset fun n hn => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h hn
    exact hn (T.mul_mem h.1 h.2)
  one_mem' := by simp [T.one_mem]
  add_mem' {x y} hx hy := (hx.union hy).subset fun n hn => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h hn
    exact hn (T.add_mem h.1 h.2)
  zero_mem' := by simp [T.zero_mem]
  neg_mem' {x} hx := hx.subset fun n hn => by
    simp only [Set.mem_ofPred_eq] at hn ⊢
    exact fun h => hn (by simpa using T.neg_mem h)

variable {T}

theorem mem_ring {x : ℕ → S} : x ∈ ring T ↔ {n | x n ∉ T}.Finite := Iff.rfl

theorem mem_ring_of_forall {x : ℕ → S} (h : ∀ n, x n ∈ T) : x ∈ ring T := by
  rw [mem_ring]; simp [h]

theorem mem_ring_of_subset {x y : ℕ → S} (hy : y ∈ ring T) (h : ∀ n, y n ∈ T → x n ∈ T) :
    x ∈ ring T :=
  (mem_ring.mp hy).subset fun n hn hy => hn (h n hy)

@[simp] theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → ring T) (n : ℕ) :
    ((∑ i ∈ s, f i : ring T) : ℕ → S) n = ∑ i ∈ s, (f i : ℕ → S) n := by
  rw [← Finset.sum_apply]
  exact congrFun (map_sum (ring T).subtype f s) n

variable (T)

/-- The sequence `d` at coordinate `n`, `0` elsewhere. -/
def single (n : ℕ) (d : S) : ring T :=
  ⟨Pi.single n d, (Set.finite_singleton n).subset fun m hm => by
    by_contra h
    rw [Set.mem_singleton_iff] at h
    simp only [Set.mem_ofPred_eq, Pi.single_apply, h, ite_false] at hm
    exact hm T.zero_mem⟩

/-- The central idempotent `e n`, with `1` at coordinate `n` and `0` elsewhere. -/
def e (n : ℕ) : ring T := single T n 1

variable {T}

theorem single_apply (n : ℕ) (d : S) (m : ℕ) :
    (single T n d : ℕ → S) m = if m = n then d else 0 := Pi.single_apply n d m

@[simp] theorem single_apply_self (n : ℕ) (d : S) : (single T n d : ℕ → S) n = d := by
  simp [single_apply]

theorem single_mul (n : ℕ) (d : S) (a : ring T) :
    single T n d * a = single T n (d * (a : ℕ → S) n) := by
  ext m
  change (single T n d : ℕ → S) m * (a : ℕ → S) m = _
  simp only [single_apply]
  split_ifs with h <;> simp [h]

theorem mul_single (n : ℕ) (d : S) (a : ring T) :
    a * single T n d = single T n ((a : ℕ → S) n * d) := by
  ext m
  change (a : ℕ → S) m * (single T n d : ℕ → S) m = _
  simp only [single_apply]
  split_ifs with h <;> simp [h]

theorem single_add (n : ℕ) (d d' : S) : single T n (d + d') = single T n d + single T n d' := by
  ext m
  change (single T n (d + d') : ℕ → S) m = (single T n d : ℕ → S) m + (single T n d' : ℕ → S) m
  simp only [single_apply]
  split_ifs <;> simp

@[simp] theorem single_zero (n : ℕ) : single T n (0 : S) = 0 := by
  ext m
  change (single T n 0 : ℕ → S) m = 0
  simp [single_apply]

theorem e_mul (n : ℕ) (a : ring T) : e T n * a = single T n ((a : ℕ → S) n) := by
  rw [e, single_mul, one_mul]

theorem mul_e (n : ℕ) (a : ring T) : a * e T n = single T n ((a : ℕ → S) n) := by
  rw [e, mul_single, mul_one]

theorem e_comm (n : ℕ) (a : ring T) : e T n * a = a * e T n := by rw [e_mul, mul_e]

theorem e_mul_single (n : ℕ) (d : S) : e T n * single T n d = single T n d := by
  rw [e_mul, single_apply_self]

theorem single_mul_e (n : ℕ) (d : S) : single T n d * e T n = single T n d := by
  rw [mul_e, single_apply_self]

theorem single_mul_single (n : ℕ) (d d' : S) :
    single T n d * single T n d' = single T n (d * d') := by
  rw [single_mul, single_apply_self]

theorem e_mul_e (n : ℕ) : e T n * e T n = e T n :=
  e_mul_single n 1

theorem e_ne_zero [Nontrivial S] (n : ℕ) : e T n ≠ 0 := by
  intro h
  have := congrArg (fun x : ring T => (x : ℕ → S) n) h
  simp [e] at this

open Classical in
/-- The indicator of a set of coordinates, an element of `ring T`. -/
noncomputable def ind (s : Set ℕ) : ring T :=
  ⟨fun n => if n ∈ s then 1 else 0, mem_ring_of_forall fun n => by
    split_ifs
    exacts [T.one_mem, T.zero_mem]⟩

open Classical in
theorem ind_apply (s : Set ℕ) (n : ℕ) :
    (ind (T := T) s : ℕ → S) n = if n ∈ s then 1 else 0 := rfl

/-- **`ring T` is reduced** when `S` is. -/
instance [IsReduced S] : IsReduced (ring T) :=
  isReduced_of_injective (ring T).subtype Subtype.val_injective

/-! ### The opposite ring -/

/-- `(ring T)ᵐᵒᵖ ≃+* ring T.op`, coordinatewise. -/
def opEquiv : (ring T)ᵐᵒᵖ ≃+* ring T.op where
  toFun x := ⟨fun n => MulOpposite.op ((x.unop : ℕ → S) n), x.unop.property⟩
  invFun y := MulOpposite.op ⟨fun n => ((y : ℕ → Sᵐᵒᵖ) n).unop, y.property⟩
  left_inv x := rfl
  right_inv y := rfl
  map_mul' x y := by
    ext n
    change MulOpposite.op ((y.unop : ℕ → S) n * (x.unop : ℕ → S) n) = _
    rw [MulOpposite.op_mul]
    rfl
  map_add' x y := by
    ext n
    change MulOpposite.op ((x.unop : ℕ → S) n + (y.unop : ℕ → S) n) = _
    rw [MulOpposite.op_add]
    rfl

@[simp] theorem opEquiv_apply (x : (ring T)ᵐᵒᵖ) (n : ℕ) :
    (opEquiv x : ℕ → Sᵐᵒᵖ) n = MulOpposite.op ((x.unop : ℕ → S) n) := rfl

/-! ### Regular elements and failure of the right Ore condition -/

/-- A sequence with nonzero entries lying in `T` everywhere is a two-sided non-zero-divisor. -/
theorem op_mem_nonZeroDivisors [NoZeroDivisors S] {x : ring T}
    (hx : ∀ n, (x : ℕ → S) n ≠ 0) : MulOpposite.op x ∈ nonZeroDivisors (ring T)ᵐᵒᵖ := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;>
  · apply MulOpposite.unop_injective
    ext n
    have h := congrArg (fun z : (ring T)ᵐᵒᵖ => (z.unop : ℕ → S) n) hy
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero,
      Subring.coe_mul, Subring.coe_zero, Pi.mul_apply, Pi.zero_apply] at h
    rcases mul_eq_zero.mp h with h | h
    · first | exact absurd h (hx n) | exact h
    · first | exact absurd h (hx n) | exact h

/-- A non-zero-divisor of `(ring T)ᵐᵒᵖ` has all entries nonzero. -/
theorem apply_ne_zero_of_mem_nonZeroDivisors [Nontrivial S] {y : (ring T)ᵐᵒᵖ}
    (hy : y ∈ nonZeroDivisors (ring T)ᵐᵒᵖ) (n : ℕ) : (y.unop : ℕ → S) n ≠ 0 := by
  intro h0
  have hz : y * MulOpposite.op (e T n) = 0 := by
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero, e_mul, h0,
      single_zero]
  have := (mem_nonZeroDivisors_iff.mp hy).1 _ hz
  exact e_ne_zero (T := T) n (MulOpposite.op_injective (this.trans MulOpposite.op_zero.symm))

/-- **Failure of the right Ore condition.** If `t, c ∈ T` satisfy `t f ≠ c t g` for all
`f, g ∈ T` with `g ≠ 0` (so `t T ∩ c t T = 0`), and `t`, `c t` are nonzero, then the constant
sequences `(t)` and `(c t)` violate the right Ore condition in `ring T`: there is no Ore set
structure on the regular elements of `(ring T)ᵐᵒᵖ`. -/
theorem not_oreSet_op [NoZeroDivisors S] [Nontrivial S] {t c : S} (ht : t ∈ T) (hc : c ∈ T)
    (ht0 : t ≠ 0) (hct0 : c * t ≠ 0)
    (hsep : ∀ f g : S, f ∈ T → g ∈ T → g ≠ 0 → t * f ≠ c * t * g) :
    ¬ Nonempty (OreLocalization.OreSet (nonZeroDivisors (ring T)ᵐᵒᵖ)) := by
  rintro ⟨inst⟩
  let s : ring T := ⟨fun _ => t, mem_ring_of_forall fun _ => ht⟩
  let r : ring T := ⟨fun _ => c * t, mem_ring_of_forall fun _ => T.mul_mem hc ht⟩
  have hr : MulOpposite.op r ∈ nonZeroDivisors (ring T)ᵐᵒᵖ :=
    op_mem_nonZeroDivisors fun _ => hct0
  have he := OreLocalization.ore_eq (S := nonZeroDivisors (ring T)ᵐᵒᵖ) (MulOpposite.op s) ⟨_, hr⟩
  set D := OreLocalization.oreDenom (S := nonZeroDivisors (ring T)ᵐᵒᵖ) (MulOpposite.op s) ⟨_, hr⟩
  set N := OreLocalization.oreNum (S := nonZeroDivisors (ring T)ᵐᵒᵖ) (MulOpposite.op s) ⟨_, hr⟩
  -- `he : N * op r = D * op s`, i.e. `r N = s D` in `ring T`.
  have he' : ∀ n, c * t * (N.unop : ℕ → S) n = t * ((D : (ring T)ᵐᵒᵖ).unop : ℕ → S) n := by
    intro n
    have h := congrArg (fun z : (ring T)ᵐᵒᵖ => (z.unop : ℕ → S) n) he
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, Subring.coe_mul, Pi.mul_apply] at h
    exact h.symm
  -- Pick a coordinate where both `N` and `D` are in `T`.
  obtain ⟨n, hn⟩ := ((mem_ring.mp N.unop.property).union (mem_ring.mp (D : (ring T)ᵐᵒᵖ).unop.property)).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
  have hD0 := apply_ne_zero_of_mem_nonZeroDivisors D.property n
  have hN0 : (N.unop : ℕ → S) n ≠ 0 := by
    intro h0
    have := he' n
    rw [h0, mul_zero] at this
    exact mul_ne_zero ht0 hD0 this.symm
  exact hsep _ _ hn.2 hn.1 hN0 (he' n).symm

end R_100919

end DartLean
