module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace DartLean

/-! # Classical Krull dimension `0` from a nilpotent ideal with commutative regular quotient

`DartLean/Slop/Dimension/ClassicalKrullDimension.lean` gets `ringClassicalKrullDim R = 0` out of `R` being
Artinian (`LOG_000544`).  This file supplies the other standard source of dimension `0`, the one
that covers rings which are *not* Artinian on either side:

> if `N` is a **nilpotent** two-sided ideal of `R` such that `R ⧸ N` is **commutative** and **von
> Neumann regular**, then every prime two-sided ideal of `R` is maximal among two-sided ideals,
> so `ringClassicalKrullDim R = 0`.

Both quotient hypotheses are stated elementwise (`x * y - y * x ∈ N` and `x - x * x * y ∈ N`), so
no quotient ring has to be constructed and the ideal `N` never has to be identified with a kernel.

The argument is the noncommutative form of "in a commutative von Neumann regular ring every prime
is maximal": from `x - x * x * y ∈ N` one gets `x * r * (1 - x * y) ∈ N` for **every** `r`
(commutativity modulo `N` is exactly what lets `r` be pushed past `x` and `y`), so primeness of
`P` splits into `x ∈ P` or `1 - x * y ∈ P`, and the second alternative would put `1` into any
proper ideal containing `x`.

`ringClassicalKrullDim_trivSqZeroExt_eq_zero` is the packaged case `R = A ⋉ M` with `A`
commutative von Neumann regular — the shape of every triangular ring `[[A, N], [0, B]]` with `A`,
`B` commutative von Neumann regular (`Triangular A B N = TrivSqZeroExt (A × B) …`).
-/

section General

variable {R : Type*} [Ring R]

/-- **If `x * r * (1 - x * y)` lies in a prime `P` for all `r`, and `x` lies in a proper
two-sided ideal `Q ⊇ P`, then `x ∈ P`.** -/
private theorem mem_of_forall_mul_mul_mem {P Q : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    (hQ : Q ≠ ⊤) (hPQ : P ≤ Q) {x y : R} (hx : x ∈ Q)
    (hkey : ∀ r : R, x * r * (1 - x * y) ∈ P) : x ∈ P := by
  refine (hP.2 x (1 - x * y) hkey).resolve_right fun hmem => hQ ?_
  refine (TwoSidedIdeal.one_mem_iff Q).mp ?_
  have h1 : (1 : R) = (1 - x * y) + x * y := by abel
  rw [h1]
  exact Q.add_mem (hPQ hmem) (Q.mul_mem_right _ _ hx)

/-- **A ring with a nilpotent two-sided ideal `N` whose quotient is commutative and von Neumann
regular has classical Krull dimension `0`.**

`hcomm` says `R ⧸ N` is commutative and `hreg` says it is von Neumann regular, both written
elementwise.  The conclusion is DART's `DIM_000001 = 0`. -/
theorem ringClassicalKrullDim_eq_zero_of_nilpotent_of_comm_vonNeumannRegular_mod
    (R : Type*) [Ring R] [Nontrivial R] (N : Ideal R) [N.IsTwoSided] (k : ℕ) (hk : N ^ k = ⊥)
    (hcomm : ∀ x y : R, x * y - y * x ∈ N)
    (hreg : ∀ x : R, ∃ y : R, x - x * x * y ∈ N) :
    ringClassicalKrullDim R = 0 := by
  have hmax : ∀ P : {P : TwoSidedIdeal R // IsPrimeIdeal P}, IsMax P := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ hPQ
    have hNP : N ≤ P.asIdeal :=
      le_of_pow_le_of_isPrimeIdeal hP N k (by rw [hk]; exact bot_le)
    intro x hx
    obtain ⟨y, hy⟩ := hreg x
    have hPQ' : P ≤ Q := hPQ
    have hx' : x ∈ Q := hx
    refine mem_of_forall_mul_mul_mem (y := y) hP hQ.1 hPQ' hx' fun r => ?_
    -- `x * r * (1 - x * y) = (x - x * x * y) * r - x * x * (r * y - y * r) - x * (r * x - x * r) * y`
    have hid : x * r * (1 - x * y)
        = (x - x * x * y) * r - x * x * (r * y - y * r) - x * (r * x - x * r) * y := by
      noncomm_ring
    have hmem : x * r * (1 - x * y) ∈ N := by
      rw [hid]
      exact N.sub_mem (N.sub_mem (Ideal.mul_mem_right _ _ hy)
        (Ideal.mul_mem_left _ _ (hcomm r y)))
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hcomm r x)))
    exact TwoSidedIdeal.mem_asIdeal.mp (hNP hmem)
  exact le_antisymm (Order.krullDim_nonpos_iff_forall_isMax.mpr hmax) Order.krullDim_nonneg

end General

section TrivSqZeroExt

variable (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

/-- The first-coordinate projection `A ⋉ M →+* A` as a plain ring hom (Mathlib's
`TrivSqZeroExt.fstHom` is an `AlgHom` and needs `IsCentralScalar`, which fails for the genuinely
two-sided bimodules of a triangular ring). -/
def tsFstRingHom : TrivSqZeroExt A M →+* A where
  toFun := TrivSqZeroExt.fst
  map_one' := TrivSqZeroExt.fst_one
  map_mul' := TrivSqZeroExt.fst_mul
  map_zero' := TrivSqZeroExt.fst_zero
  map_add' := TrivSqZeroExt.fst_add

omit [SMulCommClass A Aᵐᵒᵖ M] in
@[simp] theorem tsFstRingHom_apply (x : TrivSqZeroExt A M) : tsFstRingHom A M x = x.fst := rfl

/-- **`A ⋉ M` has classical Krull dimension `0` whenever `A` is a commutative von Neumann regular
ring.**  In particular this covers every triangular ring `[[A, N], [0, B]]` with `A` and `B`
commutative von Neumann regular, since `Triangular A B N = TrivSqZeroExt (A × B) …`. -/
theorem ringClassicalKrullDim_trivSqZeroExt_eq_zero [Nontrivial A]
    (hvnr : ∀ a : A, ∃ b : A, a = a * a * b) :
    ringClassicalKrullDim (TrivSqZeroExt A M) = 0 := by
  set f := tsFstRingHom A M with hf
  refine ringClassicalKrullDim_eq_zero_of_nilpotent_of_comm_vonNeumannRegular_mod
    (TrivSqZeroExt A M) (RingHom.ker f) 2 ?_ ?_ ?_
  · rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one, eq_bot_iff,
      Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker, hf, tsFstRingHom_apply] at ha hb
    refine Ideal.mem_bot.mpr (TrivSqZeroExt.ext ?_ ?_)
    · rw [TrivSqZeroExt.fst_mul, ha, zero_mul, TrivSqZeroExt.fst_zero]
    · rw [TrivSqZeroExt.snd_mul, ha, hb, zero_smul, MulOpposite.op_zero, zero_smul, add_zero,
        TrivSqZeroExt.snd_zero]
  · intro x y
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul, mul_comm, sub_self]
  · intro x
    obtain ⟨b, hb⟩ := hvnr (f x)
    refine ⟨TrivSqZeroExt.inl b, ?_⟩
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul]
    have : f (TrivSqZeroExt.inl b) = b := TrivSqZeroExt.fst_inl M b
    rw [this, ← hb, sub_self]

end TrivSqZeroExt

end DartLean
