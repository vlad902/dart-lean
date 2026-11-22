module

public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.RingProperties.P_97.Def
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_100691` — NI ∧ T-nilpotent radical (left) ⟹ 2-primal

**Proof.**  Elementary, no literature source (DaRT's publications were searched).
1. *A prime ideal contains every T-nilpotent left ideal* (`mem_of_mem_jacobson`): if `x ∈ J ∖ P`
   with `P` prime, put `p₀ = x` and, given `pₙ ∉ P`, use primeness to pick `rₙ` with
   `pₙ rₙ x ∉ P`; set `pₙ₊₁ = pₙ rₙ x`.  The sequence `x, r₀x, r₁x, …` lies in `J` and all its
   prefix products `pₙ` avoid `P`, so none is `0`, contradicting T-nilpotence.  Only the left
   ideal property of `J` is used.
2. *In an NI ring every nilpotent lies in `J`*: `y x` is nilpotent for every `y`, so `1 + y x`
   is a unit.
3. So every nilpotent lies in every prime, and `NITwoPrimal.P_34_of_P_33` (Shin's
   "nilpotents = prime radical ⟹ 2-primal") finishes.
-/

namespace NITNilTwoPrimal

variable {R : Type u} [Ring R]

/-- **Left T-nilpotent form.**  If `J(R)` is left T-nilpotent in the index order of
`P_97`, every element of `J(R)` lies in every prime two-sided ideal. -/
theorem mem_of_mem_jacobson (hT : P_97.toPred R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {x : R} (hx : x ∈ Ring.jacobson R) : x ∈ P := by
  classical
  by_contra hxP
  have hnext : ∀ p : R, p ∉ P → ∃ r : R, p * r * x ∉ P := fun p hp => by
    by_contra h
    push Not at h
    rcases hP.2 p x h with h' | h'
    exacts [hp h', hxP h']
  let nxt : R → R := fun p => if hp : p ∉ P then (hnext p hp).choose else 0
  let p : ℕ → R := fun n => Nat.rec x (fun _ q => q * nxt q * x) n
  have hp0 : p 0 = x := rfl
  have hpS : ∀ n, p (n + 1) = p n * nxt (p n) * x := fun _ => rfl
  have hpP : ∀ n, p n ∉ P := by
    intro n
    induction n with
    | zero => exact hxP
    | succ n ih =>
      rw [hpS]
      have := (hnext (p n) ih).choose_spec
      simpa [nxt, ih] using this
  let f : ℕ → R := fun n => Nat.casesOn n x (fun m => nxt (p m) * x)
  have hf : ∀ i, f i ∈ Ring.jacobson R := by
    rintro (_ | m)
    · exact hx
    · exact (Ring.jacobson R).smul_mem _ hx
  have hprod : ∀ n, (List.ofFn fun i : Fin (n + 1) => f i).prod = p n := by
    intro n
    induction n with
    | zero => simp [f, hp0]
    | succ n ih =>
      rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
      rw [ih, hpS]
      simp only [f, mul_assoc]
  obtain ⟨n, hn⟩ := hT f hf
  exact hpP n (by rw [← hprod n, hn]; exact P.zero_mem)

/-- In an NI ring every nilpotent element lies in the Jacobson radical. -/
theorem mem_jacobson_of_isNilpotent (hNI : P_33 R) {x : R} (hx : IsNilpotent x) :
    x ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  exact fun y => (hNI.2.1 x y hx).isUnit_one_add

end NITNilTwoPrimal

/-- **T_100691**: an NI ring whose Jacobson radical is left T-nilpotent is 2-primal. -/
@[dart_ring_theorem]
theorem T_100691 {R : Type u} [Ring R] : P_33 R ∧ P_97.left R → P_34 R :=
  fun ⟨hNI, hT⟩ => NITwoPrimal.P_34_of_P_33 hNI fun _ hP _ hx =>
    NITNilTwoPrimal.mem_of_mem_jacobson hT hP (NITNilTwoPrimal.mem_jacobson_of_isNilpotent hNI hx)

/-- Mirror of **T_100691**: NI ∧ right T-nilpotent radical ⟹ 2-primal. -/
theorem T_100691_right {R : Type u} [Ring R] : P_33 R ∧ P_97.right R → P_34 R :=
  fun ⟨hNI, hT⟩ => (SymmetricRingProperty.symmetric_iff R P_34).mpr
    (T_100691 (R := Rᵐᵒᵖ) ⟨P_33.symmetric hNI, hT⟩)

end DartLean
