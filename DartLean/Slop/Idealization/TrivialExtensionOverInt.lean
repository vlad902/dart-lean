module

public import DartLean.Ring
public import DartLean.Slop.Distributive.ArithmeticalCriterion
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Tactic.Module

@[expose] public section

universe u

namespace DartLean

open TrivSqZeroExt

/-! # The trivial extension `T(ℤ, M) = ℤ ⋉ M` of `ℤ` by a `ℤ`-module

Everything DART's `RING_000063 = T(ℤ, ℤ(2^∞))` needs, proved for an arbitrary `ℤ`-module `M`
under the two hypotheses that the Prüfer group supplies:

* **divisibility** — for `n ≠ 0` every `y : M` is `n • z`;
* **uniseriality in elementwise form** — any two elements of `M` are comparable for
  divisibility.

The results:

* `arithCriterion_trivSqZeroExt` — `T(ℤ, M)` is **arithmetical** (`ArithCriterion`, the
  elementwise Jensen/Fuchs criterion `1 ∈ ((a):b) + ((b):a)`).  The four-case witness table is
  spelled out in that lemma's docstring; divisibility of `M` is exactly what makes the mixed
  cases `a.fst = 0 ≠ b.fst` solvable, and comparability is what makes the case
  `a.fst = b.fst = 0` solvable.
* `kerIdeal_isPrime`, `kerIdeal_le_of_isPrime`, `kerIdeal_ne_bot` — `P = 0 ⋉ M` is a nonzero
  prime contained in **every** prime (it squares to zero, `TrivSqZeroExt.kerIdeal_sq`), so it is
  *the* unique minimal prime.
* `ideal_le_total_of_le_kerIdeal` — the ideals below `P` are exactly the submodules of `M`
  (`idealToSub`), hence linearly ordered: `P` is **uniserial**.
* `quotKerEquiv : T(ℤ, M) ⧸ P ≃+* ULift ℤ` — the quotient is `ℤ`.
* `not_isLocalRing` — `3` and `1 - 3 = -2` are both non-units, so `T(ℤ, M)` is **not local**.

`Module ℤᵐᵒᵖ M` and `IsCentralScalar ℤ M` are hypotheses here rather than instances: Mathlib
derives neither from `AddCommGroup M`, and making them global instances would be intrusive.  The
concrete witness supplies them for its own module only, see `DartLean/Slop/Modules/PruferTwoGroup.lean`.
-/

/-- **Comparable cyclic submodules ⟹ a linearly ordered submodule lattice.**  If `N₁ ⊄ N₂` and
`N₂ ⊄ N₁`, pick `x ∈ N₁ \ N₂` and `y ∈ N₂ \ N₁`; comparability of `x` and `y` puts one of them in
the other's submodule. -/
theorem submodule_le_total_of_cyclic_comparable {A : Type*} {M : Type*} [Ring A]
    [AddCommGroup M] [Module A M]
    (h : ∀ x y : M, (∃ n : A, n • x = y) ∨ (∃ n : A, n • y = x))
    (N₁ N₂ : Submodule A M) : N₁ ≤ N₂ ∨ N₂ ≤ N₁ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h₁, h₂⟩ := hcon
  obtain ⟨x, hxN₁, hxN₂⟩ := IsConcreteLE.not_le_iff_exists.mp h₁
  obtain ⟨y, hyN₂, hyN₁⟩ := IsConcreteLE.not_le_iff_exists.mp h₂
  rcases h x y with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact hyN₁ (hn ▸ N₁.smul_mem n hxN₁)
  · exact hxN₂ (hn ▸ N₂.smul_mem n hyN₂)

namespace TrivInt

variable {M : Type u} [AddCommGroup M] [Module ℤᵐᵒᵖ M] [IsCentralScalar ℤ M]

/-- The second coordinate of a product in `T(ℤ, M)`, with the right action rewritten as the left
one (`IsCentralScalar`). -/
theorem snd_mul' (x y : TrivSqZeroExt ℤ M) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd := by
  rw [snd_mul, op_smul_eq_smul]

/-- **`T(ℤ, M)` is arithmetical** when `M` is divisible and uniserial.

The witnesses for `1 ∈ ((a) : b) + ((b) : a)`, writing `a = (a₀, a₁)`, `b = (b₀, b₁)`:

* `a₀ = b₀ = 0`: one of `a₁, b₁` is a multiple of the other, say `b₁ = n • a₁`; take
  `s = 1, t = 0, u = inl n, v = 0` (all products land in the square-zero ideal, where only the
  `ℤ`-coefficients matter).
* `a₀ = 0 ≠ b₀`: `s = 0, t = 1, u = 0, v = inr v₁` with `b₀ • v₁ = a₁` — **divisibility**.
* `a₀ ≠ 0 = b₀`: symmetrically `s = 1, t = 0, u = inr u₁, v = 0` with `a₀ • u₁ = b₁`.
* `a₀ ≠ 0 ≠ b₀`: with `d = gcd(a₀, b₀)`, `a₀ = dα`, `b₀ = dβ`, `xα + yβ = 1`, take
  `s = inl (xα)`, `t = inl (yβ)`, `u = inl (xβ) + inr u₁`, `v = inl (yα) + inr v₁`, where
  `a₀ • u₁ = (-x) • w` and `b₀ • v₁ = y • w` for `w = β • a₁ - α • b₁` — divisibility again.

(The mixed case is not an accident of the proof: `a₀ ≠ 0 = b₀` *forces* `b₁ ∈ a₀ M`, so any `M`
for which `T(ℤ, M)` is arithmetical is divisible.) -/
theorem arithCriterion_trivSqZeroExt
    (hdiv : ∀ n : ℤ, n ≠ 0 → ∀ y : M, ∃ z, n • z = y)
    (hcmp : ∀ x y : M, (∃ n : ℤ, n • x = y) ∨ (∃ n : ℤ, n • y = x)) :
    ArithCriterion (TrivSqZeroExt ℤ M) := by
  intro a b
  by_cases ha : a.fst = 0
  · by_cases hb : b.fst = 0
    · rcases hcmp a.snd b.snd with ⟨n, hn⟩ | ⟨n, hn⟩
      · refine ⟨1, 0, inl n, 0, by ring, ?_, by simp⟩
        refine TrivSqZeroExt.ext ?_ ?_ <;> simp [fst_mul, ha, hb, hn]
      · refine ⟨0, 1, 0, inl n, by ring, by simp, ?_⟩
        refine TrivSqZeroExt.ext ?_ ?_ <;> simp [fst_mul, ha, hb, hn]
    · obtain ⟨v₁, hv₁⟩ := hdiv b.fst hb a.snd
      refine ⟨0, 1, 0, inr v₁, by ring, by simp, ?_⟩
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp [fst_mul, ha, hv₁]
  · by_cases hb : b.fst = 0
    · obtain ⟨u₁, hu₁⟩ := hdiv a.fst ha b.snd
      refine ⟨1, 0, inr u₁, 0, by ring, ?_, by simp⟩
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp [fst_mul, hb, hu₁]
    · have hgpos : 0 < Int.gcd a.fst b.fst :=
        Nat.pos_of_ne_zero fun h => ha (Int.gcd_eq_zero_iff.mp h).1
      set d : ℤ := (Int.gcd a.fst b.fst : ℤ) with hd
      set α : ℤ := a.fst / d with hα'
      set β : ℤ := b.fst / d with hβ'
      have hα : d * α = a.fst := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
      have hβ : d * β = b.fst := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
      obtain ⟨x, y, hxy⟩ : IsCoprime α β :=
        Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hgpos)
      set w : M := β • a.snd - α • b.snd with hw
      obtain ⟨u₁, hu₁⟩ := hdiv a.fst ha ((-x) • w)
      obtain ⟨v₁, hv₁⟩ := hdiv b.fst hb (y • w)
      refine ⟨inl (x*α), inl (y*β), inl (x*β) + inr u₁, inl (y*α) + inr v₁, ?_, ?_, ?_⟩
      · rw [← inl_add]
        have h1 : x * α + y * β = 1 := by linarith [hxy]
        rw [h1]; rfl
      · refine TrivSqZeroExt.ext ?_ ?_
        · simp only [fst_mul, fst_inl, fst_add, fst_inr, add_zero]
          rw [← hα, ← hβ]; ring
        · simp only [snd_mul', fst_inl, snd_inl, fst_add, snd_add, fst_inr, snd_inr, add_zero,
            zero_add, smul_zero]
          rw [hu₁, hw]
          module
      · refine TrivSqZeroExt.ext ?_ ?_
        · simp only [fst_mul, fst_inl, fst_add, fst_inr, add_zero]
          rw [← hα, ← hβ]; ring
        · simp only [snd_mul', fst_inl, snd_inl, fst_add, snd_add, fst_inr, snd_inr, add_zero,
            zero_add, smul_zero]
          rw [hv₁, hw]
          module

/-! ### The square-zero ideal `P = 0 ⋉ M` -/

theorem mem_kerIdeal_iff_fst {x : TrivSqZeroExt ℤ M} : x ∈ kerIdeal ℤ M ↔ x.fst = 0 := by
  simp [kerIdeal, RingHom.mem_ker]

theorem kerIdeal_ne_bot [Nontrivial M] : kerIdeal ℤ M ≠ ⊥ := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  intro h
  have hmem : (inr m : TrivSqZeroExt ℤ M) ∈ kerIdeal ℤ M := mem_kerIdeal_iff_fst.mpr (by simp)
  rw [h, Ideal.mem_bot] at hmem
  exact hm (by simpa using congrArg TrivSqZeroExt.snd hmem)

omit [IsCentralScalar ℤ M] in
/-- **`T(ℤ, M)` has a nonzero element of square zero** — any `inr m` with `m ≠ 0`.  (This is what
kills arithmeticity of `T(ℤ, M)[X]` and `T(ℤ, M)⟦X⟧`, see
`DartLean/Slop/Valuation/SquareZeroArithmetical.lean`.) -/
theorem exists_ne_zero_sq_eq_zero [Nontrivial M] :
    ∃ c : TrivSqZeroExt ℤ M, c ≠ 0 ∧ c * c = 0 := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  refine ⟨inr m, fun h => hm (by simpa using congrArg TrivSqZeroExt.snd h), inr_mul_inr (R := ℤ) m m⟩

/-- `P = 0 ⋉ M` is prime: `(xy).fst = x.fst * y.fst` and `ℤ` is a domain. -/
theorem kerIdeal_isPrime : (kerIdeal ℤ M).IsPrime := by
  constructor
  · intro h
    have h1 : (1 : TrivSqZeroExt ℤ M) ∈ kerIdeal ℤ M := h ▸ Submodule.mem_top
    rw [mem_kerIdeal_iff_fst, fst_one] at h1
    exact one_ne_zero h1
  · intro x y hxy
    rw [mem_kerIdeal_iff_fst, fst_mul] at hxy
    rcases mul_eq_zero.mp hxy with h | h
    · exact Or.inl (mem_kerIdeal_iff_fst.mpr h)
    · exact Or.inr (mem_kerIdeal_iff_fst.mpr h)

/-- `P = 0 ⋉ M` lies in **every** prime: `x ∈ P` squares to zero. -/
theorem kerIdeal_le_of_isPrime (Q : Ideal (TrivSqZeroExt ℤ M)) (hQ : Q.IsPrime) :
    kerIdeal ℤ M ≤ Q := by
  intro x hx
  rw [mem_kerIdeal_iff_fst] at hx
  have hsq : x * x = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [fst_mul, hx]
    · simp [snd_mul, hx]
  rcases hQ.mem_or_mem (show x * x ∈ Q from hsq ▸ Q.zero_mem) with h | h <;> exact h

/-- The `ℤ`-submodule of `M` cut out by an ideal of `T(ℤ, M)`. -/
def idealToSub (I : Ideal (TrivSqZeroExt ℤ M)) : Submodule ℤ M where
  carrier := {m : M | (inr m : TrivSqZeroExt ℤ M) ∈ I}
  add_mem' := fun {p q} hp hq => by
    simp only [Set.mem_ofPred_eq] at *
    rw [inr_add]; exact I.add_mem hp hq
  zero_mem' := by simp only [Set.mem_ofPred_eq, inr_zero]; exact I.zero_mem
  smul_mem' := fun c {p} hp => by
    simp only [Set.mem_ofPred_eq] at *
    rw [← inl_mul_inr]
    exact I.mul_mem_left _ hp

theorem le_of_idealToSub_le {I J : Ideal (TrivSqZeroExt ℤ M)} (hI : I ≤ kerIdeal ℤ M)
    (h : idealToSub I ≤ idealToSub J) : I ≤ J := by
  intro x hx
  have hx0 : x = inr x.snd := (mem_kerIdeal_iff_inr ℤ M x).mp (hI hx)
  have hmem : x.snd ∈ idealToSub I := by
    change (inr x.snd : TrivSqZeroExt ℤ M) ∈ I
    rwa [← hx0]
  have h2 : (inr x.snd : TrivSqZeroExt ℤ M) ∈ J := h hmem
  rwa [← hx0] at h2

omit [IsCentralScalar ℤ M] in
theorem idealToSub_mono {I J : Ideal (TrivSqZeroExt ℤ M)} (h : I ≤ J) :
    idealToSub I ≤ idealToSub J := fun _ hm => h hm

/-- **`P = 0 ⋉ M` is uniserial**: the ideals of `T(ℤ, M)` below it are the submodules of `M`,
which are linearly ordered because `M` is. -/
theorem ideal_le_total_of_le_kerIdeal
    (hcmp : ∀ x y : M, (∃ n : ℤ, n • x = y) ∨ (∃ n : ℤ, n • y = x))
    (I J : Ideal (TrivSqZeroExt ℤ M)) (hI : I ≤ kerIdeal ℤ M) (hJ : J ≤ kerIdeal ℤ M) :
    I ≤ J ∨ J ≤ I := by
  rcases submodule_le_total_of_cyclic_comparable hcmp (idealToSub I) (idealToSub J) with h | h
  · exact Or.inl (le_of_idealToSub_le hI h)
  · exact Or.inr (le_of_idealToSub_le hJ h)

/-- **The idempotents of `T(ℤ, M)` are `0` and `1`.**  `(a, m)² = (a, m)` forces `a² = a`, so
`a ∈ {0, 1}` in `ℤ`, and the second coordinate then reads `0 = m` resp. `2m = m`. -/
theorem idempotents_trivSqZeroExt : idempotents (TrivSqZeroExt ℤ M) = {0, 1} := by
  ext x
  simp only [idempotents, Set.mem_ofPred_eq, IsIdempotentElem, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hx
    have hfst : x.fst * x.fst = x.fst := congrArg TrivSqZeroExt.fst hx
    have hsnd : x.fst • x.snd + x.fst • x.snd = x.snd := by
      rw [← snd_mul' x x, hx]
    have h01 : x.fst = 0 ∨ x.fst = 1 := by
      rcases mul_eq_zero.mp (show x.fst * (x.fst - 1) = 0 by linarith [hfst]) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith [h])
    rcases h01 with h | h
    · left
      refine TrivSqZeroExt.ext (by rw [fst_zero]; exact h) ?_
      rw [h, zero_smul, add_zero] at hsnd
      rw [snd_zero, ← hsnd]
    · right
      refine TrivSqZeroExt.ext (by rw [fst_one]; exact h) ?_
      rw [h, one_smul] at hsnd
      rw [snd_one]
      have h2 : x.snd + x.snd - x.snd = x.snd - x.snd := by rw [hsnd]
      simpa using h2
  · rintro (rfl | rfl)
    · exact mul_zero 0
    · exact mul_one 1

/-! ### `T(ℤ, M) ⧸ P ≃ ℤ`, and non-locality -/

variable (M) in
/-- `fst : T(ℤ, M) → ℤ` as a ring hom. -/
def fstR : TrivSqZeroExt ℤ M →+* ℤ where
  toFun := TrivSqZeroExt.fst
  map_one' := fst_one
  map_mul' := fst_mul
  map_zero' := fst_zero
  map_add' := fst_add

omit [IsCentralScalar ℤ M] in
@[simp] theorem fstR_apply (x : TrivSqZeroExt ℤ M) : fstR M x = x.fst := rfl

variable (M) in
/-- `fst : T(ℤ, M) → ULift ℤ`, the universe-`u` form. -/
def fstUlift : TrivSqZeroExt ℤ M →+* ULift.{u} ℤ where
  toFun x := ULift.up x.fst
  map_one' := by simp [fst_one]; rfl
  map_mul' x y := by simp [fst_mul]; rfl
  map_zero' := by simp [fst_zero]; rfl
  map_add' x y := by simp [fst_add]; rfl

omit [IsCentralScalar ℤ M] in
@[simp] theorem fstUlift_apply (x : TrivSqZeroExt ℤ M) : fstUlift M x = ULift.up x.fst := rfl

omit [IsCentralScalar ℤ M] in
theorem fstUlift_surjective : Function.Surjective (fstUlift M) :=
  fun y => ⟨inl y.down, by simp⟩

theorem ker_fstUlift : RingHom.ker (fstUlift M) = kerIdeal ℤ M := by
  ext x
  simp only [RingHom.mem_ker, mem_kerIdeal_iff_fst, fstUlift_apply]
  constructor
  · intro h; exact congrArg ULift.down h
  · intro h; rw [h]; rfl

variable (M) in
/-- **`T(ℤ, M) ⧸ (0 ⋉ M) ≃+* ℤ`.** -/
noncomputable def quotKerEquiv : (TrivSqZeroExt ℤ M ⧸ kerIdeal ℤ M) ≃+* ULift.{u} ℤ :=
  (Ideal.quotEquivOfEq (ker_fstUlift (M := M)).symm).trans
    (RingHom.quotientKerEquivOfSurjective (fstUlift_surjective (M := M)))

omit [IsCentralScalar ℤ M] in
/-- **`T(ℤ, M)` is not local**: `3` and `1 - 3 = -2` are both non-units of `ℤ`, and `fst` is a
ring hom, so `inl 3` and `1 - inl 3` are both non-units of `T(ℤ, M)`. -/
theorem not_isLocalRing : ¬ IsLocalRing (TrivSqZeroExt ℤ M) := by
  intro h
  have := h
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (inl (3 : ℤ) : TrivSqZeroExt ℤ M) with hu | hu
  · have h3 : IsUnit ((3 : ℤ)) := by simpa using hu.map (fstR M)
    rw [Int.isUnit_iff] at h3; omega
  · have h1 : (1 : TrivSqZeroExt ℤ M) - inl 3 = inl (-2 : ℤ) := by
      rw [show ((-2 : ℤ)) = 1 - 3 by ring, inl_sub, inl_one]
    rw [h1] at hu
    have h3 : IsUnit ((-2 : ℤ)) := by simpa using hu.map (fstR M)
    rw [Int.isUnit_iff] at h3; omega

end TrivInt

end DartLean
