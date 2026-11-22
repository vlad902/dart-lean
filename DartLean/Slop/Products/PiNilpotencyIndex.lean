module


public import DartLean.Slop.Products.PiIdealLattice
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic
public import TauCeti.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

universe u

namespace DartLean

/-! # The unbounded-nilpotency-index witness family `∏_{i ∈ ℕ} ℤ/2^{i+1}`

Shared infrastructure for the `MP_5`/`MP_6` (finite / arbitrary products) column
(nilpotent-radical / nil-radical / π-regular / rad-nil family).

The `BooleanWitness = ∏_ℕ 𝔽₂` (`DartLean/Slop/Products/PiBooleanProducts.lean`) is useless here: its Jacobson radical is `⊥`, so *every* radical-nilpotency condition holds of it trivially.
The failure needed here is the opposite one — factors whose radicals are individually
nilpotent but with **unbounded nilpotency index**, so that the product's radical is nil-free of any
uniform bound.

`NilFactor i = ℤ/2^{i+1}` is the cheapest such family: it is finite (hence Artinian, hence with
nilpotent radical, hence strongly π-regular and π-regular), its radical is `(2)` with nilpotency
index exactly `i + 1`, and the constant tuple `twoElt = (2)ᵢ` lies in `J(∏ᵢ ℤ/2^{i+1})` (via
`PiIdeal.jacobson_pi`) while being **not nilpotent**.  One element therefore refutes `MP_6` for
`P_21`, `P_22`, `P_45`, `P_46`, `P_97` and `P_128` at once.

The file has three parts:

* **generic finite-ring facts** (`exists_pow_eq_pow_add`, `exists_pow_eq_pow_succ_mul`,
  `exists_pow_mul_mul_pow`) — every finite ring is strongly π-regular and π-regular (its
  Jacobson radical is nilpotent by Mathlib's `IsArtinianRing.isNilpotent_jacobson`);
* **generic radical facts** (`isNilpotent_of_mem`, `mem_jacobson_of_isNilpotent`,
  `isUnit_one_sub_of_mem_jacobson`, `Ideal.list_prod_mem_pow`);
* **the family itself** and its two key facts, `twoElt_mem_jacobson` and
  `not_isNilpotent_twoElt`, plus the packaged `pow_ne_pow_mul` used by the two π-regularity
  refutations.
-/

namespace PiNilIndex

/-! ## Generic facts about finite rings -/

/-- In a finite ring the powers of any element repeat: `xᵐ = xᵐ⁺ᵖ` for some `m, p > 0`. -/
theorem exists_pow_eq_pow_add {R : Type*} [Ring R] [Finite R] (x : R) :
    ∃ m p : ℕ, 0 < m ∧ 0 < p ∧ x ^ m = x ^ (m + p) := by
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => x ^ (k + 1))
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact ⟨a + 1, b - a, Nat.succ_pos _, by omega,
      by simpa [show a + 1 + (b - a) = b + 1 by omega] using h⟩
  · exact ⟨b + 1, a - b, Nat.succ_pos _, by omega,
      by simpa [show b + 1 + (a - b) = a + 1 by omega] using h.symm⟩

/-- Iterating `xᵐ = xᵐ⁺ᵖ`. -/
theorem pow_eq_pow_add_mul {M : Type*} [Monoid M] {a : M} {m p : ℕ} (h : a ^ m = a ^ (m + p))
    (k : ℕ) : a ^ m = a ^ (m + k * p) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc a ^ m = a ^ (m + k * p) := ih
        _ = a ^ m * a ^ (k * p) := by rw [← pow_add]
        _ = a ^ (m + p) * a ^ (k * p) := by rw [← h]
        _ = a ^ (m + (k + 1) * p) := by rw [← pow_add]; congr 1; ring

/-- **Every finite ring is strongly π-regular** (`P_45`'s predicate). -/
theorem exists_pow_eq_pow_succ_mul {R : Type*} [Ring R] [Finite R] (x : R) :
    ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y := by
  obtain ⟨m, p, hm, hp, h⟩ := exists_pow_eq_pow_add x
  refine ⟨m, x ^ (p - 1), hm, ?_⟩
  calc x ^ m = x ^ (m + p) := h
    _ = x ^ (m + 1) * x ^ (p - 1) := by rw [← pow_add]; congr 1; omega

/-- **Every finite ring is π-regular** (`P_46`'s predicate). -/
theorem exists_pow_mul_mul_pow {R : Type*} [Ring R] [Finite R] (a : R) :
    ∃ (x : R) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n := by
  obtain ⟨m, p, hm, hp, h⟩ := exists_pow_eq_pow_add a
  refine ⟨a ^ (m * p - m), m, hm, ?_⟩
  have hk : a ^ m = a ^ (m + m * p) := pow_eq_pow_add_mul h m
  calc a ^ m * a ^ (m * p - m) * a ^ m = a ^ (m + (m * p - m) + m) := by
        rw [← pow_add, ← pow_add]
    _ = a ^ (m + m * p) := by congr 1; have : m ≤ m * p := Nat.le_mul_of_pos_right m hp; omega
    _ = a ^ m := hk.symm

/-! ## Generic radical facts -/

/-- An element of a nilpotent ideal is nilpotent. -/
theorem isNilpotent_of_mem {R : Type*} [Ring R] {I : Ideal R} (hI : IsNilpotent I) {x : R}
    (hx : x ∈ I) : IsNilpotent x := by
  obtain ⟨n, hn⟩ := hI
  refine ⟨n, ?_⟩
  have hmem : x ^ n ∈ I ^ n := Ideal.pow_mem_pow hx n
  rw [hn] at hmem
  simpa using hmem

/-- In a **commutative** ring every nilpotent element lies in the Jacobson radical. -/
theorem mem_jacobson_of_isNilpotent {R : Type*} [CommRing R] {x : R} (hx : IsNilpotent x) :
    x ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  obtain ⟨n, hn⟩ := hx
  exact IsNilpotent.isUnit_one_add ⟨n, by rw [mul_pow, hn, mul_zero]⟩

/-- `1 - z` is a unit whenever `z` lies in the Jacobson radical. -/
theorem isUnit_one_sub_of_mem_jacobson {R : Type*} [Ring R] {z : R}
    (hz : z ∈ Ring.jacobson R) : IsUnit (1 - z) := by
  have h := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hz (-1)
  simpa [sub_eq_add_neg] using h

/-- **A nilpotent Jacobson radical is left T-nilpotent** (`P_21 → P_97`): a product of enough
elements of `J` already lies in a vanishing power of `J`. -/
theorem exists_listProd_eq_zero_of_isNilpotent_jacobson {R : Type*} [Ring R]
    (h : IsNilpotent (Ring.jacobson R)) (f : ℕ → R) (hf : ∀ i, f i ∈ Ring.jacobson R) :
    ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).prod = 0 := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  have hlen : (List.ofFn (fun i : Fin (N + 1) => f i)).length = N + 1 := by simp
  have hmem : ∀ x ∈ List.ofFn (fun i : Fin (N + 1) => f i), x ∈ Ring.jacobson R := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hf i
  have := Ideal.list_prod_mem_pow (I := Ring.jacobson R) hmem
  rw [hlen] at this
  rw [Ideal.IsTwoSided.pow_succ, hN, mul_zero] at this
  simpa using this

/-! ## Powers and nilpotency in a product

The finite-index "take the sup of the indices" fact that makes `MP_5` true for the whole
radical-nilpotency family, and whose failure for an infinite index type is exactly what `twoElt`
witnesses below.  (The companion ideal-level facts `PiIdeal.pi_bot` and `PiIdeal.pi_pow_le`
— `(∏ᵢ Jᵢ)ⁿ ≤ ∏ᵢ Jᵢⁿ` — already live in `DartLean/Slop/Products/PiChainConditions.lean`.) -/

variable {ι : Type u} {R : ι → Type u} [∀ i, Ring (R i)]

/-- **A tuple with nilpotent coordinates is nilpotent, over a finite index type** — take the sup
of the finitely many individual nilpotency degrees.  This is exactly the step that fails for an
infinite index type. -/
theorem isNilpotent_pi_of_finite [Finite ι] {x : ∀ i, R i} (h : ∀ i, IsNilpotent (x i)) :
    IsNilpotent x := by
  classical
  cases nonempty_fintype ι
  choose N hN using h
  refine ⟨Finset.univ.sup N, funext fun i => ?_⟩
  have hle : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
  have hsplit : x i ^ (Finset.univ.sup N)
      = x i ^ (N i) * x i ^ (Finset.univ.sup N - N i) := by
    rw [← pow_add]; congr 1; omega
  change x i ^ _ = 0
  rw [hsplit, hN i, zero_mul]

/-! ## The family `NilFactor i = ℤ/2^{i+1}` -/

/-- The index type of the unbounded-nilpotency-index family, in `Type u`. -/
abbrev NilIdx : Type u := ULift.{u} ℕ

/-- `ℤ/2^{i+1}`, in `Type u`.  Finite, commutative, local, with Jacobson radical `(2)` of
nilpotency index exactly `i + 1`. -/
abbrev NilFactor (i : NilIdx.{u}) : Type u := ULift.{u} (ZMod (2 ^ (i.down + 1)))

instance (i : NilIdx.{u}) : Finite (NilFactor.{u} i) :=
  Finite.of_equiv _ Equiv.ulift.symm

/-- `∏_{i ∈ ℕ} ℤ/2^{i+1}` written as a literal dependent product over `Type u`, which is the
shape `MP_5`/`MP_6` quantify over. -/
abbrev NilProd : Type u := ∀ i : NilIdx.{u}, NilFactor.{u} i

/-- The constant tuple `(2, 2, 2, …)`. -/
def twoElt : NilProd.{u} := fun _ => ULift.up 2

theorem twoElt_pow_apply (n : ℕ) (i : NilIdx.{u}) :
    (twoElt.{u} ^ n) i = ULift.up ((2 : ZMod (2 ^ (i.down + 1))) ^ n) := rfl

/-- `2ⁿ ≠ 0` in `ℤ/2^{k+1}` as soon as `n ≤ k`. -/
theorem two_pow_ne_zero {k n : ℕ} (h : n ≤ k) : (2 : ZMod (2 ^ (k + 1))) ^ n ≠ 0 := by
  have hcast : ((2 : ZMod (2 ^ (k + 1))) ^ n) = ((2 ^ n : ℕ) : ZMod (2 ^ (k + 1))) := by
    push_cast; ring
  rw [hcast, Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hdvd
  omega

/-- **`(2, 2, …)` is not nilpotent in `∏_{i} ℤ/2^{i+1}`** — its `n`-th power is nonzero in every
coordinate `i ≥ n`. -/
theorem not_isNilpotent_twoElt : ¬ IsNilpotent (twoElt.{u}) := by
  rintro ⟨n, hn⟩
  have h := congrFun hn (ULift.up n)
  rw [twoElt_pow_apply] at h
  exact two_pow_ne_zero (le_refl n) (ULift.up_injective h)

theorem twoElt_pow_ne_zero (n : ℕ) : twoElt.{u} ^ n ≠ 0 := fun h =>
  not_isNilpotent_twoElt ⟨n, h⟩

/-- **`(2, 2, …)` lies in the Jacobson radical of the product**: `2` is nilpotent in each
(commutative) factor, and `J(∏ᵢ Rᵢ) = ∏ᵢ J(Rᵢ)` needs no finiteness (`PiIdeal.jacobson_pi`). -/
theorem twoElt_mem_jacobson : twoElt.{u} ∈ Ring.jacobson NilProd.{u} := by
  rw [PiIdeal.jacobson_pi, Ideal.mem_pi]
  intro i
  refine mem_jacobson_of_isNilpotent (R := NilFactor.{u} i) ⟨i.down + 1, ?_⟩
  change ULift.up ((2 : ZMod (2 ^ (i.down + 1))) ^ (i.down + 1)) = 0
  have : ((2 : ZMod (2 ^ (i.down + 1))) ^ (i.down + 1)) = ((2 ^ (i.down + 1) : ℕ) : ZMod _) := by
    push_cast; ring
  rw [this, ZMod.natCast_self]
  rfl

/-- **The packaged refuter for the two π-regularity conditions.**  `2ⁿ = 2ⁿ z` with `z` in the
radical forces `2ⁿ (1 - z) = 0`, and `1 - z` is a unit, so `2ⁿ = 0` — which never happens. -/
theorem pow_ne_pow_mul {n : ℕ} {z : NilProd.{u}} (hz : z ∈ Ring.jacobson NilProd.{u}) :
    twoElt.{u} ^ n ≠ twoElt.{u} ^ n * z := by
  intro h
  have hzero : twoElt.{u} ^ n * (1 - z) = 0 := by
    rw [mul_sub, mul_one, ← h, sub_self]
  obtain ⟨v, hv⟩ := isUnit_one_sub_of_mem_jacobson hz
  apply twoElt_pow_ne_zero n
  have hzv : twoElt.{u} ^ n * (v : NilProd.{u}) = 0 := by rw [hv]; exact hzero
  calc twoElt.{u} ^ n
      = twoElt.{u} ^ n * (v : NilProd.{u}) * ((v⁻¹ : (NilProd.{u})ˣ) : NilProd.{u}) := by simp
    _ = 0 := by rw [hzv, zero_mul]

end PiNilIndex

end DartLean
