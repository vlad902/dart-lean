module


public import DartLean.Slop.Products.PiIdealLattice
public import DartLean.Slop.Radicals.JacobsonQuasiRegular
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.HopkinsLevitzki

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
  `Ideal.list_prod_mem_pow`);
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
  obtain ⟨v, hv⟩ := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hz
  apply twoElt_pow_ne_zero n
  have hzv : twoElt.{u} ^ n * (v : NilProd.{u}) = 0 := by rw [hv]; exact hzero
  calc twoElt.{u} ^ n
      = twoElt.{u} ^ n * (v : NilProd.{u}) * ((v⁻¹ : (NilProd.{u})ˣ) : NilProd.{u}) := by simp
    _ = 0 := by rw [hzv, zero_mul]

end PiNilIndex

end DartLean

namespace DartLean.T_241Aux

variable {R : Type*} [Ring R]

/-- The descending chain of left ideals `R * a ⊇ R * a² ⊇ ⋯`, packaged for
`IsArtinian.monotone_stabilizes`. Right multiplication (`LinearMap.mulRight`) is an endomorphism
of `R` as a **left** `R`-module (`(r • x) * a = r • (x * a)` is just associativity); its range is
the left ideal `R * a` and its kernel is the left annihilator `{c | c * a = 0}`, so the two chains
below are chains of left ideals — exactly what left DCC/ACC control. -/
def T_241_imgChain (a : R) : ℕ →o (Submodule R R)ᵒᵈ where
  toFun m := LinearMap.range (LinearMap.mulRight R (a ^ m))
  monotone' i j hij := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact ⟨x * a ^ k, by
      simp only [LinearMap.mulRight_apply, mul_assoc, ← pow_add, Nat.add_comm k i]⟩

end DartLean.T_241Aux

namespace DartLean.T_241Aux

variable {R : Type*} [Ring R]

/-- The ascending chain of left annihilators `l.ann a ⊆ l.ann a² ⊆ ⋯`, packaged for
`monotone_stabilizes_iff_noetherian`. -/
def T_241_annChain (a : R) : ℕ →o Submodule R R where
  toFun m := LinearMap.ker (LinearMap.mulRight R (a ^ m))
  monotone' i j hij := by
    intro c hc
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    simp only [LinearMap.mem_ker, LinearMap.mulRight_apply] at hc ⊢
    rw [pow_add, ← mul_assoc, hc, zero_mul]

end DartLean.T_241Aux

namespace DartLean.T_241Aux

variable {R : Type*} [Ring R]

/-- **A left Artinian ring is π-regular.**

Fitting's lemma applied to right multiplication by `a` on `R` as a left module. Left DCC makes
`R * aᵐ` stabilize and left ACC (Hopkins–Levitzki: left Artinian ⟹ left Noetherian) makes
`l.ann aᵐ` stabilize; at a common index `N ≥ 1` we get `a^N = w * a^N * a^N` from the first, and
then `(1 - a^N * w) * a^(2N) = 0` forces `(1 - a^N * w) * a^N = 0` by the second, i.e.
`a^N * w * a^N = a^N`. -/
theorem T_241_piRegular_of_isArtinianRing (R : Type*) [Ring R] [IsArtinianRing R] (a : R) :
    ∃ (x : R) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n := by
  obtain ⟨n₁, h₁⟩ := IsArtinian.monotone_stabilizes (T_241_imgChain a)
  obtain ⟨n₂, h₂⟩ :=
    monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherianRing R) (T_241_annChain a)
  set N := max (max n₁ n₂) 1
  have hN1 : n₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN2 : n₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  -- the two stabilizations, between index `N` and index `N + N`
  -- (`(Submodule R R)ᵒᵈ` is definitionally `Submodule R R`, so these retype silently)
  have himg : LinearMap.range (LinearMap.mulRight R (a ^ N))
      = LinearMap.range (LinearMap.mulRight R (a ^ (N + N))) := by
    change T_241_imgChain a N = T_241_imgChain a (N + N)
    rw [← h₁ N hN1, h₁ (N + N) (hN1.trans (Nat.le_add_right _ _))]
  have hann : LinearMap.ker (LinearMap.mulRight R (a ^ N))
      = LinearMap.ker (LinearMap.mulRight R (a ^ (N + N))) := by
    change T_241_annChain a N = T_241_annChain a (N + N)
    rw [← h₂ N hN2, h₂ (N + N) (hN2.trans (Nat.le_add_right _ _))]
  -- `a ^ N ∈ R * a ^ (N + N)`, i.e. `a ^ N = w * a ^ N * a ^ N` for some `w`
  have hmem : a ^ N ∈ LinearMap.range (LinearMap.mulRight R (a ^ (N + N))) := by
    rw [← himg]
    exact ⟨1, by simp⟩
  obtain ⟨w, hw⟩ := hmem
  simp only [LinearMap.mulRight_apply, pow_add] at hw
  refine ⟨w, N, hNpos, ?_⟩
  -- `c := 1 - a ^ N * w` kills `a ^ (N + N)`, hence (by `hann`) already kills `a ^ N`
  have hc : (1 - a ^ N * w) * a ^ (N + N) = 0 := by
    rw [pow_add, sub_mul, one_mul, mul_assoc (a ^ N) w, hw, sub_self]
  have key : (1 - a ^ N * w) * a ^ N = 0 :=
    LinearMap.mem_ker.mp (by rw [hann]; exact LinearMap.mem_ker.mpr hc)
  rw [sub_mul, one_mul] at key
  exact (sub_eq_zero.mp key).symm

end DartLean.T_241Aux
