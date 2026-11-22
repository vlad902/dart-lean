module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Rat.Encodable
public import Aesop.BuiltinRules
public import Mathlib.Order.DirectedInverseSystem

@[expose] public section

/-!
# The block-doubling tower `M_{2^n}(ℚ)` / `T_{2^n}(ℚ)` and its direct limit

Shared infrastructure for DART's `RING_000181` (`⟵lim T_{2^n}(ℚ)`) and `RING_000183`
(`⟵lim M_{2^n}(ℚ)`), both of which are the direct limit of a tower of matrix rings under the
*block-diagonal doubling* embedding `A ↦ [[A,0],[0,A]]`.

## Design

Two choices make this painless.

1. **The index set of the `n`-th matrix ring is built recursively**, `I 0 = PUnit`,
   `I (n+1) = I n × Fin 2`, rather than as `Fin (2^n)`.  This is *definitionally* the index type
   of `Matrix.blockDiagonal`'s codomain, so the doubling map is literally
   `Matrix.blockDiagonalRingHom` precomposed with `A ↦ (fun _ ↦ A)` — no reindexing equivalence
   and no `Finset` reindexing argument is needed to see it is a ring hom.  The linear order that
   makes "upper triangular" meaningful is supplied separately by the rank function `rk`
   (`rk (x, c) = c * 2^n + rk x`), i.e. the block index is the *major* digit, matching
   `[[A,0],[0,A]]`.

2. **The composite `n → m` structure map is built by `Nat.leRecOn`** from the single-step doubling
   (`tower`), so the two `DirectedSystem` axioms reduce to `Nat.leRecOn_self` and an induction,
   and only the *one-step* map ever has to be analysed concretely.

Mathlib's `DirectLimit` (`Mathlib/Algebra/Colimit/DirectLimit.lean`, the explicit
quotient-of-a-sigma-type colimit of a directed system of `FunLike`s) then supplies the `Ring`
instance on the limit **for noncommutative systems too** — `Ring.DirectLimit`
(`Mathlib/Algebra/Colimit/Ring.lean`) is restricted to `CommRing`, but this one is not.
-/

namespace DartLean
namespace BlockDoubling

open Matrix

/-! ## A generic tower of ring homs indexed by `ℕ` -/

section Tower

variable {A : ℕ → Type*} [∀ n, Ring (A n)] (d : ∀ n, A n →+* A (n + 1))

/-- The composite `A n →+* A m` (`n ≤ m`) of the one-step maps `d`. -/
def tower (n m : ℕ) (h : n ≤ m) : A n →+* A m :=
  Nat.leRecOn (motive := fun k ↦ A n →+* A k) h (fun {_} φ ↦ (d _).comp φ) (RingHom.id (A n))

@[simp] theorem tower_self (n : ℕ) (h : n ≤ n) : tower d n n h = RingHom.id (A n) :=
  Nat.leRecOn_self _

theorem tower_succ (n m : ℕ) (h1 : n ≤ m) (h2 : n ≤ m + 1) :
    tower d n (m + 1) h2 = (d m).comp (tower d n m h1) :=
  Nat.leRecOn_succ h1 _

theorem tower_trans (n m p : ℕ) (h1 : n ≤ m) (h2 : m ≤ p) (x : A n) :
    tower d m p h2 (tower d n m h1 x) = tower d n p (h1.trans h2) x := by
  induction p, h2 using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
      rw [tower_succ d m p hp, tower_succ d n p (h1.trans hp)]
      simp only [RingHom.comp_apply]
      rw [ih]

instance towerDirectedSystem : DirectedSystem A (fun i j h ↦ tower d i j h) where
  map_self := by intro i x; rw [tower_self]; rfl
  map_map := by intro k j i hij hjk x; exact tower_trans d i j k hij hjk x

theorem tower_injective (hd : ∀ n, Function.Injective (d n)) (n m : ℕ) (h : n ≤ m) :
    Function.Injective (tower d n m h) := by
  induction m, h using Nat.le_induction with
  | base => rw [tower_self]; exact fun _ _ h ↦ h
  | succ m hm ih =>
      rw [tower_succ d n m hm]
      exact (hd m).comp ih

end Tower

/-! ## The index types `I n` (of size `2^n`) -/

/-- Index type of the `n`-th matrix ring: `I 0 = PUnit`, `I (n+1) = I n × Fin 2`.
Spelled with `Nat.rec` so that `I (n+1)` reduces to `I n × Fin 2` definitionally. -/
@[reducible] def I (n : ℕ) : Type := Nat.rec PUnit (fun _ J ↦ J × Fin 2) n

theorem I_zero : I 0 = PUnit := rfl
theorem I_succ (n : ℕ) : I (n + 1) = (I n × Fin 2) := rfl

instance instDecEqI : ∀ n, DecidableEq (I n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 => letI := instDecEqI n; inferInstanceAs (DecidableEq (I n × Fin 2))

instance instFintypeI : ∀ n, Fintype (I n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => letI := instFintypeI n; inferInstanceAs (Fintype (I n × Fin 2))

instance instInhabitedI : ∀ n, Inhabited (I n)
  | 0 => inferInstanceAs (Inhabited PUnit)
  | n + 1 => letI := instInhabitedI n; inferInstanceAs (Inhabited (I n × Fin 2))

/-- The numeric rank of an index: the block digit is the *most significant* one, so that
`[[A,0],[0,A]]` really is block diagonal with respect to the induced linear order. -/
def rk : ∀ (n : ℕ), I n → ℕ
  | 0 => fun _ ↦ 0
  | n + 1 => fun x ↦ x.2.val * 2 ^ n + rk n x.1

@[simp] theorem rk_succ (n : ℕ) (x : I (n + 1)) : rk (n + 1) x = x.2.val * 2 ^ n + rk n x.1 := rfl

theorem rk_lt : ∀ (n : ℕ) (x : I n), rk n x < 2 ^ n
  | 0, _ => by simp [rk]
  | n + 1, x => by
      have h1 : rk n x.1 < 2 ^ n := rk_lt n x.1
      have h2 : (x.2 : ℕ) ≤ 1 := Nat.lt_succ_iff.mp x.2.isLt
      have h3 : (x.2 : ℕ) * 2 ^ n ≤ 2 ^ n := by
        calc (x.2 : ℕ) * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ h2
          _ = 2 ^ n := one_mul _
      calc rk (n + 1) x = (x.2 : ℕ) * 2 ^ n + rk n x.1 := rfl
        _ < 2 ^ n + 2 ^ n := Nat.add_lt_add_of_le_of_lt h3 h1
        _ = 2 ^ (n + 1) := by rw [pow_succ, Nat.mul_two]

theorem rk_injective : ∀ (n : ℕ), Function.Injective (rk n)
  | 0 => fun a b _ ↦ by
      cases a; cases b; rfl
  | n + 1 => by
      intro x y h
      rw [rk_succ, rk_succ] at h
      have ha := rk_lt n x.1
      have hb := rk_lt n y.1
      have hc : (x.2 : ℕ) ≤ 1 := Nat.lt_succ_iff.mp x.2.isLt
      have he : (y.2 : ℕ) ≤ 1 := Nat.lt_succ_iff.mp y.2.isLt
      have key : (x.2 : ℕ) = (y.2 : ℕ) ∧ rk n x.1 = rk n y.1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h1 | h1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with h2 | h2 <;>
            rw [h1, h2] at h <;> omega
      exact Prod.ext (rk_injective n key.2) (Fin.ext key.1)

/-- `M_{2^n}(ℚ)` really has `2^n` rows: `#(I n) = 2^n`. -/
theorem card_I : ∀ n : ℕ, Fintype.card (I n) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      have h : Fintype.card (I (n + 1)) = Fintype.card (I n) * Fintype.card (Fin 2) :=
        Fintype.card_prod _ _
      rw [h, card_I n, Fintype.card_fin, pow_succ]

/-- `rk` identifies the index set `I n` with `Fin (2^n)`, as ordered sets. -/
noncomputable def rkEquiv (n : ℕ) : I n ≃ Fin (2 ^ n) :=
  Equiv.ofBijective (fun x ↦ ⟨rk n x, rk_lt n x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ rk_injective n (congrArg Fin.val h), by rw [card_I, Fintype.card_fin]⟩)

@[simp] theorem rkEquiv_val (n : ℕ) (x : I n) : (rkEquiv n x : ℕ) = rk n x := rfl

/-! ## The matrix tower `M_{2^n}(ℚ)` -/

/-- `M_{2^n}(ℚ)`. -/
abbrev Mat (n : ℕ) : Type := Matrix (I n) (I n) ℚ

instance instCountableMat (n : ℕ) : Countable (Mat n) :=
  inferInstanceAs (Countable (I n → I n → ℚ))

/-- The block-diagonal doubling `A ↦ [[A,0],[0,A]]`, `M_{2^n}(ℚ) →+* M_{2^{n+1}}(ℚ)`. -/
def dbl (n : ℕ) : Mat n →+* Mat (n + 1) :=
  (Matrix.blockDiagonalRingHom (I n) (Fin 2) ℚ).comp (RingHom.pi fun _ ↦ RingHom.id (Mat n))

theorem dbl_apply (n : ℕ) (A : Mat n) (x y : I (n + 1)) :
    dbl n A x y = if x.2 = y.2 then A x.1 y.1 else 0 := rfl

theorem dbl_injective (n : ℕ) : Function.Injective (dbl n) := by
  intro A B h
  funext i j
  have h2 := congrFun (congrFun h ((i, 0) : I (n + 1))) ((j, 0) : I (n + 1))
  rw [dbl_apply, dbl_apply] at h2
  simpa using h2

/-- Doubling commutes with transposition: `[[A,0],[0,A]]ᵀ = [[Aᵀ,0],[0,Aᵀ]]`. -/
theorem dbl_transpose (n : ℕ) (A : Mat n) : dbl n Aᵀ = (dbl n A)ᵀ := by
  funext x y
  rw [dbl_apply]
  change _ = dbl n A y x
  rw [dbl_apply]
  by_cases h : x.2 = y.2
  · simp [h, Matrix.transpose_apply]
  · simp [h, Ne.symm h]

/-- The `n → m` structure map of the matrix tower. -/
abbrev matHom (n m : ℕ) (h : n ≤ m) : Mat n →+* Mat m := tower dbl n m h

instance : DirectedSystem Mat (fun i j h ↦ matHom i j h) := towerDirectedSystem dbl

theorem matHom_injective (n m : ℕ) (h : n ≤ m) : Function.Injective (matHom n m h) :=
  tower_injective dbl dbl_injective n m h

/-- Every structure map of the matrix tower commutes with transposition, so transposition
descends to an anti-automorphism of the direct limit. -/
theorem matHom_transpose (n m : ℕ) (h : n ≤ m) (A : Mat n) :
    matHom n m h Aᵀ = (matHom n m h A)ᵀ := by
  induction m, h using Nat.le_induction with
  | base => simp only [matHom, tower_self, RingHom.id_apply]
  | succ m hm ih =>
      simp only [matHom] at ih ⊢
      rw [tower_succ dbl n m hm, RingHom.comp_apply, RingHom.comp_apply, ih, dbl_transpose]

/-! ## The upper-triangular tower `T_{2^n}(ℚ)` -/

/-- `T_{2^n}(ℚ)`, the upper-triangular matrices, as a `Subring` of `M_{2^n}(ℚ)`.  The order on
the index set `I n` is the one induced by `rk`, i.e. `I n ≃ Fin (2^n)` as ordered sets
(`rk_injective`, `rk_lt`). -/
def UT (n : ℕ) : Subalgebra ℚ (Mat n) where
  carrier := {A | ∀ i j, rk n j < rk n i → A i j = 0}
  zero_mem' := by intro i j _; rfl
  one_mem' := by
    intro i j h
    exact Matrix.one_apply_ne (fun hij ↦ absurd (congrArg (rk n) hij) (by omega))
  add_mem' ha hb := by intro i j h; simp [ha i j h, hb i j h]
  algebraMap_mem' c := by
    intro i j h
    have hij : i ≠ j := fun e ↦ absurd (congrArg (rk n) e) (by omega)
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_ne hij]
  mul_mem' {a b} ha hb := by
    intro i j h
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rcases lt_or_ge (rk n t) (rk n i) with ht | ht
    · rw [ha i t ht, zero_mul]
    · rw [hb t j (lt_of_lt_of_le h ht), mul_zero]

theorem mem_UT {n : ℕ} {A : Mat n} : A ∈ UT n ↔ ∀ i j, rk n j < rk n i → A i j = 0 := Iff.rfl

/-- Doubling preserves upper-triangularity. -/
theorem dbl_mem_UT (n : ℕ) (A : Mat n) (hA : A ∈ UT n) : dbl n A ∈ UT (n + 1) := by
  intro x y h
  rw [dbl_apply]
  split
  · rename_i hxy
    by_contra hne
    have hle : rk n x.1 ≤ rk n y.1 := by
      by_contra hlt
      exact hne (hA x.1 y.1 (by omega))
    simp only [rk_succ, hxy] at h
    omega
  · rfl

/-- The doubling map on upper-triangular matrices, `T_{2^n}(ℚ) →+* T_{2^{n+1}}(ℚ)`. -/
def dblUT (n : ℕ) : UT n →+* UT (n + 1) :=
  ((dbl n).comp (UT n).val.toRingHom).codRestrict (UT (n + 1)) fun x ↦ dbl_mem_UT n x.val x.property

theorem dblUT_injective (n : ℕ) : Function.Injective (dblUT n) := by
  intro a b h
  have : dbl n a.val = dbl n b.val := congrArg Subtype.val h
  exact Subtype.ext (dbl_injective n this)

/-- `T_{2^n}(ℚ)` as a type. -/
abbrev Tri (n : ℕ) : Type := UT n

instance instIsArtinianTri (n : ℕ) : IsArtinian ℚ (Tri n) :=
  isArtinian_of_injective ((UT n).val.toLinearMap) Subtype.val_injective

instance instCountableTri (n : ℕ) : Countable (Tri n) :=
  inferInstanceAs (Countable {A : Mat n // A ∈ UT n})

instance instNontrivialTri (n : ℕ) : Nontrivial (Tri n) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩

/-- The `n → m` structure map of the upper-triangular tower. -/
abbrev triHom (n m : ℕ) (h : n ≤ m) : Tri n →+* Tri m := tower dblUT n m h

instance : DirectedSystem Tri (fun i j h ↦ triHom i j h) := towerDirectedSystem dblUT

theorem triHom_injective (n m : ℕ) (h : n ≤ m) : Function.Injective (triHom n m h) :=
  tower_injective dblUT dblUT_injective n m h

end BlockDoubling
end DartLean
