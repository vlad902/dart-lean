module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Rat.Encodable
public import DartLean.Attributes
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

namespace DartLean

/-! # DART `RING_000103`: Hochster's connected, nondomain, locally-domain ring

DART's description: let `L` be the commutative semigroup with underlying set `ℚ × ℕ^{>0}`, where

  `(x, m) · (y, n) = (x, m)` when `x < y`,  and  `(x, m) · (y, n) = (x, m + n)` when `x = y`.

Adjoin a neutral element to get the monoid `M`, and the ring is `R = ℚ[M]`.

The reference is DART `CITE_000233`: F. Rohrer, *Irreducibility and integrity of schemes*,
Expositiones Mathematicae (2015), Item 1.11 p. 5.

### Reading the multiplication

DART only spells out the cases `x < y` and `x = y`; the remaining case `y < x` is forced by the
commutativity DART asserts, giving `(y, n)`.  So the product is

  `(x, m) · (y, n) = (min x y, sum of the lengths of the factors achieving that min)`.

That description makes associativity transparent: any product `p₁ ⋯ p_k` equals
`(w, Σ {mᵢ | xᵢ = w})` with `w = min xᵢ`, and both bracketings compute it.  This is proved below
from the two projection formulas `mul_val` (`= min`) and `mul_len`.

`L` is *not* cancellative — `(0,1)·(1,1) = (0,1) = (0,1)·(1,2)` — which is exactly why `ℚ[M]` is
not a domain; see `R_103_not_isDomain` for explicit zero divisors.

### Encoding

`L_103` is a structure rather than a type synonym for `ℚ × ℕ+`, so `Prod`'s own componentwise
`Mul` cannot be picked up by accident.  `M_103 = WithOne L_103` adjoins the neutral element
(`WithOne.commMonoid` upgrades the `CommSemigroup` to a `CommMonoid`), and
`R_103 = MonoidAlgebra ℚ M_103`.

DART's recorded facts for this ring that are **not** formalized here: Krull dimension `∞`, and
the subset "Units = `ℚ`" .  The other recorded subsets are derived by
DART's own logic engine from properties (semiprimitive, reduced, strongly connected, …). -/

/-- The underlying set `ℚ × ℕ^{>0}` of Hochster's semigroup `L`. -/
structure L_103 where
  /-- the `ℚ` coordinate -/
  val : ℚ
  /-- the `ℕ^{>0}` coordinate -/
  len : ℕ+

namespace L_103

@[ext] theorem ext' {p q : L_103} (hv : p.val = q.val) (hl : p.len = q.len) : p = q := by
  cases p; cases q; simp_all

/-- The semigroup law: the smaller `ℚ`-coordinate wins, keeping its own length; on a tie the
lengths add. -/
instance : Mul L_103 where
  mul p q := if p.val < q.val then p else if q.val < p.val then q else ⟨p.val, p.len + q.len⟩

theorem mul_def (p q : L_103) :
    p * q = if p.val < q.val then p else if q.val < p.val then q else ⟨p.val, p.len + q.len⟩ :=
  rfl

@[simp] theorem mul_val (p q : L_103) : (p * q).val = min p.val q.val := by
  rw [mul_def]
  split_ifs with h1 h2
  · exact (min_eq_left h1.le).symm
  · exact (min_eq_right h2.le).symm
  · have h : p.val = q.val := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    simp [h]

theorem mul_len (p q : L_103) :
    (p * q).len =
      if p.val < q.val then p.len else if q.val < p.val then q.len else p.len + q.len := by
  rw [mul_def]; split_ifs <;> rfl

instance : CommSemigroup L_103 where
  mul_comm p q := by
    rw [mul_def, mul_def]
    rcases lt_trichotomy p.val q.val with h | h | h
    · simp [h, asymm h]
    · simp [h, add_comm]
    · simp [h, asymm h]
  mul_assoc p q r := by
    ext
    · simp [min_assoc]
    · rcases lt_trichotomy p.val q.val with h1 | h1 | h1 <;>
      rcases lt_trichotomy q.val r.val with h2 | h2 | h2 <;>
      rcases lt_trichotomy p.val r.val with h3 | h3 | h3 <;>
        first
          | (exfalso; linarith)
          | simp [mul_len, mul_val, h1, h2, h3, add_assoc, le_of_lt, asymm]

end L_103

/-- The monoid `M`: `L` with a neutral element adjoined. -/
abbrev M_103 := WithOne L_103

/-- DART `RING_000103`, `R = ℚ[M]`. -/
@[implicit_reducible]
noncomputable def R_103 := MonoidAlgebra ℚ M_103

noncomputable instance : CommRing R_103 := by unfold R_103; infer_instance

instance : Nontrivial R_103 := by unfold R_103; infer_instance

/-! ### `R_103` is not a domain

`L` is not cancellative: with `a = (0, 1)` and `b = (1, 1)` one has `b · a = a` because `0 < 1`,
while `b ≠ 1` in `M`.  Hence `([b] − [1]) · [a] = [b·a] − [a] = 0` with both factors nonzero. -/

/-- `a = (0, 1) ∈ L`. -/
def a_103 : L_103 := ⟨0, 1⟩

/-- `b = (1, 1) ∈ L`. -/
def b_103 : L_103 := ⟨1, 1⟩

theorem b_mul_a_103 : b_103 * a_103 = a_103 := by
  rw [L_103.mul_def]
  norm_num [a_103, b_103]

theorem R_103_not_isDomain : ¬ IsDomain R_103 := by
  intro h
  have hd : IsDomain (MonoidAlgebra ℚ M_103) := h
  have hbne : ((b_103 : M_103)) ≠ (1 : M_103) := WithOne.coe_ne_one
  set u : MonoidAlgebra ℚ M_103 :=
    MonoidAlgebra.single (b_103 : M_103) 1 - MonoidAlgebra.single (1 : M_103) 1 with hu
  set v : MonoidAlgebra ℚ M_103 := MonoidAlgebra.single (a_103 : M_103) 1 with hv
  have huv : u * v = 0 := by
    rw [hu, hv, sub_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      one_mul, one_mul,
      show ((b_103 : M_103) * (a_103 : M_103)) = ((b_103 * a_103 : L_103) : M_103) from rfl,
      b_mul_a_103]
    simp
  have hu0 : u ≠ 0 := by
    rw [hu, sub_ne_zero]
    intro hc
    exact hbne (MonoidAlgebra.single_left_injective (r := (1 : ℚ)) one_ne_zero hc)
  have hv0 : v ≠ 0 := by
    rw [hv]
    exact MonoidAlgebra.single_ne_zero.mpr one_ne_zero
  rcases eq_zero_or_eq_zero_of_mul_eq_zero huv with h0 | h0
  · exact hu0 h0
  · exact hv0 h0

/-! ### Countability

DART records cardinality `ℵ₀`: `L ≃ ℚ × ℕ⁺` is countable, hence so are `M = L ∪ {1}` and
`ℚ[M] = M →₀ ℚ`; and `R` contains the countably many `[1]·n` for `n : ℕ`, so it is infinite. -/

instance : Countable L_103 :=
  Function.Injective.countable (f := fun p : L_103 ↦ (p.val, p.len))
    (fun p q h ↦ by cases p; cases q; simp_all)

instance : Countable M_103 := inferInstanceAs (Countable (Option L_103))

theorem countable_monoidAlgebra_103 : Countable (MonoidAlgebra ℚ M_103) :=
  Function.Injective.countable (f := fun x : MonoidAlgebra ℚ M_103 ↦ x.coeff)
    (fun a b h ↦ by cases a; cases b; simp_all)

instance : Countable R_103 := countable_monoidAlgebra_103

theorem infinite_monoidAlgebra_103 : Infinite (MonoidAlgebra ℚ M_103) :=
  Infinite.of_injective (fun n : ℕ ↦ MonoidAlgebra.single (1 : M_103) (n : ℚ))
    (fun c d h ↦ by
      have h' : (c : ℚ) = (d : ℚ) := MonoidAlgebra.single_right_injective h
      exact_mod_cast h')

instance : Infinite R_103 := infinite_monoidAlgebra_103

/-! ### Units

DART records `SUBSET_000002` ("Units") for this ring as `ℚ` (directly input, `CITE_000592`),
i.e. exactly the nonzero scalar multiples of `[1]`.  The easy inclusion `⊇` is proved; the
inclusion `⊆` — that no `c[1] + g` with `0 ≠ g ∈ ℚ[L]` is invertible — is proved separately in `Subsets.lean` and `Units.lean`. -/

theorem isUnit_single_one {c : ℚ} (hc : c ≠ 0) :
    IsUnit (MonoidAlgebra.single (1 : M_103) c) := by
  refine IsUnit.of_mul_eq_one (MonoidAlgebra.single (1 : M_103) c⁻¹) ?_
  rw [MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel₀ hc]
  exact MonoidAlgebra.one_def.symm

attribute [dart_ring] R_103

end DartLean
