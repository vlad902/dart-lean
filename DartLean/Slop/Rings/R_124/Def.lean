module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Group.UniqueProds.VectorSpace
public import DartLean.Attributes
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

namespace DartLean

/-! # `RING_000124` — Cohn's Schreier domain that isn't GCD

DART: *let `S` be the semigroup of positive pairs of rationals under addition, along with
`(0,0)`, and `k` a field (for concreteness we suppose the field of two elements, but any field
works).  The semigroup algebra `R = k[S]` is the required ring.*

**The monoid is the strict quadrant with the origin adjoined**, not the closed quadrant.  DART's
source is P. M. Cohn, *Bezout rings and their subrings*, Proc. Cambridge Philos. Soc. **64**
(1968) 251–264, the example just after Theorem 2.4 (p. 256).  There Cohn writes `G` for the
semigroup of *all* pairs of non-negative rationals — and explicitly says `F[G]` **is** an
HCF-ring, hence GCD — and then builds `Γ = ⋃ₙ Γₙ`, `Γₙ = {(α, β) : β/n ≤ α ≤ βn}`, noting
"`Γ` consists of all pairs of positive rationals together with `(0,0)`, and so, e.g. `(1,2)`
and `(2,1)` have no HCF in `F[Γ]`".  So the ring DART wants is `k[Γ]` with

`Γ = {(0,0)} ∪ {(p,q) : p > 0 ∧ q > 0}`,

which *is* closed under addition (a sum of two strictly positive pairs is strictly positive, and
`(0,0)` is the identity).  Taking the closed quadrant instead would give a GCD domain and so
contradict DART's `PROP_000123 = false`.

`(1,2)` and `(2,1)` are the witnesses to the failure of GCD: their common divisors in `Γ` are
`(0,0)` together with every `(a,b)` with `0 < a < 1` and `0 < b < 1`, a family with no greatest
element under divisibility.

Only the "is a domain" half is formalized here; that already gives DART's four recorded subsets
`Zero divisors = {0}`, `Nilpotents = {0}`, `Idempotents = {0,1}` (the singular-ideal and socle
subsets are not stated, following `R_158`).  `PROP_000126` (Schreier) and `¬PROP_000123` (GCD)
are Cohn's actual theorems and are not formalized. -/

/-- Cohn's monoid `Γ = {(0,0)} ∪ {(p,q) : p > 0, q > 0} ⊆ ℚ × ℚ`. -/
def CohnMonoid : AddSubmonoid (ℚ × ℚ) where
  carrier := {p | (p.1 = 0 ∧ p.2 = 0) ∨ (0 < p.1 ∧ 0 < p.2)}
  zero_mem' := Or.inl ⟨rfl, rfl⟩
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hp hq ⊢
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨by rw [h1, h3, add_zero], by rw [h2, h4, add_zero]⟩
    · exact Or.inr ⟨by rw [h1, zero_add]; exact h3, by rw [h2, zero_add]; exact h4⟩
    · exact Or.inr ⟨by rw [h3, add_zero]; exact h1, by rw [h4, add_zero]; exact h2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

theorem mem_CohnMonoid {p : ℚ × ℚ} :
    p ∈ CohnMonoid ↔ (p.1 = 0 ∧ p.2 = 0) ∨ (0 < p.1 ∧ 0 < p.2) := Iff.rfl

/-- `(1,2) ∈ Γ`, one of Cohn's two witnesses to the failure of GCD. -/
theorem one_two_mem_CohnMonoid : ((1 : ℚ), (2 : ℚ)) ∈ CohnMonoid :=
  Or.inr ⟨by norm_num, by norm_num⟩

/-- `(2,1) ∈ Γ`, the other witness. -/
theorem two_one_mem_CohnMonoid : ((2 : ℚ), (1 : ℚ)) ∈ CohnMonoid :=
  Or.inr ⟨by norm_num, by norm_num⟩

/-- `Γ` inherits `UniqueSums` from `ℚ × ℚ`, which is a `ℚ`-vector space. -/
instance : UniqueSums CohnMonoid :=
  UniqueSums.of_injective_addHom
    (AddMonoidHom.toAddHom CohnMonoid.subtype) (fun _ _ h => Subtype.ext h) inferInstance

/-- `RING_000124`: Cohn's semigroup algebra `F₂[Γ]`. -/
@[implicit_reducible]
def R_124 := AddMonoidAlgebra (ZMod 2) CohnMonoid

noncomputable instance : CommRing R_124 :=
  inferInstanceAs (CommRing (AddMonoidAlgebra (ZMod 2) CohnMonoid))

instance : Nontrivial R_124 :=
  inferInstanceAs (Nontrivial (AddMonoidAlgebra (ZMod 2) CohnMonoid))

instance : IsDomain R_124 :=
  inferInstanceAs (IsDomain (AddMonoidAlgebra (ZMod 2) CohnMonoid))

attribute [dart_ring] R_124

end DartLean
