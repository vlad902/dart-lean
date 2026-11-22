module

public import DartLean.Slop.RingTheorems.T_101165.FISimpleSelfInjective
public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_80.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101165` — simple ∧ FI-injective (left) ⟹ self-injective (left)

**Citation.** None: this is the project's own argument.  No statement of it is known.  The one textbook ingredient is Anderson–Fuller, *Rings and
Categories of Modules*, Prop. 16.13 (a module that is `Nᵢ`-injective for finitely many `Nᵢ` is
`⊕ Nᵢ`-injective), reproved as `FISimpleSI.relInj_prod`.

**Proof** (left-handed; `DartLean/Slop/RingTheorems/T_101165/FISimpleSelfInjective.lean`, on top of
`DartLean/Slop/Injectivity/FIPrimeSDI.lean`).  A simple ring is prime and left nonsingular.
1. If `R` is left uniform, every `a ≠ 0` has a right inverse (FI on `R a → R`), so `R` is a division
   ring and Baer's criterion is trivial.
2. Otherwise left FI-injectivity gives a nontrivial idempotent `p`, then (primeness) a nonzero
   idempotent `f` with `R f ↪ R p` split, and `R f` is quasi-injective (graph trick through `R p`).
3. Simplicity makes `f` full: `1 = ∑ aᵢ f bᵢ`.  Then `r ↦ (r aᵢ f)ᵢ` embeds `R` into `(R f)ⁿ`;
   `R f` is `(R f)ⁿ`-injective (Anderson–Fuller 16.13), hence `R`-injective, and Baer's criterion
   for `R` follows coordinatewise from `g(y) = ∑ g(y) aᵢ f bᵢ`.

Only "image cyclic" instances of FI-injectivity are used.  Simplicity cannot be weakened to
primeness (`ℚ·1 +` finite-rank operators is prime, FI-injective, not self-injective).

**Hypotheses.** None beyond DaRT's (`IsSimpleRing` already implies `Nontrivial`). -/

variable {R : Type u} [Ring R]

/-- **`T_101165`**: `PROP_000003 ∧ PROP_000108 (left) ⟹ PROP_000080 (left)`. -/
@[dart_ring_theorem]
theorem T_101165 : P_3 R ∧ P_108.left R → P_80.left R := fun ⟨hs, hfi⟩ =>
  haveI : IsSimpleRing R := hs
  FISimpleSI.injective_of_isSimpleRing hfi

/-- Mirror of **T_101165**: `PROP_000003 ∧ PROP_000108 (right) ⟹ PROP_000080 (right)`. -/
theorem T_101165_right : P_3 R ∧ P_108.right R → P_80.right R := fun ⟨hs, hfi⟩ =>
  T_101165 ⟨P_3.symmetric hs, hfi⟩

end DartLean
