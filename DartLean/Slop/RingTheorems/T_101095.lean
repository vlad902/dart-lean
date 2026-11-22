module

public import DartLean.Slop.Injectivity.FIPrimeSDI
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_9.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101095` — prime ∧ right nonsingular ∧ right FI-injective ⟹ subdirectly irreducible

**Citation.** None: this is the project's own argument.  A search of DaRT's publications and the held
papers found no statement of it.  The one deep ingredient is Goodearl, *Von Neumann Regular Rings*,
Theorem 12.23 (a prime regular self-injective ring has a least nonzero two-sided ideal), used through
`GoodearlPrimitive.exists_mem_twoSided`.

**Proof** (left-handed form `T_101095_left`, in `DartLean/Slop/Injectivity/FIPrimeSDI.lean`).
1. *Graph trick.* For an idempotent `g` and a left ideal `K` with `K ∩ R g = 0`, every left-linear
   `ψ : K → R g` is right multiplication: apply FI-injectivity to the projection
   `Γ ⊕ R g → R g` (`Γ` the graph of `ψ`, image `R g` cyclic).
2. If `R` is left uniform, left nonsingularity makes `l(a) = 0` for `a ≠ 0`, and FI on `R a → R`,
   `r a ↦ r`, gives `a c = 1`; so every nonzero ideal is `R`.  Otherwise FI on `C ⊕ R b → R b`
   (`C` a complement of `R b`) gives an idempotent `p ≠ 0, 1` (`c² − c` is killed by an essential
   left ideal).
3. Primeness gives `0 ≠ x ∈ (1 − p) R p`.  With a complement `K` of `l(x) ∩ R(1 − p)` inside
   `R(1 − p)`, the graph trick inverts `K → K x` and yields an idempotent `f = x z ≠ 0` in
   `(1 − p) R (1 − p)` with `x p = x`; so `R f ↪ R p`, and the graph trick through `R p` makes `R f`
   quasi-injective.
4. The corner `S = f R f` is then prime, von Neumann regular (Faith–Utumi, elementwise) and left
   self-injective (Baer's criterion; primeness makes the spread-out map `R·K' → R f` well defined),
   so it has `0 ≠ s₀` in every nonzero ideal (Goodearl 12.23).  Every nonzero ideal `I` of `R`
   meets `S` in a nonzero ideal (`f r y r' f ≠ 0` by primeness), so `s₀ ∈ I`.

**Hypotheses.** `[Nontrivial R]` is added (DaRT assumes nontrivial rings; the zero ring is prime,
nonsingular and FI-injective but not subdirectly irreducible).  Nothing else. -/

variable {R : Type u} [Ring R]

/-- Left-handed form of **T_101095**: a nontrivial prime, left nonsingular, left FI-injective ring is
subdirectly irreducible. -/
theorem T_101095_left [Nontrivial R] (hprime : P_9 R) (hns : P_73.left R) (hfi : P_108.left R) :
    P_178 R :=
  FIPrimeSDI.P_178_of_prime_of_nonsingular_of_FI hprime hns hfi

/-- **`T_101095`**: `PROP_000009 ∧ PROP_000073 (right) ∧ PROP_000108 (right) ⟹
PROP_000178`. -/
@[dart_ring_theorem]
theorem T_101095 [Nontrivial R] : P_9 R ∧ P_73.right R ∧ P_108.right R → P_178 R :=
  fun ⟨hprime, hns, hfi⟩ =>
    P_178.well_defined (RingEquiv.opOp R).symm
      (P_178.symmetric (T_101095_left (P_9.symmetric hprime) hns hfi))

end DartLean
