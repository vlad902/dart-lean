module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.Regular.GoodearlPrimitive
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.Injectivity.DirectlyIrreduciblePrime

@[expose] public section

universe u

namespace DartLean

/-! # `T_100170` — regular, right self-injective, directly irreducible ⟹ prime and right primitive

**Citation** (`T_100170/CITE.yaml`): C. Faith, *Rings and Things and a Fine Array of Twentieth
Century Associative Algebra*, AMS Math. Surveys and Monographs 65 (1999), Theorem 4.11(4), p. 98,
attributed there to K. R. Goodearl, *Prime ideals in regular self-injective rings*, Canad. J.
Math. **25** (1973) 829–839 (Proposition 3: prime ⟺ indecomposable; Corollary 16: prime ⟺
primitive, for a regular right self-injective ring).

**Proof.**
* *Prime*: `prime_of_directlyIrreducible` (`DartLean/Slop/Injectivity/DirectlyIrreduciblePrime.lean`) on
  `Rᵐᵒᵖ`, which is regular, left CS (being left self-injective) and left nonsingular.
* *Right primitive*: `GoodearlPrimitive.P_74_left_of_prime` on `Rᵐᵒᵖ`
  (`DartLean/Slop/Regular/GoodearlPrimitive.lean`), a self-contained proof of Goodearl's Corollary 16
  via a cardinal descent replacing his Theorem 8 (well-ordered ideals): some nonzero element lies
  in every nonzero two-sided ideal, which yields a maximal left ideal with zero core.

**Hypotheses.** `[Nontrivial R]` is added (DaRT assumes nontrivial rings; the zero ring is
regular, self-injective and directly irreducible but has no simple module).

**Generalization.** `T_100170_of_prime` drops direct irreducibility for primeness itself:
`PROP_000009 ∧ PROP_000014 ∧ PROP_000080 (right) ⟹ PROP_000074 (right)` — exactly Goodearl's
Corollary 16.  It gets no separate `LOG` row: since prime ⟹ directly irreducible and DaRT already
derives prime from the entry's hypotheses, the two rows have the same content. -/

variable {R : Type u} [Ring R]

/-- **Goodearl 1973, Corollary 16** (right-handed): a prime, von Neumann regular, right
self-injective ring is right primitive. -/
theorem T_100170_of_prime [Nontrivial R] (hprime : P_9 R) (hreg : P_14 R) (hinj : P_80.right R) :
    P_74.right R :=
  GoodearlPrimitive.P_74_left_of_prime (P_14.symmetric hreg) hinj (P_9.symmetric hprime)

/-- **`T_100170`**: `PROP_000014 ∧ PROP_000080 (right) ∧ PROP_000038 ⟹ PROP_000009 ∧
PROP_000074 (right)`. -/
@[dart_ring_theorem]
theorem T_100170 [Nontrivial R] :
    P_14 R ∧ P_80.right R ∧ P_38 R → P_9 R ∧ P_74.right R :=
  fun ⟨hreg, hinj, hirr⟩ => by
  have hregop : IsVonNeumannRegular Rᵐᵒᵖ := P_14.symmetric hreg
  have hprimeop : P_9 Rᵐᵒᵖ := fun a b hab =>
    prime_of_directlyIrreducible (isCSRing_of_injective hinj)
      (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hregop)
      (isSemiprime_of_isVonNeumannRegular hregop) (P_38.symmetric hirr) hab
  have hprime : P_9 R := P_9.well_defined (RingEquiv.opOp R).symm (P_9.symmetric hprimeop)
  exact ⟨hprime, T_100170_of_prime hprime hreg hinj⟩

end DartLean
