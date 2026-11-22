module

public import DartLean.Slop.FPF.FPFExchangeBezoutHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101133` — semiprime ∧ exchange ∧ right FPF ⟹ right Bezout

**Proof** (`DartLean/Slop/FPF/FPFExchangeBezoutHelpers.lean`, left-handed, `B` semiprime, exchange,
left FPF, `Q = Qˡ_max(B)`), on the Pierce stalks `S = Q / I_𝔪` with `A ⊆ S` the image of `B`:

1. `S` is semisimple (Burgess 1984, Thm 1.3, `FPFSemiprimeOre.isSemisimpleRing_stalk`), so `A` is
   orthogonally finite; `A` is exchange (a quotient of `B`), hence semipotent, so `1 = ∑ εᵢ` with
   local idempotents.
2. *q-form* (Burgess, Lemma 1.1): a nonzero left ideal `A a + A b` has `∑ nₖ pₖ = 1`, `nₖ` in it,
   `pₖ ∈ S`, `a pₖ, b pₖ ∈ A` (`FPFExchBez.qf_stalk`: `N = (B a + B b) + B(1 - g)` is faithful,
   hence a generator, and maps `N → B` are right multiplications by `Q`).
3. Multiplying a q-form by a local idempotent `e` gives `e` as a sum in the local ring `eAe`, so one
   term is a unit.  Hence any two local idempotents are isomorphic, `V = eAe` is a domain, and
   (with Dedekind finiteness of `eSe`) a left chain ring.  So `A ≅ Mₘ(V)` (`matrixEquiv`) is left
   Bezout (Warfield, `IsBezout.matrix`).
4. Glue over the Boolean spectrum of central idempotents (`FPFExchBez.isBezout`): a generator `t`
   of `I_𝔪` lifts to `t ∈ I` with `aᵢ ζ = dᵢ t ζ` on a clopen `ζ ∋ 𝔪`, and the local generators
   patch along a finite clopen partition.

Dropping semiprime is false
(table ring RING_25).  Built on W. D. Burgess, *On nonsingular
right FPF rings*, Comm. Algebra 12 (14) (1984) 1729–1750 (Lemma 1.1, Thm 1.3).  The proof
is this project's own;
the semiperfect case is classical (Faith–Page).
-/

variable {R : Type u} [Ring R]

/-- **T_101133** (mirror): semiprime ∧ exchange ∧ left FPF ⟹ left Bezout. -/
theorem T_101133_left : P_11 R ∧ P_47 R ∧ P_79.{u}.left R → P_67.left R :=
  fun ⟨h11, h47, h79⟩ => FPFExchBez.isBezout h11 h47 h79

/-- **T_101133**: semiprime ∧ exchange ∧ right FPF ⟹ right Bezout. -/
@[dart_ring_theorem]
theorem T_101133 : P_11 R ∧ P_47 R ∧ P_79.{u}.right R → P_67.right R :=
  fun ⟨h11, h47, h79⟩ => FPFExchBez.isBezout (B := Rᵐᵒᵖ)
    ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11)
    ((SymmetricRingProperty.symmetric_iff' R P_47).mp h47) h79

end DartLean
