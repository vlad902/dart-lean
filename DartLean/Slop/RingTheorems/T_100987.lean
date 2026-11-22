module

public import DartLean.Slop.RingTheorems.T_100987.PIRCSDualHelpers
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100987` — left PIR ∧ left CS ∧ left Artinian ⟹ left dual

**Proof** (this project's own).
Let `R` be left Artinian, a left principal ideal ring and left CS.  By Köthe–Asano (one-sided,
`PIRSerial`) `R` is left serial with complete orthogonal local idempotents `c₁, …, cₙ`, every
`R cᵢ` is uniserial, and the block condition holds: two local idempotents `e, f` have `e R f = 0`
or `R e ≅ R f`.  It suffices to separate: for a left ideal `B` and `b ∉ B`, find `c` with
`B c = 0 ≠ b c`.  Take `N ⊇ B` maximal with `b ∉ N`; `m = (N : b)` is a maximal left ideal; pick
`cᵢ ∉ m`.
1. *`cᵢ` has an isomorphic partner `c_k`, `k ≠ i`.*  Then `R cᵢ` is an injective left module
   (`PIRCSDual.rInj_one_of_partner`): a map `g : X → R e` from `X ⊆ R f` (`e ⊥ f`, `f` local) is
   right multiplication, because the graph `{x + g x}` is essential in a summand `R δ`, `·f` is
   injective on `R δ`, `δ` is local with `R δ ≅ R f`, and an injective endomorphism of the
   Artinian `R f` is onto (`exists_mul_of_orth`); maps out of `R cᵢ` itself are first moved to
   `R c_k`; the pieces glue along `R = ⊕ R c_j`.  The socle of `R cᵢ` contains `0 ≠ c₀` with
   `m c₀ = 0` (`exists_socle_elt`), and `n + s b ↦ s c₀` extends from `N + R b` to `R`.
2. *No partner.*  Then `cᵢ =: e` is central, `1 - e ∈ N`, and the chain of left ideals below
   `R e` is finite; `P = R w ↦ ann_{Re}(w)` is injective on it (`R e / ann(w) ≅ R w`, lengths),
   hence onto, so `N ∩ R e = ann_{Re}(w)` for some `w`, and `c = w` works.

Each hypothesis is needed: `ℤ` (left PIR, uniform hence CS, not Artinian, not dual) and
`M₂(k[x;σ]/(x²))` (left PIR, Artinian, not CS, not dual).
-/

variable {R : Type u} [Ring R]

/-- **T_100987** (matching `T_100987/LOG.yaml`, side codes `2:66 ∧ 2:110 ∧ 2:63 ⟹ 2:91`): *a left
Artinian left principal ideal ring that is left CS is left dual.* -/
@[dart_ring_theorem]
theorem T_100987 : P_66.left R ∧ P_110.left R ∧ P_63.left R → P_91.left R := by
  rintro ⟨h66, h110, h63⟩
  change IsPrincipalIdealRing R at h66
  change IsArtinianRing R at h63
  exact PIRCSDual.P_91_left h110

/-- **T_100987, mirror** (`3:66 ∧ 3:110 ∧ 3:63 ⟹ 3:91`). -/
theorem T_100987_mirror : P_66.right R ∧ P_110.right R ∧ P_63.right R → P_91.right R :=
  T_100987 (R := Rᵐᵒᵖ)

end DartLean
