module

public import DartLean.Slop.RingTheorems.T_100794.FPFSelfInjectiveHelpers
public import DartLean.Slop.RingProperties.P_79.Meta
public import DartLean.Slop.RingProperties.P_80.Meta
public import DartLean.RingProperties.P_42.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100794` — right FPF ∧ right self-injective ⟹ stably finite

**Proof** (own work; the Lean proof is a ring-theoretic simplification).  Left-handed, `x y = 1`,
`e = 1 - y x`, "singular" = essential left annihilator.  Two cases
(`FPFSelfInj.mul_eq_one_comm`):

1. *`R e` contains a uniform left ideal `V`* (`FPFSelfInj.no_uniform`).  Its hull
   `R g` (`g` idempotent) is uniform, so every element of `g R g` is singular or right invertible in
   `g R g`.  Right multiplication by `e` is injective on `R g`, giving `uⱼ ∈ g R`, `vⱼ ∈ R g` with
   `uⱼ vⱼ' = δ g`.  For `C` a complement of `l(R g R) ⊕ R g`, the left ideal `K = C (1 - g)` is
   core-free, so FPF gives `1 = ∑ᵢ₌₁ⁿ sᵢ zᵢ` with `K zᵢ = 0`; each `(1 - g) zᵢ v` (`v ∈ R g`) is
   singular, so `(uⱼ sᵢ g)` and `(g zᵢ vⱼ)` multiply to the `(n+1) × (n+1)` identity over the
   division ring `g R g / (singular)`: impossible.
2. *No uniform left ideal in `R e`* (`FPFSelfInj.mul_eq_one_comm_of_no_uniform`, via the
   spreading criterion `FPFSelfInj.eq_zero_of_spread`). With `eᵢ = yⁱ e xⁱ` and `E' = (⨁ᵢ R eᵢ₊₁) ⊕
   C₁` essential, every `0 ≠ z ∈ R e` has `z c ∉ E'` for a "spreading" `c` (self-injectivity extends
   `x^(k+1)` on an independent family `Z_k ≤ R z`). Then the faithful `R ⧸ E' ⊕ R ⧸ C` (`C` a
   complement of `l(R e R)`) is a generator, which makes `e` singular, so `e = 0`.

`Mₙ(R)` is left FPF (`MP_2_P_79`) and left self-injective (`MP_2_P_80`), hence Dedekind finite.

Literature: asserted without proof in Faith–Page, *FPF Ring Theory*, LMS LN 88 (1984), Open
Questions 1(a) gloss ("right self-injective right FPF rings are right thin"), and in Faith,
*Injective Modules and Injective Quotient Rings*, LNPAM 72 (1982), Problems §4; the printed proofs
(FP 5.11A–C) need two-sided injectivity, assume DF, or assume CFPF.  Searched Page 1978/1983,
Herbera–Menal 1989, Herbera 1991: no one-sided proof, so `citation: []`.
-/

variable {R : Type u} [Ring R]

/-- Left-handed form: left FPF ∧ left self-injective ⟹ stably finite. -/
theorem T_100794_left : P_79.left R ∧ P_80.left R → P_42 R := by
  rintro ⟨hfpf, hinj⟩
  exact FPFDefect.isStablyFiniteRing_of_matrix fun n hn =>
    ⟨fun h => FPFSelfInj.mul_eq_one_comm (MP_2_P_79 n hn hfpf) (MP_2_P_80 n hn hinj) h⟩

/-- **T_100794** (matching `T_100794/LOG.yaml`, side codes `3:79 ∧ 3:80 ⟹ 0:42`): a right FPF right
self-injective ring is stably finite. -/
@[dart_ring_theorem]
theorem T_100794 : P_79.right R ∧ P_80.right R → P_42 R := fun h =>
  (SymmetricRingProperty.symmetric_iff R P_42).mpr (T_100794_left (R := Rᵐᵒᵖ) h)

end DartLean
