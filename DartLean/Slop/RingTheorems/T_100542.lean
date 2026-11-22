module

public import DartLean.Slop.FPF.SemiperfectFPFSimpleInjective

@[expose] public section

universe u

namespace DartLean

/-! # `T_100542` — semiperfect + FPF + simple-injective + essential socle ⟹ self-injective

**Citation** (`T_100542/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory: Faithful Modules
and Generators of Mod-R*, LMS Lecture Note Series 88, CUP (1984), Theorem 2.11 (= S. S. Page,
*Semiperfect FPF rings*, Proc. AMS 89 (1983) 395–401, Theorem 2.1) and Theorem 2.1A; the
assembly is our own.

**Proof** (`SPFPF.P_80_left_of_P_25_of_P_79_of_P_107_of_P_101`, left-handed).  Take an injective
hull `ι : R ↪ E` and suppose some `u ∈ E` is not in `ι R`.
* Page's theorem: `ι R + R u = R d` with `x ↦ x d` injective; `ι 1 = c d`, so `x ↦ x c` is
  injective on `R` and `c` has no left inverse (else `d ∈ ι R`).
* `R` has finite uniform dimension (Faith–Page 2.1A: each `R εᵢ` is uniform), so the socle `S` is
  a finite sum of simple left ideals; the inverse `S c → S` of `s ↦ s c` therefore extends by
  simple-injectivity (`SPFPF.exists_mul_of_le_finset_sup`): `S (1 - c a) = 0`.
* `S` is essential, so `1 - c a ∈ J(R)` (`SPFPF.mem_jacobson_of_mul_eq_zero`: otherwise
  `(1 - c a) R` contains a nonzero idempotent `e` and `S ∩ R e = 0`), and since `R / J` is
  Artinian, hence Dedekind-finite, `a c` is a unit — so `c` has a left inverse after all.
-/

variable {R : Type u} [Ring R]

/-- **T_100542, mirror** (side codes `0 ∧ 2 ∧ 2 ∧ 2 ⟹ 2`): *semiperfect ∧ left FPF ∧ left
simple-injective ∧ essential left socle ⟹ left self-injective*. -/
theorem T_100542_left :
    P_25 R ∧ P_79.{u}.left R ∧ P_107.left R ∧ P_101.left R → P_80.left R :=
  fun ⟨h25, h79, h107, h101⟩ => SPFPF.P_80_left_of_P_25_of_P_79_of_P_107_of_P_101 h25 h79 h107 h101

/-- **T_100542** (side codes `0 ∧ 3 ∧ 3 ∧ 3 ⟹ 3`): *semiperfect ∧ right FPF ∧ right
simple-injective ∧ essential right socle ⟹ right self-injective*. -/
@[dart_ring_theorem]
theorem T_100542 :
    P_25 R ∧ P_79.{u}.right R ∧ P_107.right R ∧ P_101.right R → P_80.right R :=
  fun ⟨h25, h79, h107, h101⟩ =>
    SPFPF.P_80_left_of_P_25_of_P_79_of_P_107_of_P_101 (R := Rᵐᵒᵖ) (P_25.symmetric h25) h79 h107
      h101

end DartLean
