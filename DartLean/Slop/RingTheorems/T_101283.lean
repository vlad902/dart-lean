module

public import DartLean.Slop.FPF.FPFBoundedIndex
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingTheorems.T_100188.PISemiprimeNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # `T_101283` — NI ∧ semiprime ∧ left FPF ⟹ reduced

**Citation.**  No published source is known for the rule.  Its two inputs are classical: bounded index of semiprime FPF rings (Faith–Page Theorem 3.5 with
Corollary 3.11E/3.14A) and Klein's lemma (L. H. Rowen, *Ring Theory* I, Prop. 2.6.26(i); the
bounded-index form of Levitzki's lemma, Herstein, *Noncommutative Rings*, Lemma 1.1).

**Proof.**
1. A semiprime left FPF ring `R` has bounded index: one `n` with `a ^ n = 0` for every nilpotent
   `a` (`FPFBoundedIndex.exists_pow_eq_zero`: `Qˡ_max(R)` is a sum of `n` orthogonal abelian
   idempotents, so each Pierce stalk of it has length `≤ n`).
2. `R` is NI, so the nilpotent elements form a left ideal `N`, nil of bounded index `n`.
3. Klein's lemma (`P_11.eq_zero_of_forall_pow_eq_zero`): in a semiprime ring such a left ideal is
   `0`.  So `R` is reduced.

`T_101283_right` is the mirror (right FPF). -/

variable {R : Type u} [Ring R]

/-- **T_101283** (side codes `0:33 ∧ 0:11 ∧ 2:79 ⟹ 0:10`): *NI ∧ semiprime ∧ left FPF ⟹
reduced.* -/
@[dart_ring_theorem]
theorem T_101283 : P_33 R ∧ P_11 R ∧ P_79.left R → P_10 R := by
  rintro ⟨⟨hadd, hleft, -⟩, hsp, hfpf⟩
  obtain ⟨n, hn⟩ := FPFBoundedIndex.exists_pow_eq_zero hsp hfpf
  let N : Submodule R R :=
    { carrier := {a | IsNilpotent a}
      add_mem' := fun ha hb => hadd _ _ ha hb
      zero_mem' := IsNilpotent.zero
      smul_mem' := fun r a ha => hleft a r ha }
  have hN := P_11.eq_zero_of_forall_pow_eq_zero hsp N n fun a ha => by
    rw [pow_succ, hn a ha, zero_mul]
  exact ⟨fun {a} ha => hN a ha⟩

/-- **T_101283, mirror** (`0:33 ∧ 0:11 ∧ 3:79 ⟹ 0:10`): NI ∧ semiprime ∧ right FPF ⟹ reduced. -/
theorem T_101283_right : P_33 R ∧ P_11 R ∧ P_79.right R → P_10 R := by
  rintro ⟨h33, h11, hfpf⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_10).mpr
    (T_101283 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_33).mp h33,
      (SymmetricRingProperty.symmetric_iff' R P_11).mp h11, hfpf⟩)

end DartLean
