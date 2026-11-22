module

public import DartLean.Slop.Injectivity.FIInjectiveACCP

@[expose] public section

universe u

namespace DartLean

/-! # `T_101158` — right FI-injective ∧ right ACCP ⟹ `I₀`

**Proof** (written left-handed in `FIACCP.p48_of_P_108`).  Let `a ∉ J`.  Since `J ⊇ Z_l` (left P-injectivity, `T_160`), some
`b ≠ 0` has `R b ∩ l(a) = 0`; take `K ⊇ l(a)` maximal with `K ∩ R b = 0`.
1. *Seed* (the only use of FI): the projection `K ⊕ R b → R b` has cyclic image, so it is right
   multiplication by some `v₀`: `K v₀ = 0`, `b v₀ = b`.
2. *Tower*: for such `v`, `l(v²) = K ⊆ l(v)` by maximality, so P-injectivity gives `v = v² y`,
   and `v⁺ = v y` again kills `K`, fixes `b`, and has `v v⁺ = v`; so `R v₀ ⊆ R v₁ ⊆ ⋯`.
3. *ACCP*: the chain stops, `vₙ₊₁ = r vₙ`, hence `vₙ₊₁² = vₙ₊₁ =: e`; `l(a) ⊆ l(e)` puts
   `e ∈ a R`, and `b e = b ≠ 0`.  The usual transfer (`FIIZero.p48_of_forall`) gives a nonzero
   idempotent in `R a`.

FI cannot be weakened to P-injectivity (`3:95 ∧ 3:88 ⟹ 0:48` has known counterexamples), and the
conclusion cannot be pushed to right perfect (`⟹ 3:82` has known counterexamples).  Semiperfect
follows in the engine via LOG_117 and `T_100002`.
Citation: none found (cf. W. K. Nicholson, M. F. Yousif, *Principally injective rings*,
J. Algebra 174 (1995) 77–93, and their *Quasi-Frobenius Rings*, CUP 2003).
-/

variable {R : Type u} [Ring R]

/-- **T_101158** (DaRT sides `3:108 ∧ 3:88 ⟹ 0:48`): *a right FI-injective ring with ACC on
principal right ideals is `I₀`.* -/
@[dart_ring_theorem]
theorem T_101158 : P_108.right R ∧ P_88.right R → P_48 R := fun ⟨hR, h88⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_48).mpr (FIACCP.p48_of_P_108 (S := Rᵐᵒᵖ) hR h88)

/-- The mirror of **T_101158**: *left FI-injective ∧ ACC on principal left ideals ⟹ `I₀`.* -/
theorem T_101158_mirror : P_108.left R ∧ P_88.left R → P_48 R := fun ⟨hL, h88⟩ =>
  FIACCP.p48_of_P_108 hL h88

end DartLean
