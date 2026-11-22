module

public import DartLean.Slop.Injectivity.FIInjectiveACCP

@[expose] public section

universe u

namespace DartLean

/-! # `T_101160` — right simple-injective ∧ right P-injective ∧ right ACCP ∧ essential right socle ⟹ `I₀`

**Proof** (written left-handed in `FIACCP.p48_of_P_107`).  The tower of `T_101158` (`FIACCP.p48_of_seed`) needs FI only to seed
it.  Let `a ∉ J`.  Since the left socle is essential and `J ⊇ Z_l`, some minimal left ideal
`R q` has `q a ≠ 0` (`FISocle.exists_minElem_mul_ne_zero_of_P_95`), so `R q ∩ l(a) = 0`.  For
`K ⊇ l(a)` maximal with `K ∩ R q = 0`, the projection `K ⊕ R q → R q` has *simple* image, so
simple-injectivity extends it to a right multiplication `v₀` with `K v₀ = 0`, `q v₀ = q`.  From
there left P-injectivity and ACCP run the tower as in `T_101158`.

Simple-injectivity is needed: `3:95 ∧ 3:88 ∧ 3:101 ⟹ 0:48` has known counterexamples.  Citation: none found (as for
`T_101158`).
-/

variable {R : Type u} [Ring R]

/-- **T_101160** (DaRT sides `3:107 ∧ 3:95 ∧ 3:88 ∧ 3:101 ⟹ 0:48`): *a right simple-injective,
right P-injective ring with ACC on principal right ideals and essential right socle is `I₀`.* -/
@[dart_ring_theorem]
theorem T_101160 : P_107.right R ∧ P_95.right R ∧ P_88.right R ∧ P_101.right R → P_48 R :=
  fun ⟨hsi, hpi, h88, hS⟩ => (SymmetricRingProperty.symmetric_iff R P_48).mpr
    (FIACCP.p48_of_P_107 (S := Rᵐᵒᵖ) hsi hpi h88 hS)

/-- The mirror of **T_101160**: *left simple-injective ∧ left P-injective ∧ ACC on principal left
ideals ∧ essential left socle ⟹ `I₀`.* -/
theorem T_101160_mirror : P_107.left R ∧ P_95.left R ∧ P_88.left R ∧ P_101.left R → P_48 R :=
  fun ⟨hsi, hpi, h88, hS⟩ => FIACCP.p48_of_P_107 hsi hpi h88 hS

end DartLean
