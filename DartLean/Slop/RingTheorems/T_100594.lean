module

public import DartLean.Slop.Injectivity.InjectivityHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100594` — left distributive ∧ Baer ⟹ left Ikeda–Nakayama

**Proof.**
1. Idempotents of a left distributive ring are central (Tuganbaev 5.14(1)), so with Baer
   `x² = 0 ⟹ x ∈ l(x) = Re ⟹ x = xe = ex = 0`: the ring is reduced, hence reversible.
2. In a reduced left distributive ring, `Ru ∩ Rv = 0 ⟹ uv = 0` (Tuganbaev 5.13(1) gives `t`
   with `tu = 0 = (1-t)v`; then `ut = 0` and `uv = utv = 0`).
3. Let `B, C` be left ideals and `(B ∩ C)a = 0`.  Baer gives central idempotents with
   `l(B) = Rp`, `l(C) = Rq`, `l(B ∩ C) = Rs`, and reversibility gives `a = as`.  For
   `h = (1-p)(1-q)s`, `y ∈ B`, `z ∈ C`, the left ideals `Rhy ⊆ B` and `Rhz ⊆ C` meet only in
   `B ∩ C ∩ Rs = 0`, so `hyz = hy·hz = 0`; hence `hy ∈ Rq`, `hy = qhy = 0`; hence `h ∈ Rp`,
   `h = ph = 0`.  So `a = pa + q(1-p)a` with `B·pa = 0` and `C·q(1-p)a = 0`.

Lean: `InjectivityHelpers.P_106_left_of_P_104_left_of_P_7`.  The conclusion side matters:
`2:104 ∧ 0:7 ⟹ 3:106` clashes with DaRT's ring table (RING_111, R_100342).

**Literature.**  Camillo–Nicholson–Yousif (*Ikeda–Nakayama rings*, J. Algebra 226 (2000)
1001–1010, reproduced in Nicholson–Yousif, *Quasi-Frobenius Rings* §6.6–6.7) and Tuganbaev,
*Semidistributive Modules and Rings* (1998) were searched; neither states this implication.  It
is the project's own proof (it complements T_100428, commutative Baer ⟹ IN).
-/

variable {R : Type u} [Ring R]

/-- **T_100594** (`2:104 ∧ 0:7 ⟹ 2:106`): *left distributive ∧ Baer ⟹ left Ikeda–Nakayama.* -/
@[dart_ring_theorem]
theorem T_100594 : P_104.left R ∧ P_7 R → P_106.left R :=
  fun ⟨hd, h7⟩ => InjectivityHelpers.P_106_left_of_P_104_left_of_P_7 hd h7

/-- Mirror of T_100594 (`3:104 ∧ 0:7 ⟹ 3:106`). -/
theorem T_100594_right : P_104.right R ∧ P_7 R → P_106.right R :=
  fun ⟨hd, h7⟩ => T_100594 (R := Rᵐᵒᵖ) ⟨hd, (SymmetricRingProperty.symmetric_iff' R P_7).mp h7⟩

end DartLean
