module

public import DartLean.Slop.Distributive.SymmetricDistributiveACCP
public import DartLean.Slop.RingTheorems.T_100694
public import DartLean.Slop.RingTheorems.T_166
public import DartLean.Slop.RingTheorems.T_101329

@[expose] public section

universe u

namespace DartLean

/-! # `T_101126` — semilocal ∧ right ACCP ∧ left distributive ⟹ left ACC annihilator, left Ore,
left coherent

**Proof** (engine: `DartLean/Slop/Distributive/SymmetricDistributiveACCP.lean`, shared with T_101127).  Let `A` be
semilocal, left distributive, with ACC on principal right ideals.  `A` is 2-primal (`T_100694`): it
is Abelian (`T_166`) and a left PIR (`T_101329`).  "cp" = completely prime two-sided ideal.
1. Maximal left ideals of `A` are two-sided and cp (Tuganbaev 1998, 3.47 / 5.1(8), left-handed),
   so the intersections of the first `k` of infinitely many of them would strictly decrease
   modulo `J(A)`; `A / J(A)` is Artinian, so there are finitely many
   (`finite_isMaximal_of_P_24`).
2. Distinct minimal cp ideals are comaximal (Tuganbaev 7.13 mirrored), so each maximal left ideal
   contains at most one: finitely many minimal cp ideals.
3. 2-primal: every minimal prime is completely prime and contains a minimal cp ideal, so an
   element of every minimal cp ideal lies in every minimal prime and is nilpotent.
4. As in T_101127, the idempotents of `A / ⋂ Pᵢ ≅ ∏ A / Pᵢ` lift to central idempotents, and each
   factor has a cp ideal `Q` inside all its cp ideals.  If `Q` is a maximal left ideal the factor
   is a local left chain ring, a left PIR by T_100813.  Otherwise pick `t_M ∈ M ∖ Q` for each of the
   finitely many maximal `M`; `t = ∏ t_M ∈ J ∖ Q`, and for `z ∈ Q` Stephenson's criterion with right
   ACCP gives `z = r tⁿ`, `r (1 - ct) = 0` with `1 - ct` a unit (as `t ∈ J`):
   `Q = 0`, a domain. Local left PIRs and left distributive domains have ACC on left annihilators,
   are left Ore and left coherent, and these pass to finite products.

**Strengthening.**  The informal rule concluded only ACC on left annihilators; left Ore and left
coherent (both new to DaRT's rule base) come from the same decomposition.

**Citation.**  None: DaRT's publications and the held distributive-ring literature (Tuganbaev
1998; Bessenrodt–Brungs–Törner 1990; Mazurek 1989) were searched without finding the statement;
the proof is this project's.
-/

variable {R : Type u} [Ring R]

/-- **T_101126** (DaRT sides `0:24 ∧ 3:88 ∧ 2:104 ⟹ 2:89 ∧ 2:94 ∧ 2:87`): *ring is semilocal AND
ring is ACC principal on the right AND ring is distributive on the left ===> ring is ACC annihilator
on the left AND ring is Ore ring on the left AND ring is coherent on the left.* -/
@[dart_ring_theorem]
theorem T_101126 : P_24 R ∧ P_88.right R ∧ P_104.left R →
    P_89.left R ∧ P_94.left R ∧ P_87.left R :=
  fun ⟨h24, h88, hd⟩ => SymDistACCP.P_89_P_94_P_87_left_of_P_24 h24
    (T_100694 ⟨T_166 (.inl hd), T_101329 ⟨h24, hd, h88⟩⟩) hd h88

/-- The mirror of **T_101126**: *semilocal ∧ left ACCP ∧ right distributive ⟹ right ACC
annihilator, right Ore, right coherent.* -/
theorem T_101126_mirror : P_24 R ∧ P_88.left R ∧ P_104.right R →
    P_89.right R ∧ P_94.right R ∧ P_87.right R :=
  fun ⟨h24, h88, hd⟩ => T_101126 (R := Rᵐᵒᵖ)
    ⟨P_24.symmetric h24, RingProperty.right_op_of_left R h88, hd⟩

end DartLean
