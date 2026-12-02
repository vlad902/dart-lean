module

public import DartLean.Slop.Distributive.SemilocalDistributiveACCP

@[expose] public section

universe u

namespace DartLean

/-! # `T_101329` — semilocal ∧ left distributive ∧ right ACCP ⟹ left principal ideal ring

DaRT sides: `P_24` (semilocal) symmetric, `P_104` (distributive) on the **left**, `P_88` (ACC on
principal ideals) on the **right**, conclusion `P_66` (principal ideal ring) on the **left**.

**Proof** (`SemilocalDistACCP.P_66_left`).  `A` has finitely many maximal left ideals, all
two-sided and completely prime; idempotents are central and `A` is left Bézout (`T_100`, `T_100559_left`).
Induct on the number of maximal left ideals: a nontrivial (central) idempotent splits `A` into two
corners with fewer maximal left ideals, which inherit all three hypotheses, and left PIR passes to
finite products.  So let `A` be indecomposable.

1. *Zero-product lemma*: with right ACCP, `ab = 0` and `t = a + b` a unit make `e = t⁻¹ b` an
   idempotent with `a e = 0`, `b = t e`; so `a = 0` or `b = 0`.
2. If `A` is local it is a left chain ring and the chain ACCP criterion applies.
3. Otherwise, for each maximal `M`: a maximal principal right ideal argument (1) gives `π ∈ M`
   outside the other maximal ideals and not a product of two elements of `M`; left Bézout gives
   `M = A π`; (1) again gives `πⁿ ∉ A πⁿ⁺¹`; moving units modulo `M` past powers of `π` shows that
   `⋂ A πⁿ` is a completely prime ideal strictly inside `M`.
4. Hence no minimal completely prime ideal is maximal, prime avoidance gives `t ∈ J(A)` outside
   all of them, and Stephenson's criterion with right ACCP kills their intersection; lifting
   idempotents and indecomposability make `A` a domain.
5. In the domain `⋂ A πⁿ = 0`, so the sum of the orders at the finitely many maximal ideals strictly
   drops along a strictly ascending chain of principal left ideals: `A` has left ACCP, and left
   Bézout ∧ left ACCP is left PIR (`T_221`).

No published source is known for the statement; the proof is assembled from Tuganbaev,
*Semidistributive Modules and Rings*, Kluwer, 1998, §§1.2, 3.47, 5.2, 7.13, 9.4.
-/

variable {R : Type u} [Ring R]

/-- **T_101329** (DaRT sides `0:24 ∧ 2:104 ∧ 3:88 ⟹ 2:66`): a semilocal left distributive ring
with ACC on principal right ideals is a left principal ideal ring. -/
@[dart_ring_theorem]
theorem T_101329 : P_24 R ∧ P_104.left R ∧ P_88.right R → P_66.left R :=
  fun ⟨h24, hd, h88⟩ => SemilocalDistACCP.P_66_left h24 hd h88

/-- The mirror of **T_101329**: semilocal ∧ right distributive ∧ left ACCP ⟹ right principal
ideal ring. -/
theorem T_101329_mirror : P_24 R ∧ P_104.right R ∧ P_88.left R → P_66.right R :=
  fun ⟨h24, hd, h88⟩ => T_101329 (R := Rᵐᵒᵖ)
    ⟨(SymmetricRingProperty.symmetric_iff' R P_24).mp h24, hd,
      RingProperty.right_op_of_left R h88⟩

end DartLean
