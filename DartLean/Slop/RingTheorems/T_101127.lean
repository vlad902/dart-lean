module

public import DartLean.Slop.Distributive.SymmetricDistributiveACCP

@[expose] public section

universe u

namespace DartLean

/-! # `T_101127` — symmetric ∧ right ACCP ∧ left distributive ⟹ left ACC annihilator, left Ore,
left coherent

**Proof** (engine: `DartLean/Slop/Distributive/SymmetricDistributiveACCP.lean`).  Let `A` be symmetric
(`abc = 0 ⟹ acb = 0`), left distributive, with ACC on principal right ideals.  "cp" = completely
prime two-sided ideal.
1. *Local nilpotence.*  If `P` is a minimal cp ideal and `u ∈ P`, then `s uᵏ = 0` for some
   `s ∉ P`: otherwise a *symmetric ideal* (`xyz ∈ I ⟹ xzy ∈ I`; `{0}` is one since `A` is
   symmetric) maximal among those missing every `s uᵏ` is completely prime, lies in `P` and misses
   `u`.  The same argument shows that the intersection of the minimal cp ideals is nil.
2. *Finitely many minimal cp ideals*.  Distinct minimal cp ideals are comaximal
   (Stephenson's criterion, Tuganbaev 1998, 7.13 mirrored).  For distinct minimal `P₀, …, Pₙ` pick
   `uᵢⱼ ∈ Pᵢ` with `1 - uᵢⱼ ∈ Pⱼ` and, by step 1 and the insertion property, `xᵢ ∉ Pᵢ` killed on
   the right by powers of all `uᵢⱼ` and `1 - uⱼᵢ`; then the left ideals `A xᵢ` are pairwise
   disjoint (`w uᵏ = 0 = w (1 - u)ˡ ⟹ w = 0`).  Finite left uniform dimension (`finiteUniformDimension_of_reversible_distributive_accp`) and distributivity bound `n`.
3. *Splitting.*  Chinese remainder idempotents modulo the nil ideal `⋂ Pᵢ` lift
   (`isIdempotentElem_one_sub_one_sub_pow_pow`) and are central (left distributive rings are
   abelian), so `A ≅ ∏ eᵢ A` with each factor having a cp ideal inside all its cp ideals.
4. *One factor.*  If that cp ideal `Q` is a maximal left ideal, the factor is local, hence a left
   chain ring, hence a left principal ideal ring by the chain ACCP criterion: left Noetherian, so ACC on
   left annihilators, left coherent, and left Ore (`P_94_left_of_P_76_left`).  Otherwise every
   maximal left ideal `M` contains some `t ∉ Q`; for `z ∈ Q` Stephenson's criterion gives
   `z = r₁ t = r₂ t² = ⋯`, right ACCP gives `rₖ = rₖ s t`, and reversibility turns
   `rₖ(1 - st) = 0` into `(1 - st) z = 0` with `1 - st ∉ M`; so `z = 0` and the factor is a domain:
   ACC on left annihilators trivially, left Ore by Stephenson, left coherent by T_101123's colon lemma
   (`DistributiveRickartCoherent.fg_lcolon`).
5. All three properties pass to finite products (`MP_5`).

**Strengthening.**  The informal rule concluded only ACC on left annihilators; the decomposition
also gives left Ore and left coherent (both new to DaRT's rule base).  The coherent conclusion
subsumes T_101125 (commutative ∧ ACCP ∧ distributive ⟹ coherent).  Symmetric is used only in step 1 (the symmetric ideal `{0}`) and for the insertion
property in step 2; the reversible, semicommutative, 2-primal and NI forms are open (local
nilpotence at minimal cp ideals is not known for them).

**Citation.**  None: DaRT's publications and the held distributive-ring literature (Tuganbaev
1998; Bessenrodt–Brungs–Törner 1990; Mazurek 1989; Shin 1973) were searched without finding the
statement; the proof is this project's.
-/

variable {R : Type u} [Ring R]

/-- **T_101127** (DaRT sides `0:36 ∧ 3:88 ∧ 2:104 ⟹ 2:89 ∧ 2:94 ∧ 2:87`): *a symmetric ring with
ACC on principal right ideals and distributive left ideals has ACC on left annihilators, is left
Ore and is left coherent.* -/
@[dart_ring_theorem]
theorem T_101127 :
    P_36 R ∧ P_88.right R ∧ P_104.left R → P_89.left R ∧ P_94.left R ∧ P_87.left R :=
  fun ⟨h36, h88, hd⟩ => SymDistACCP.P_89_P_94_P_87_left h36 hd h88

/-- The mirror of **T_101127**: *symmetric ∧ left ACCP ∧ right distributive ⟹ right ACC annihilator,
right Ore, right coherent.* -/
theorem T_101127_mirror :
    P_36 R ∧ P_88.left R ∧ P_104.right R → P_89.right R ∧ P_94.right R ∧ P_87.right R :=
  fun ⟨h36, h88, hd⟩ => T_101127 (R := Rᵐᵒᵖ)
    ⟨P_36.symmetric h36, RingProperty.right_op_of_left R h88, hd⟩

end DartLean
