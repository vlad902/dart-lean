module

public import DartLean.Slop.ChainConditions.SemiperfectBezoutACCP
public import DartLean.Slop.RingTheorems.T_100836
public import DartLean.RingProperties.P_66.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.ChainConditions.SemiNoetherianRadical

@[expose] public section

universe u

namespace DartLean

/-! # `T_101264` — semiperfect ∧ Bezout (L) ∧ ACC principal (R) ⟹ principal ideal ring (L)

DaRT sides: `P_67` (Bezout) and the conclusion `P_66` (principal ideal ring) are on the **left**,
`P_88` (ACC on principal ideals) is on the **right**, `P_25` (semiperfect) is symmetric.

**Proof.**  No published source is known (P. M. Cohn, *Free Ideal Rings and Localization in
General Rings*, CUP 2006, and R. Wisbauer, *Foundations of Module and Ring Theory*, 1991, §56,
have only same-side statements).  By `T_100836` the ring is left serial:
`R = ⨁ R eᵢ` with local idempotents `eᵢ` and every `R eᵢ` uniserial.  A left semi-Noetherian ring
with such a decomposition is left Noetherian
(`SemiNoetherianRadical.isNoetherianRing_of_chain_decomposition`), and a left Noetherian left
Bezout ring is a left principal ideal ring.  So everything rests on

  *semiperfect ∧ left Bezout ∧ ACC on principal right ideals ⟹ left semi-Noetherian*

(`BezoutACCP.P_176_left_of_semiperfect`).  Let `N` be a left ideal with no maximal submodule and
`Q = N e_m ≠ 0`; then `Q = R e_k Q` for some `k` (the `R e_k Q` form a chain in `R e_m`).

1. *Local case* (`eq_bot_of_noMaxSub_local`): in a local left chain ring with ACC on principal
   right ideals every left ideal without maximal submodule is zero (if `J` is not principal, a
   right-maximal element of `J ∖ 0` factors as `x = r y` with `r ∈ J ∖ 0`, `y ∈ J`; if `J = S z`,
   such an ideal lies in `⋂ S zⁿ` and a right-maximal `r` with `r zⁿ = x` factors through `z`).
2. *Green step* (`eq_bot_of_corner`): applied to `S = e_k R e_k` and the left ideals
   `Q y e_k`, it gives `Q R e_k = 0` (a maximal `S`-submodule `U` of `e_k W` would make
   `{w ∈ W | e_k R w ⊆ U}` a maximal submodule of `W`).
3. *Block lemma* (`typ_eq_of_mul_ne_zero`): a nonzero `x ∈ e_k R e_m` (here `x ∈ e_k Q`) forces
   `R e_k ≅ R e_m` in a semiperfect left Bezout ring (Bezout on `R (1 - e_m) + R x`, a block
   idempotent modulo `J`, Dedekind-finiteness of `R/J`, Nakayama).  This is the elementwise core
   of R. B. Warfield Jr., *Serial rings and finitely presented modules*, J. Algebra 37 (1975)
   187–222, Thm 1.14 (a semiperfect ring is left Bezout iff it is a finite product of full matrix
   rings over local left serial rings).
4. So there are `a ∈ e_m R e_k`, `b` with `a b = e_m`, and `Q = Q a b ⊆ Q R e_k b = 0`.

The local case is the special case `R` local.  Weakening semiperfect to semilocal is open (it
contains the semilocal-domain case); weakening Bezout (L) to serial (L) is false
(`R_100622 = [[ℚ⟦t⟧, ℚ((t))], [0, ℚ((t))]]`).
-/

variable {R : Type u} [Ring R]

/-- **T_101264** (DaRT sides): ACC on principal right ideals ∧ left Bezout ∧ semiperfect ⟹ left
principal ideal ring. -/
@[dart_ring_theorem]
theorem T_101264 : P_88.right R ∧ P_67.left R ∧ P_25 R → P_66.left R := by
  rintro ⟨h88, h67, h25⟩
  have : IsBezout R := h67
  have hsemi := BezoutACCP.P_176_left_of_semiperfect h25 h88
  obtain ⟨ι, f, -, hsup, hch⟩ := T_100836 ⟨h25, h67⟩
  have := SemiNoetherianRadical.isNoetherianRing_of_chain_decomposition hsemi hsup hch
  exact ⟨fun I => IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)⟩

/-- The mirror of `T_101264`: ACC on principal left ideals ∧ right Bezout ∧ semiperfect ⟹ right
principal ideal ring. -/
theorem T_101264_mirror : P_88.left R ∧ P_67.right R ∧ P_25 R → P_66.right R :=
  fun ⟨h88, h67, h25⟩ =>
    T_101264 (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R h88, h67, P_25.symmetric h25⟩

end DartLean
