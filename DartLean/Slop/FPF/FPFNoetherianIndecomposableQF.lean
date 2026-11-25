module

public import DartLean.Slop.FPF.FPFNoetherianDivisible
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_38.Def

@[expose] public section

/-! # A directly irreducible, non-semiprime Noetherian FPF ring is quasi-Frobenius

T. G. Faticoni, *FPF rings I: The Noetherian case*, Comm. Algebra **13** (1985), no. 10,
2119–2136, Theorem 2.4 (the "`R₂` equals its quotient ring" half): by the Faith–Page splitting
theorem (C. Faith and S. Page, *FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS
Lecture Note Series 88, CUP (1984), Theorem 5.1) a ring that is FPF on both sides is a product
`R₁ × R₂` with `R₁` semiprime and the nil radical essential in `R₂`; Faticoni shows that a
Noetherian FPF `R₂` equals its (quasi-Frobenius) classical quotient ring.

The proof here avoids showing that the quotient ring is QF.  With `N` the nil radical and
`W = r(N)` (`DartLean/Slop/FPF/FPFNoetherianDivisible.lean`): `N` is an essential left ideal
(splitting theorem), so `W ⊆ N`; for regular `c` the core of `W c` is essential in `W`
(Faticoni's Cor. 2.2, proved inside `R` with Goldie's theorem for `R ⧸ N`), giving a regular `d`
with `d W ⊆ W c`; the overring `R + W c⁻¹ R` of `R` is then a finitely generated right module,
so right FPF forces `W = W c`; and `W = W c` with `r(W) ⊆ N` makes `c` a unit.  Every regular
element being a unit, `R` is Artinian, and Artinian FPF rings are QF (`T_256`).

* `FPFNoeth.P_19_of_P_38_of_not_P_11` — **directly irreducible ∧ not semiprime ∧ FPF (both) ∧
  Noetherian (both) ⟹ QF.**
* `FPFNoeth.P_11_or_P_19` — the same, packaged as a dichotomy: a directly irreducible Noetherian
  FPF ring is semiprime or QF.
-/

namespace DartLean

namespace FPFNoeth

universe u

variable {R : Type u} [Ring R]

/-- **Faticoni 1985, Theorem 2.4 (non-semiprime part)**: a directly irreducible ring that is FPF
and Noetherian on both sides and is **not** semiprime is quasi-Frobenius. -/
theorem P_19_of_P_38_of_not_P_11 (h38 : P_38 R) (h11 : ¬ P_11 R) (h79l : P_79.{u}.left R)
    (h79r : P_79.{u}.right R) (h64l : P_64.left R) (h64r : P_64.right R) : P_19 R := by
  classical
  have : IsNoetherianRing R := h64l
  have hrn : IsNoetherianRing Rᵐᵒᵖ := h64r
  obtain ⟨N, hN2, ⟨K, hK⟩, hsemi, hreg⟩ := exists_regMod_reg h79l h79r hrn
  have hN0 : N ≠ ⊥ := fun h => h11 fun a ha => by
    have := hsemi a fun r => by rw [ha r]; exact N.zero_mem
    rw [h] at this
    exact (Submodule.mem_bot R).mp this
  have hess := isEssential_of_P_38 h38 h79l h79r hsemi hN0
  obtain ⟨⟨inst⟩, ⟨instop⟩⟩ := P_94_left_right h79l h79r h64l h64r
  -- the right Ore condition, from `Rᵐᵒᵖ`
  have hore : ∀ (x : R) {s : R}, s ∈ nonZeroDivisors R → ∃ u ∈ nonZeroDivisors R, ∃ v : R,
      x * u = s * v := by
    intro x s hs
    let s' : nonZeroDivisors Rᵐᵒᵖ := ⟨MulOpposite.op s, by
      refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
      · exact MulOpposite.unop_injective ((mem_nonZeroDivisors_iff.mp hs).2 y.unop (by
          simpa using congrArg MulOpposite.unop hy))
      · exact MulOpposite.unop_injective ((mem_nonZeroDivisors_iff.mp hs).1 y.unop (by
          simpa using congrArg MulOpposite.unop hy))⟩
    have h := @OreLocalization.ore_eq _ _ _ instop (MulOpposite.op x) s'
    refine ⟨(@OreLocalization.oreDenom _ _ _ instop (MulOpposite.op x) s' : Rᵐᵒᵖ).unop,
      DartLean.unop_mem_nonZeroDivisors (@OreLocalization.oreDenom _ _ _ instop _ s').property,
      (@OreLocalization.oreNum _ _ _ instop (MulOpposite.op x) s').unop, ?_⟩
    simpa [s'] using congrArg MulOpposite.unop h
  have hN := NilRank.hyp_of_semiprime hsemi
  set W := rAnn N
  have hNW : ∀ n ∈ N, ∀ w ∈ W, n * w = 0 := fun n hn w hw => hw n hn
  have hWN : W ≤ N := fun x hx =>
    mem_of_isEssential hsemi (hess.mono fun n hn => by simpa using hx n hn)
  have hWess : IsEssential W :=
    isEssential_of_forall_exists_mul fun y hy => exists_mul_ne_zero_mem_rAnn hK hy
  have hW : ∀ x : R, (∀ w ∈ W, w * x = 0) → x ∈ N := fun x hx =>
    mem_of_isEssential hsemi (hWess.mono fun w hw => by simpa using hx w hw)
  have hunit : ∀ c ∈ nonZeroDivisors R, IsUnit c := by
    intro c hc
    have hcN : ∀ x, x * c ∈ N → x ∈ N := fun x hx => mem_of_mul_mem_of_reg' hrn hK hsemi hc hx
    obtain ⟨d, hd, hdW⟩ := exists_reg_mul_eq hrn h79l hN hreg hNW hc
    have hdiv0 := exists_eq_mul_of_overring h79r hore hWN hNW hc hcN hd hdW
    refine isUnit_of_divisible hrn hK hW hc fun w hw => ?_
    obtain ⟨y, rfl⟩ := hdiv0 w hw
    refine ⟨y, fun n hn => ?_, rfl⟩
    refine (mem_nonZeroDivisors_iff.mp hc).2 _ ?_
    rw [mul_assoc]; exact hw n hn
  obtain ⟨N', hN2', ⟨K', hK'⟩, hsemi', hreg'⟩ :=
    exists_regMod_reg (R := Rᵐᵒᵖ) h79r (P_79.well_defined (RingEquiv.opOp R) h79l)
      (isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R))
  have hart : IsArtinianRing Rᵐᵒᵖ := isArtinianRing_of_forall_isUnit hK' hsemi' hreg'
    fun c hc => by
      have := (hunit _ (DartLean.unop_mem_nonZeroDivisors hc)).op
      simpa using this
  exact T_256.mpr ⟨hart, h79l⟩

/-- A directly irreducible ring that is FPF and Noetherian on both sides is semiprime or
quasi-Frobenius. -/
theorem P_11_or_P_19 (h38 : P_38 R) (h79l : P_79.{u}.left R) (h79r : P_79.{u}.right R)
    (h64l : P_64.left R) (h64r : P_64.right R) : P_11 R ∨ P_19 R :=
  or_iff_not_imp_left.mpr fun h11 => P_19_of_P_38_of_not_P_11 h38 h11 h79l h79r h64l h64r

end FPFNoeth

end DartLean
