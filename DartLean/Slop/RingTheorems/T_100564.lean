module

public import DartLean.Slop.Distributive.DistributiveGoldieOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_100564` — right distributive ∧ ACC on right annihilators ∧ finite left uniform
dimension ⟹ right Ore

**Source.**  No published source is known; the proof is this project's own.
It generalizes Tuganbaev 9.21 (right
distributive right Goldie with the prime radical a finitely generated left ideal ⟹ product of
Artinian right uniserial rings and right uniform domains, hence right Ore).  No Bezout,
semilocal or two-sided hypothesis is needed.

**Proof** (left-handed, `DistributiveUniformDim.P_94_left_of_goldie`; a different route goes
through a block decomposition, the localization `R_N` and Tuganbaev 9.20, all of which the
formalization avoids).  Let `R` be left distributive with ACC on left annihilators and finite
right uniform dimension; by T_100565 it also has finite left uniform dimension.

1. *Minimal completely prime ideals* (`exists_cp_family`).  For a uniform left ideal `U`, its
   closure `Û` is a two-sided uniform left ideal and `T U = {y | ∃ 0 ≠ v ∈ Û, v y = 0}` is a
   completely prime ideal containing no regular element.  Finitely many `U` have essential sum;
   distributivity makes every nonzero left ideal meet some `Û`, so `⋂ T U` is the left singular
   ideal, nilpotent by Mewborn–Winton.  Let `F` be the minimal members, `N = ⋂ F`.
2. *Good elements* `y ∉ ⋃ F`: `N ⊆ N y` (Stephenson; Tuganbaev 9.1(1)), hence `l(y) = 0` by ACC
   on `l(yⁿ)` (Tuganbaev 9.2(2)); they are left permutable (Stephenson + prime avoidance).
3. *Detection* (`detect`).  If `y` is good and `y x = 0 ≠ x`, then `x ∈ B₀ = {x ∈ N | N x = 0}`.
   Right multiplication by good elements is bijective on `B₀`; pushing inverses through `N`
   (nilpotent) and then through the members of `F` (whose product lies in `N`) yields
   `0 ≠ x' ∈ C_P = {x ∈ B₀ | x t⁻¹ P = 0}` with `y x' = 0`, for some `P ∈ F`.
4. *Linear algebra* (`exists_vectorSpace`, `exists_cover`).  `C_P` is a vector space over
   `D = Frac(R/P)ᵐᵒᵖ` (every `a ∉ P` acts bijectively since `F` is an antichain), of finite
   dimension because `D`-independent vectors span independent right ideals.  The singular sets of
   the factors of a composition series of `C_P` by `R`-stable subspaces are completely prime
   ideals (a maximal left ideal of `R` is a completely prime ideal with left permutable
   complement; `isCP_sig`), containing no regular element, and an element outside all of them acts
   injectively.
5. *Ore* (`P_94_left_of_cover`).  The non-regular elements are covered by `F` and these singular
   sets.  For `s` regular and `r ∈ R`, Stephenson gives `α r = c s`, `(1 - α) s = d r`; the left
   ideal `{u | u r ∈ R s} ∋ α, d` lies in no member of the cover, so by prime avoidance it contains
   a regular element.
-/

variable {R : Type u} [Ring R]

/-- **T_100564, left-handed version** (side codes `2:104 ∧ 2:89 ∧ 3:85 ⟹ 2:94`). -/
theorem T_100564_left : P_104.left R ∧ P_89.left R ∧ P_85.right R → P_94.left R :=
  fun ⟨hd, h89, h85⟩ => DistributiveUniformDim.P_94_left_of_goldie hd
    (DistributiveUniformDim.P_85_left_of_P_85_right hd h85) h85 h89

/-- **T_100564** (matching `T_100564/LOG.yaml`, side codes `3:104 ∧ 3:89 ∧ 2:85 ⟹ 3:94`):
*right distributive ∧ ACC on right annihilators ∧ finite left uniform dimension ⟹ right Ore.* -/
@[dart_ring_theorem]
theorem T_100564 : P_104.right R ∧ P_89.right R ∧ P_85.left R → P_94.right R :=
  fun ⟨hd, h89, h85⟩ =>
    T_100564_left (R := Rᵐᵒᵖ) ⟨hd, h89, (RingProperty.left_iff_right_op R).mp h85⟩

end DartLean
