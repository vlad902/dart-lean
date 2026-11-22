module

public import DartLean.Slop.CSContinuous.FIInjectiveCS
public import DartLean.Slop.Injectivity.PInjectiveC2
public import DartLean.Slop.RingProperties.P_110.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_100746` — right FI-injective ∧ finite right uniform dimension ⟹ right continuous

**Strengthened** from the conclusion "right CS" (`P_110`) to "right continuous"
(`P_92` = CS ∧ C2); C2 comes for free from P-injectivity.

**Proof** (left-handed, `T_100746_left`).  Let `C`, `D` be left ideals
that are complements of each other.
1. Finite uniform dimension gives finitely generated `C' ≤ C`, `D' ≤ D`, each essential
   (`exists_fg_isEssentialIn`).
2. FI on `C ⊕ D' → D'` (projection) gives `γ` with `C γ = 0`, `γ = id` on `D'`; FI on
   `D ⊕ C' → C'` gives `δ` with `D δ = 0`, `δ = id` on `C'` (`FIInjective.exists_mul_of_disjoint`).
3. `u = γ + δ`: `1 - u` kills the essential `C' ⊕ D'`, so `1 - u ∈ Z_l = J` (FI ⟹ P-injective,
   `T_160`; Nicholson–Yousif, *Principally injective rings*, J. Algebra 174 (1995) 77–93,
   Thm 2.1, `isUnit_one_sub_of_isEssential_pInjective`) and `u` is a unit.
4. `1 = γu⁻¹ + δu⁻¹` with `C γu⁻¹ = 0`, `D δu⁻¹ = 0`.  The argument of Nicholson–Yousif,
   *Quasi-Frobenius Rings*, Cambridge Tracts in Math. 158, CUP (2003), Theorem 6.31 (4) ⟹ (1)
   (applied to this single pair, `exists_isIdempotentElem_of_split`) makes `D` a direct summand;
   hence `R` is CS (`isCSRing_of_split`).
5. Left P-injective ⟹ C2 (`isC2Ring_of_P_95_left`), so `R` is left continuous.

**Citation.** None: N–Y 2003 Thm 6.31 supplies step 4 only; the FI/uniform-dimension step 1–3 is
this project's own.
-/

variable {R : Type u} [Ring R]

/-- **T_100746, left-handed version** (`2:108 ∧ 2:85 ⟹ 2:92`). -/
theorem T_100746_left : P_108.left R ∧ P_85.left R → P_92.left R := by
  rintro ⟨h, h85⟩
  exact ⟨isCSRing_of_split fun _ _ hD _ => FICS.split_of_P_85_left h h85 hD,
    isC2Ring_of_P_95_left (T_160 h)⟩

/-- **T_100746** (matching `T_100746/LOG.yaml`, side codes `3:108 ∧ 3:85 ⟹ 3:92`):
*right FI-injective ∧ finite right uniform dimension ⟹ right continuous.* -/
@[dart_ring_theorem]
theorem T_100746 : P_108.right R ∧ P_85.right R → P_92.right R :=
  T_100746_left (R := Rᵐᵒᵖ)

/-- Corollary with the weaker conclusion: right FI-injective ∧ finite right uniform
dimension ⟹ right CS. -/
theorem T_100746_P_110 : P_108.right R ∧ P_85.right R → P_110.right R := fun h =>
  P_110_of_isCSRing (T_100746 h).1

end DartLean
