module

public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.Slop.ChainConditions.SemiNoetherianCommutative

@[expose] public section

universe u

namespace DartLean

/-! # `T_100361` — a complete local ring is semi-Noetherian on both sides

**Citation** (`T_100361/CITE.yaml`): R. C. Shock, *Dual generalizations of the Artinian and
Noetherian conditions*, Pacific J. Math. 54 (1974), no. 2, 227–235, **Proposition 2.2**
((3) ⟹ (1)): a module whose iterated radical vanishes is a Max module (every nonzero submodule
has a maximal submodule).  For a commutative local ring `rad^n(R_R) = 𝔪ⁿ`, and `⋂ 𝔪ⁿ = 0`
because `P_143` includes `IsHausdorff`.

**Proof.**  `P_176_of_finite_maximal_of_separated` (`DartLean/Slop/ChainConditions/SemiNoetherianCommutative.lean`): if
`𝔪 N = N` then `N ≤ 𝔪ⁿ` for every `n`, so `N = 0`; otherwise `N / 𝔪N` yields a maximal subideal.

**Generalization over the entry.**  The helper proves the commutative form *finitely many maximal
ideals and `⋂ₙ J(R)ⁿ = 0` ⟹ semi-Noetherian* (only Hausdorffness is used, not precompleteness);
DaRT has no property for `J`-adic separation, so the row stays as in the entry. -/

variable {R : Type u} [Ring R]

/-- **T_100361** (DaRT side codes `0 ⟹ 1`): *complete local ⟹ semi-Noetherian (left and right)*. -/
@[dart_ring_theorem]
theorem T_100361 : P_143 R → P_176.left R ∧ P_176.right R := by
  rintro ⟨hcomm, hloc, hc⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have hfin : {m : Ideal R | m.IsMaximal}.Finite := by
    refine Set.Subsingleton.finite fun m hm m' hm' => ?_
    rw [IsLocalRing.eq_maximalIdeal hm, IsLocalRing.eq_maximalIdeal hm']
  have hleft : P_176.left R := by
    refine P_176_of_finite_maximal_of_separated hfin fun x hx => ?_
    refine hc.toIsHausdorff.haus x fun n => ?_
    rw [SModEq.zero]
    have := hx n
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal R] at this
    simpa only [smul_eq_mul, ← Ideal.one_eq_top, mul_one] using this
  exact ⟨hleft, RingProperty.right_of_isMulCommutative hcomm hleft⟩

end DartLean
