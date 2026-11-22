module

public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.ChainConditions.SemiNoetherianCommutative

@[expose] public section

universe u

namespace DartLean

/-! # `T_100360` — a ?-ring is semi-Noetherian on neither side

**Citation.**  None (`citation: []`); no published statement is known.

**Proof.**  The unique minimal prime `P` of a ?-ring is nonzero, lies in every maximal ideal, and
is not maximal (else it would be the only maximal ideal, but a ?-ring is not local).
`not_P_176_of_arithCriterion` (`DartLean/Slop/ChainConditions/SemiNoetherianCommutative.lean`) shows `P` has no maximal
subideal: a maximal `M < P` gives a maximal ideal `C = (M : P)` and `a ∈ C ∖ P`; the elementwise
arithmetical criterion and `P ⊆ J` give `x = a·p` with `p ∈ P` for any `x ∈ P ∖ M`, so `x ∈ M`.

**Generalization over the entry.**  The helper needs only: commutative arithmetical, with a
nonzero non-maximal prime contained in every maximal ideal.  Uniseriality of `P` and the h-local
condition on `R/P` are unused.  Torch rings follow via `LOG_000539`. -/

variable {R : Type u} [Ring R]

/-- **T_100360** (DaRT side codes `0 ⟹ ¬1`): *?-ring ⟹ not semi-Noetherian (left nor right)*. -/
@[dart_ring_theorem]
theorem T_100360 : P_175 R → ¬ P_176.left R ∧ ¬ P_176.right R := by
  rintro ⟨hcomm, harith, ⟨P, hP0, hP, hPmin, -, -, -⟩, hnl⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have hPJ : ∀ m : Ideal R, m.IsMaximal → P ≤ m := fun m hm => hPmin m hm.isPrime
  have hPmax : ¬ P.IsMaximal := by
    intro hPm
    refine hnl (IsLocalRing.of_unique_max_ideal ⟨P, hPm, fun m hm => ?_⟩)
    exact (hPm.eq_of_le hm.ne_top (hPJ m hm)).symm
  have hleft : ¬ P_176.left R :=
    not_P_176_of_arithCriterion ((P_159_iff_arithCriterion R).mp harith) P hP0 hPJ hPmax
  exact ⟨hleft, fun h => hleft ((RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr h)⟩

end DartLean
