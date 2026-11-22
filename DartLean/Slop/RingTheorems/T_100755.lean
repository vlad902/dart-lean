module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.Slop.Excellence.J2NoetherianHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100755` — a complete local J-2 ring is Noetherian

**Proof** (`J2Noetherian.isNoetherianRing_of_isJ2_of_isAdicComplete`).  Let `(R, 𝔪)` be local,
`𝔪`-adically complete and separated (`P_143`), and J-2.
1. `𝔪/𝔪²` is finite-dimensional (SOC, `NotJ2.finite_cotangentSpace_of_isJ2`: an infinite
   exhausting chain of subspaces of `𝔪/𝔪²` gives the NN obstruction).
2. Lift a basis: `𝔪 = I + 𝔪²` with `I` finitely generated.  Then `𝔪ⁿ ⊆ 𝔪ⁿ⁻¹ I + 𝔪ⁿ⁺¹`, and
   successive approximation in the complete ring gives `𝔪 = I`.
3. A complete local ring with finitely generated maximal ideal is Noetherian (Stacks
   [05GH](https://stacks.math.columbia.edu/tag/05GH); TauCeti
   `Ideal.isNoetherianRing_of_isAdicComplete`).

Only "complete and separated" is used, which is exactly `P_143`.

**Citation.**  None for the combination: Stacks 05GH covers step 3 only, and a search of Stacks'
J-2 sections, Matsumura and DaRT's publications found no statement for J-2 rings without a
Noetherian hypothesis (the literal `P_134`); steps 1–2 are this project's. -/

/-- **`T_100755`**: commutative ∧ complete local ∧ J-2 ⟹ Noetherian (both sides). -/
@[dart_ring_theorem]
theorem T_100755 {R : Type u} [Ring R] (h : P_1 R ∧ P_143 R ∧ P_134 R) :
    P_64.left R ∧ P_64.right R := by
  obtain ⟨hc, ⟨_, hloc, hcomp⟩, ⟨_, hJ⟩⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hN : IsNoetherianRing R := J2Noetherian.isNoetherianRing_of_isJ2_of_isAdicComplete hJ
  exact ⟨hN, (RingProperty.left_iff_right_of_isMulCommutative hc').mp hN⟩

end DartLean
