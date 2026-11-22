module

public import DartLean.Slop.CommutativeAlgebra.GoldmanMoriDimension

@[expose] public section

universe u

namespace DartLean

/-! # `T_101076` — Goldman domain ∧ Mori domain ⟹ semi-Noetherian on both sides

**Citation.**  None (`citation: []`).  The proof uses
Raillard's theorem (V. Barucci, *Mori domains*, in Chapman–Glaz (eds.), *Non-Noetherian
Commutative Ring Theory*, Kluwer 2000, Thm 2.6: a divisorial ideal of a Mori domain contains a
power of its radical) for a principal ideal, proved here as `GoldmanMori.exists_pow_radical_le`.

**Proof** (`GoldmanMori.P_176_left`).  Let `u ≠ 0` lie in every nonzero prime and let `N ≠ 0`.
If `u` is a unit, `R` is a field and `⊥` is a maximal submodule of `N = R`.  Otherwise suppose
`𝔪 N = N` for every maximal ideal `𝔪`.  There are finitely many (`T_101045`), and every prime
over `u` is maximal (`GoldmanMori.eq_of_le_of_isMaximal`), so their product `Π` lies in `rad(uR)`,
and `rad(uR)ⁿ ⊆ uR` (Raillard).  Hence `N = Πⁿ N ⊆ u N`, so `N ⊆ u^(k+1) N` for all `k`.  A nonzero
`x ∈ N` divides some `uᵏ`, and `x = u^(k+1) z` then makes `u` a unit.  So some `𝔪 N ≠ N`, which
gives a maximal submodule of `N` (`P_176_of_forall_exists_maximal_mul_ne`).  `R` is commutative,
so the right-hand version follows.
-/

variable {R : Type u} [Ring R]

/-- **T_101076** (matching `T_101076/LOG.yaml`, `0:145 ∧ 0:122 ⟹ 1:176`): *a Goldman domain that is
a Mori domain is semi-Noetherian on both sides.* -/
@[dart_ring_theorem]
theorem T_101076 : P_145 R ∧ P_122 R → P_176.left R ∧ P_176.right R := by
  rintro ⟨h145, ⟨hc, hd, hwf⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDomain R := hd
  obtain ⟨u, hu, hdvd⟩ := exists_forall_dvd_pow_of_P_145 h145
  have hleft : P_176.left R := GoldmanMori.P_176_left hu hdvd hwf
  exact ⟨hleft, RingProperty.right_of_isMulCommutative hc hleft⟩

end DartLean
