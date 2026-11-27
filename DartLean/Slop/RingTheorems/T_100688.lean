module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.RingProperties.P_167.Def
public import DartLean.Slop.CommutativeAlgebra.TorchRegularPoints
public import DartLean.Slop.Valuation.FGCSemilocal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100688` — torch ∧ J-0 ⟹ semilocal

`T_100688/LOG.yaml`: "ring is torch AND ring is J-0 ===> ring is semilocal" (both properties are
commutative-only, so `R` is commutative, `T_101289_12`).

**Proof.**  This project's own proof; no source states the rule.  Let `R` be a torch
with unique minimal prime `P`, so `R / P` is an h-local domain.

1. *No maximal ideal is a regular point* (`Torch.not_isRegularLocalRing`).  If `R_N` were regular
   it would be a Noetherian valuation domain (torch clause 5), not a field (else `N = P` and `R`
   would be local), hence a DVR with additive valuation `w`.  Pick `0 ≠ x ∈ P` and a maximal
   `M ⊇ ann x`; then `P R_M ≠ 0`, so `M ≠ N` (`P` dies in the domain `R_N`) and
   `V = R_M / P R_M` is a maximal valuation ring.  Take `a ∈ M ∖ N` and `b ∉ M` with `w b = 1`.
   Hensel's lemma in `V` solves `y² - y = a/b` with `y = d/e`, so `b d² - b d e - a e² ∈ P`, i.e.
   `b d (d - e) = a e²` in `R_N`, giving `1 + w d + w (d - e) = 2 w e`; the ultrametric inequality
   and parity make this impossible.  (One explicit quadratic suffices; no comparison of a
   henselian valuation ring with a DVR of the same field is needed.)
2. J-0 gives a nonempty basic open `D(f)` of regular points.  By 1 it contains no maximal ideal,
   so `f` lies in every maximal ideal, while `f ∉ P` (`D(f) ≠ ∅`).  `R / P` is h-local, so the
   nonzero `f̄` lies in only finitely many maximal ideals: `R` has finitely many maximal ideals,
   and a commutative ring with finitely many maximal ideals is semilocal.
-/

/-- **T_100688** (matching `T_100688/LOG.yaml`, side codes `0:167 ∧ 0:142 ⟹ 0:24`):
*torch ∧ J-0 ⟹ semilocal.* -/
@[dart_ring_theorem]
theorem T_100688 {R : Type u} [Ring R] : P_167 R ∧ P_142 R → P_24 R := by
  rintro ⟨⟨hc, htorch⟩, ⟨_, hJ0⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact DartLean.P_24_of_finite_maximal (Torch.finite_maximal_of_regular_open htorch hJ0)

end DartLean
