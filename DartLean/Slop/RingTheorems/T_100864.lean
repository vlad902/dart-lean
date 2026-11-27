module

public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.RingProperties.P_167.Def
public import DartLean.Slop.RingTheorems.T_100864.TorchRegularLocusHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100864` — torch ∧ J-0 ⟹ J-1

`T_100864/LOG.yaml`: "ring is torch AND ring is J-0 ===> ring is J-1" (both properties are
commutative-only, so `R` is commutative, `T_101289_12`).

**Proof.**  This project's own proof (Facchini, *On the structure of torch rings*, Rocky Mountain J. Math.
13 (1983) 423–428, and Brandal, LNM 723, do not discuss regular points).  The regular locus of a torch `R` is exactly
`{P}`, `P` its unique minimal prime (`Torch.regularLocus_eq_singleton`): `R_P` is a field, and
for a prime `Q ≠ P` with `R_Q` regular one derives a contradiction, by a chain-ring argument in
`R_M` (`M` maximal with `P R_M ≠ 0`) when `Q ⊆ M`, and by the quadratic Hensel argument of
`Torch.not_isRegularLocalRing` when `Q ⊄ M` (see `TorchRegularLocusHelpers`).  A nonempty open
subset of `{P}` is `{P}`, so the regular locus is open.

**Strengthening.**  Together with torch ∧ J-1 ⟹ J-0 (a case of `T_100927`) this gives torch ⟹ (J-0 ⟺ J-1),
and both say "`{P}` is open in `Spec R`".
-/

/-- **T_100864** (matching `T_100864/LOG.yaml`, side codes `0:167 ∧ 0:142 ⟹ 0:141`):
*torch ∧ J-0 ⟹ J-1.* -/
@[dart_ring_theorem]
theorem T_100864 {R : Type u} [Ring R] : P_167 R ∧ P_142 R → P_141 R := by
  rintro ⟨⟨hc, htorch⟩, h142⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, Torch.isOpen_regularLocus_of_J0 htorch h142.2⟩

end DartLean
