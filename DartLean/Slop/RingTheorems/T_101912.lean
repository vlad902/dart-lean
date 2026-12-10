module

public import DartLean.Slop.Distributive.DistributiveAnnMininjective

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-! # `T_101912`: a left distributive ring with ACC on left annihilators is right mininjective

*"ring is distributive on the left AND ring has ACC on annihilators on the left ===> ring is
mininjective on the right"* (`T_101912/LOG.yaml`, side codes `2:104 ∧ 2:89 ⟹ 3:179`).

**Proof** (no published source is known).  Tools: Stephenson's criterion for distributive modules
(Tuganbaev, *Distributive Modules and Related Topics* (1999), 2.4) and its consequence that
disjoint submodules of a distributive module have no nonzero maps between them (2.6).
Let `kR` be a minimal right ideal, `y` with `r(k) ⊆ r(y)`.  Put
`G = {g | k g = 0, l(g²) ⊆ l(g)}` and `I = ⟨G⟩` (two-sided).  For `g ∈ G`, `l(g)` is a two-sided
ideal killing `RgR` on the right of `l(g)` and is left s-unital; consequently `k ∉ I`,
`kR ∩ I = 0`, and `y ∈ Rk + I` forces `y ∈ Rk`.  By ACC on left annihilators every element of
`r(k)` has a positive power in `G`, hence `R/I` is π-regular (each element is a right unit or
nilpotent), left distributive, so symmetric (`T_101011`), reversible (`T_178`) and right
mininjective (`T_101891`); lifting minimality of `kR` gives `y ∈ Rk + I`, so `y ∈ Rk`.
Details in `DartLean/Slop/Distributive/DistributiveAnnMininjective.lean`. -/

@[dart_ring_theorem]
theorem T_101912 : P_104.left R ∧ P_89.left R → P_179.right R := by
  rintro ⟨hd, h89⟩
  exact RightMin.P_179_right_of_elem fun k y hk0 hmin hy =>
    DistribAnn.exists_eq_mul hd h89 hk0 hmin hy

end DartLean
