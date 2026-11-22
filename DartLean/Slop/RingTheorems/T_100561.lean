module

public import DartLean.Slop.Distributive.DistributivePIOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_100561` — a reduced right distributive PI ring is right Ore

**Source.**  No published source is known (Tuganbaev's
9.45–9.47 need `R` algebraic over the centre of `R` itself, which a reduced PI ring need not be);
the proof is this project's own.  Ingredients:
* A. A. Tuganbaev, *Semidistributive Modules and Rings*, Kluwer (1998), 7.14 (in a reduced right
  distributive ring the kernel of `R → A_M` is completely prime and `A_M` is a right chain
  domain), 9.43–9.44 (normalizing powers in a chain domain);
* Posner's and Kaplansky's theorems (L. H. Rowen, *Polynomial Identities in Ring Theory*,
  Academic Press 1980, 1.7.9 and §1.5), here in the elementary form of Formanek's central
  coordinates (`PIRowen.exists_central_coords`) with Kaplansky's bound on the number of
  coordinates.

**Proof** (left-handed, `DistributivePIOre.P_94_left`; the right-handed rule is the same in
`Rᵐᵒᵖ`, as `P_51` and `P_10` are symmetric).  Fix a multilinear identity of degree `d` with a
coefficient `1` and put `N = (d²)!`.  For regular `s` we show `s^N R ⊆ R s`, so `s^N` is a uniform
left Ore witness.  By the local–global principle for `(Rs : z)` it suffices, at each maximal left
ideal `M`, to find `g ∉ M` with `g s^N r ∈ R s`.
1. `H = {x | ∃ t ∉ M, t x = 0}` is completely prime, so `D = R ⧸ H` is a left distributive PI
   domain, left Ore, with division ring of fractions `Q`, and the local ring `A_M ⊆ Q` is a left
   chain domain.
2. *Bounded algebraicity.*  `D` has a nonzero central `c` and central coordinates
   `c x = ∑_{i < t} φᵢ(x) vᵢ` with `t ≤ d²`; a vanishing determinant over the centre gives
   `∑_{j ≤ t} zⱼ s̄ʲ = 0` with central `zⱼ`, not all zero.
3. *Normalizing power.*  Two nonzero terms of this zero sum are associates in `A_M`
   (`zₗ s̄ˡ = u z_h s̄ʰ`, `l < h`, `u` a unit of `A_M`), whence `s̄ᵏ A_M ⊆ A_M s̄ᵏ` for
   `k = h - l ≤ d²`, hence for `k ∣ N`.
4. So `s̄^N r̄ ∈ A_M s̄`, which clears to `g s^N r ∈ R s` with `g ∉ M`.  ∎
-/

variable {R : Type u} [Ring R]

/-- **T_100561, left-handed version** (side codes `2:104 ∧ 0:51 ∧ 0:10 ⟹ 2:94`):
left distributive ∧ PI ∧ reduced ⟹ left Ore. -/
theorem T_100561_left : P_104.left R ∧ P_51 R ∧ P_10 R → P_94.left R := fun ⟨hd, h51, h10⟩ =>
  DistributivePIOre.P_94_left hd h51 h10

/-- **T_100561** (matching `T_100561/LOG.yaml`, side codes `3:104 ∧ 0:51 ∧ 0:10 ⟹ 3:94`):
*right distributive ∧ PI ∧ reduced ⟹ right Ore.* -/
@[dart_ring_theorem]
theorem T_100561 : P_104.right R ∧ P_51 R ∧ P_10 R → P_94.right R := fun ⟨hd, h51, h10⟩ =>
  T_100561_left (R := Rᵐᵒᵖ) ⟨hd, (SymmetricRingProperty.symmetric_iff' R P_51).mp h51,
    (SymmetricRingProperty.symmetric_iff' R P_10).mp h10⟩

end DartLean
