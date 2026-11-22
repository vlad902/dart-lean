module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_123.Def
public import DartLean.Slop.RingTheorems.T_100295

@[expose] public section

universe u

namespace DartLean

/-! # `T_100294` — a commutative local ring of global dimension `2` is a coherent GCD domain

**Citation** (`T_100294/CITE.yaml`): S. Glaz, *Commutative Coherent Rings*, LNM 1371, Springer
(1989), Theorem 6.3.3 (proof, steps 1–3; Vasconcelos): a local ring of global dimension `2` is a
coherent GCD domain.

**Statement vs entry:** generalized.  Only the **left** global dimension is used, and only
`≤ 2` (`T_100294_le`; the values `0`, `1` are already in DaRT).  The LOG row therefore carries
`DIM_000004` on side 2 with `symmetric: false`.

**Proof** (`DartLean/Slop/Dimension/GlazGlobalDimTwo.lean`; avoids the book's Fitting-ideal route):
* domain — `ann(x)` is a second syzygy, hence projective; its dual-basis coordinates are killed by
  `x`, so if `x ≠ 0` they lie in `𝔪` and `ann(x) = 𝔪 · ann(x)`, which Bass's theorem forbids
  unless `ann(x) = 0`;
* coherent — `T_100295_le`;
* GCD — `aR ∩ bR ≅ ker (R² → (a, b))` is projective, and a nonzero projective ideal of a local
  domain is principal (trace ideal `= R`), so `lcm(a, b)` exists. -/

variable {R : Type u} [Ring R]

/-- **T_100294, uniform form**: commutative ∧ local ∧ left global dimension `≤ 2` ⟹ domain ∧
coherent (both sides) ∧ GCD domain. -/
theorem T_100294_le (hcomm : P_1 R) (hloc : P_23 R) (hgl : globalDimension.{u} R ≤ 2) :
    P_8 R ∧ (P_87.left R ∧ P_87.right R) ∧ P_123 R := by
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have : IsLocalRing R := hloc
  have hdom : IsDomain R := GlazDimTwo.isDomain_of_globalDimension_le_two hgl
  exact ⟨hdom, T_100295_le hcomm hdom hgl,
    ⟨hcomm, hdom, GlazDimTwo.isGCDMonoid_of_globalDimension_le_two hgl⟩⟩

/-- **T_100294**: commutative ∧ local ∧ global dimension `2` (left) ⟹ domain ∧ coherent (both
sides) ∧ GCD domain. -/
@[dart_ring_theorem]
theorem T_100294 :
    P_1 R ∧ P_23 R ∧ globalDimension.{u} R = 2 → P_8 R ∧ (P_87.left R ∧ P_87.right R) ∧ P_123 R :=
  fun ⟨hcomm, hloc, hgl⟩ ↦ T_100294_le hcomm hloc hgl.le

/-- The mirror of `T_100294`: **right** global dimension `2`. -/
theorem T_100294_right : P_1 R ∧ P_23 R ∧ globalDimension.{u} Rᵐᵒᵖ = 2 →
    P_8 R ∧ (P_87.left R ∧ P_87.right R) ∧ P_123 R := by
  rintro ⟨hcomm, hloc, hgl⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  refine T_100294 ⟨hcomm, hloc, ?_⟩
  rw [globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite R), hgl]

end DartLean
