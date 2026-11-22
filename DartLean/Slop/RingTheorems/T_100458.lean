module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_54.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.Dimension.NilpotentLocalWeakGlobalDim
public import DartLean.Slop.Dimension.GlobalDimNonReduced

@[expose] public section

universe u

namespace DartLean

/-! # `T_100458` — a commutative local ring with nilpotent radical, not a field, has infinite
(weak) global dimension

**Citation** (`T_100458/CITE.yaml`): H. Bass, *Finitistic dimension and a homological
generalization of semi-primary rings*, Trans. Amer. Math. Soc. 95 (1960) 466–488 (DaRT
`PUB_000314`): **Kaplansky's theorem, p. 466** (a commutative ring all of whose modules have
projective dimension `0` or `∞` is exactly a finite product of local rings with T-nilpotent
maximal ideal) together with **Theorem P, (2) ⟹ (3), p. 467** (over a perfect ring weak and
projective dimensions agree).  For our `R`, the residue field `R/𝔪` is not projective (`𝔪 ≠ 0`
because `R` is not a field), so `pd(R/𝔪) = ∞`, hence `w.dim(R/𝔪) = ∞`.

**Statement vs entry:** as proposed (weak global dimension `DIM_000005` is symmetric; the global
dimension `DIM_000004` is stated on both sides).  Not strengthened: the noncommutative analogue
(a local ring with nilpotent nonzero Jacobson radical) is expected to hold by Bass's
noncommutative extension of Kaplansky's theorem, but `NilpotentLocal`'s machinery is commutative.

**Proof.** In a commutative local ring `Ring.jacobson R` is the maximal ideal `𝔪`, which is
therefore nilpotent, and `𝔪 ≠ ⊥` since `R` is not a field.  The Lean proof does not go through
Kaplansky/Bass: it builds an explicit infinite chain of "bad" syzygies from a socle element of
`𝔪` (`NilpotentLocal.weakGlobalDim_eq_top`).  Then `w.gl.dim ≤ gl.dim`, and the right global
dimension is the left one along `R ≃+* Rᵐᵒᵖ`. -/

variable {R : Type u} [Ring R]

/-- The commutative core of **T_100458**. -/
theorem T_100458_weakGlobalDim (R : Type u) [CommRing R] [IsLocalRing R]
    (hnil : IsNilpotent (Ring.jacobson R)) (hfield : ¬ IsField R) : weakGlobalDim R = ⊤ := by
  have hJ : (Ring.jacobson R) = IsLocalRing.maximalIdeal R := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  obtain ⟨k, hk⟩ := hnil
  rw [hJ] at hk
  refine NilpotentLocal.weakGlobalDim_eq_top (k := k) hk fun h => hfield ?_
  exact (IsLocalRing.isField_iff_maximalIdeal_eq).mpr h

/-- **T_100458**: a commutative local ring with nilpotent Jacobson radical that is not a field has
infinite weak global dimension and infinite left and right global dimension. -/
@[dart_ring_theorem]
theorem T_100458 : P_1 R ∧ P_23 R ∧ P_21 R ∧ ¬ P_54 R →
    weakGlobalDim R = ⊤ ∧ globalDimension.{u} R = ⊤ ∧ globalDimension.{u} Rᵐᵒᵖ = ⊤ := by
  rintro ⟨hcomm, hloc, hnil, hfield⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have _ : IsLocalRing R := hloc
  have hw := T_100458_weakGlobalDim R hnil hfield
  have hg := GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top hw
  exact ⟨hw, hg, (globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite R)).symm.trans hg⟩

end DartLean
