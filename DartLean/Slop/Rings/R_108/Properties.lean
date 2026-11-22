module

public import DartLean.Slop.OreExtension.DifferentialPolynomialPCI
public import DartLean.Slop.Rings.R_108.Def
public import DartLean.Slop.OreExtension.DifferentialPolynomialOre
public import DartLean.Slop.OreExtension.DiffPolyLift
public import DartLean.Slop.Framework.StarRingOfAntiHom
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.OreExtension.DifferentialPolynomialDegree
public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.OreExtension.DiffPolyCoeffDeriv

@[expose] public section

/-! # `R_108`: ring-property facts

Proofs of `P_m` facts about `R_108` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

universe u

/-! ### `RING_000108` (Kolchin's simple V-domain) does not have stable range 1 (`PROP_000027`)

The degree lemma (DL) for a differential polynomial ring `k[y; D]` over a
ring `k` without zero divisors: leading coefficients multiply (`DiffPoly.coeff_mul_top`, no twist),
so a unit has degree `0`.  With `a = y`, `b = 1 + y²`, `x = −y` we have `x a + b = 1`, while
`a + r b` has degree `deg r + 2 ≥ 2` for `r ≠ 0` and degree `1` for `r = 0`. -/

namespace DiffPoly

variable {k : Type u} [Ring k] {d : RingDerivation k}

variable [NoZeroDivisors k] [Nontrivial k]

/-- A unit of `k[y; D]` has degree `0`. -/
theorem eq_zero_of_isUnit {u : DiffPoly d} (hu : IsUnit u) {N : ℕ} (hN : DegLe d u N)
    (hN0 : coeff d u N ≠ 0) : N = 0 := by
  obtain ⟨w, rfl⟩ := hu
  have hv0 : (↑w⁻¹ : DiffPoly d) ≠ 0 := w⁻¹.ne_zero
  obtain ⟨m, hm, hm0⟩ := exists_degLe_coeff_ne_zero hv0
  have key := coeff_mul_top hN hm
  rw [w.mul_inv] at key
  by_contra hne
  have : coeff d (1 : DiffPoly d) (N + m) = 0 :=
    degLe_iff.mp (monic_one (d := d)).degLe (N + m) (by omega)
  rw [this] at key
  exact mul_ne_zero hN0 hm0 key.symm

theorem not_isStableRange1 : ¬ IsStableRange1 (DiffPoly d) := by
  have hb2 : DegLe d (1 + X d ^ 2) 2 :=
    degLe_add (degLe_mono (monic_one (d := d)).degLe (by omega)) (degLe_X_pow 2)
  have hbc : coeff d (1 + X d ^ 2) 2 = 1 := by
    rw [DartLean.DiffPoly.coeff_add_eq, coeff_X_pow_self, degLe_iff.mp (monic_one (d := d)).degLe 2 (by omega),
      zero_add]
  have hX1 : DegLe d (X d) 1 := by simpa using degLe_X_pow (d := d) 1
  have hXc : coeff d (X d) 1 = 1 := by simpa using coeff_X_pow_self (d := d) 1
  refine StableRangeRefute.not_isStableRange1_of_witness (X d) (1 + X d ^ 2) (-X d)
    (by noncomm_ring) fun r hu => ?_
  rcases eq_or_ne r 0 with rfl | hr
  · rw [zero_mul, add_zero] at hu
    exact one_ne_zero (eq_zero_of_isUnit hu hX1 (by rw [hXc]; exact one_ne_zero))
  obtain ⟨n, hn, hn0⟩ := exists_degLe_coeff_ne_zero hr
  have hdeg : DegLe d (X d + r * (1 + X d ^ 2)) (n + 2) :=
    degLe_add (degLe_mono hX1 (by omega)) (degLe_mul hn hb2)
  have hcf : coeff d (X d + r * (1 + X d ^ 2)) (n + 2) = coeff d r n := by
    rw [DartLean.DiffPoly.coeff_add_eq, coeff_mul_top hn hb2, hbc, mul_one, degLe_iff.mp hX1 (n + 2) (by omega),
      zero_add]
  have := eq_zero_of_isUnit hu hdeg (by rw [hcf]; exact hn0)
  omega

end DiffPoly

/-- **`RING_000108` lacks stable range 1** (`PROP_000027`). -/
@[dart_ring_property]
theorem not_P_27_R_108 (prm : R_108.Param) : ¬ P_27 (R_108 prm) :=
  DiffPoly.not_isStableRange1 (d := prm.D)

end

section

universe u

/-! ### `RING_000108` × `PROP_000065` (principal ideal domain): `has` on both sides

DaRT records `has_on_left = has_on_right = true` (`input`), cited to Cozzens, *Homological
properties of the ring of differential polynomials*, Bull. Amer. Math. Soc. **76** (1970), 75–79.

`R_108 prm = k[y; D]` is the Ore extension `k[y; id, D]` (`DiffPoly.equivOrePoly`).  Over the
field `k` the leading coefficient of any nonzero element is invertible, and the derivation part
never affects degrees or leading coefficients, so division with remainder works with the
quotient on either side:

* **left**: `OrePoly.isPrincipalIdealRing` (quotient on the left, any `σ`);
* **right**: `OrePoly.isPrincipalIdealRing_op_of_surjective` (quotient on the right, `σ = id` onto).

Domain-ness is `DiffPoly.isDomain` (the instance below).  Holds for an arbitrary
`prm`; the universality axioms on `k` are not used — only that `k` is a field. -/

instance (prm : R_108.Param.{u}) : IsDomain (R_108 prm) := DiffPoly.isDomain

/-- `RING_000108` is a principal left ideal domain (`PROP_000065`, `has_on_left = true`). -/
@[dart_ring_property]
theorem P_65_left_R_108 (prm : R_108.Param.{u}) : P_65.left (R_108 prm) := by
  have : IsPrincipalIdealRing (OrePoly prm.D.toOreDerivation) := OrePoly.isPrincipalIdealRing _
  exact ⟨inferInstance,
    IsPrincipalIdealRing.of_surjective (DiffPoly.equivOrePoly prm.D).symm.toRingHom
      (DiffPoly.equivOrePoly prm.D).symm.surjective⟩

/-- `RING_000108` is a principal right ideal domain (`PROP_000065`, `has_on_right = true`). -/
@[dart_ring_property]
theorem P_65_right_R_108 (prm : R_108.Param.{u}) : P_65.right (R_108 prm) := by
  have : IsPrincipalIdealRing (OrePoly prm.D.toOreDerivation)ᵐᵒᵖ :=
    OrePoly.isPrincipalIdealRing_op_of_surjective _ (RingHom.id prm.k).surjective
  exact ⟨inferInstanceAs (IsDomain (R_108 prm)ᵐᵒᵖ),
    IsPrincipalIdealRing.of_surjective
      (RingEquiv.op (DiffPoly.equivOrePoly prm.D).symm).toRingHom
      (RingEquiv.op (DiffPoly.equivOrePoly prm.D).symm).surjective⟩

end

section

universe u

/-! ### `RING_000108` × `PROP_000147` (PCI ring): `has`, on both sides

DaRT records `has_on_right = true` (`input`, reason *"Boyle's theorem 5 says it is right QI,
Cor. 10 pt 2 is satisfied, hence pt 1 holds"*) and leaves `has_on_left` unknown.  Both sides are
proved here directly, following Cozzens, *Homological properties of the ring of differential
polynomials*, Bull. Amer. Math. Soc. **76** (1970), 75–79, §1 (Lemmas 1.2, 1.3 and Theorem 1.4(c),
where the argument is used to show that `R` is a right V-ring):

* every `f ∈ R = k[y; D]` of degree `≥ 1` has a linear factor — by the *linear* universality axiom
  `Param.exists_ne_zero_linear_root` (`OrePoly.DiffPCI.exists_eq_mul_X_sub_C`);
* hence every cyclic module `R ⧸ R f`, `f ≠ 0`, is divisible — by solvability of
  `D b + c b = r`, a case of the *nonlinear* universality axiom `Param.exists_root`
  (`OrePoly.DiffPCI.exists_sub_mul_mem_span`);
* divisible ⟹ injective over a principal left ideal domain (Baer), so all proper cyclic left
  modules are injective (`OrePoly.DiffPCI.forall_proper_cyclic_injective`);
* `k` commutative makes `a ↦ a, y ↦ -y` an anti-automorphism of `R` (`OrePoly.DiffPCI.antiEquiv`),
  so the left statement transfers to the right.

Holds for an arbitrary `prm`. -/

namespace R_108

/-- The first-order linear differential equation `D b + c b = r` is solvable in a universal
differential field: apply `Param.exists_root` to the nonconstant `x₂ + c x₁ - r`. -/
theorem Param.firstOrderSolvable (prm : Param.{u}) :
    OrePoly.DiffPCI.FirstOrderSolvable prm.D.toOreDerivation := by
  intro c r
  classical
  let p : MvPolynomial (Fin 2) prm.k :=
    MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 - MvPolynomial.C r
  have hp : ∀ c' : prm.k, p ≠ MvPolynomial.C c' := by
    intro c' h
    have h1 := congrArg (fun q : MvPolynomial (Fin 2) prm.k => q.coeff (Finsupp.single 1 1)) h
    have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [p, MvPolynomial.coeff_C, hne] at h1
  obtain ⟨ξ, hξ⟩ := prm.exists_root 1 p hp
  refine ⟨ξ, ?_⟩
  simp only [p, map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at hξ
  change prm.D ξ + c * ξ = r
  simpa [sub_eq_zero] using hξ

/-- The linear universality axiom, in the form `OrePoly.DiffPCI` consumes it. -/
theorem Param.linearRoots (prm : Param.{u}) :
    OrePoly.DiffPCI.LinearRoots prm.D.toOreDerivation :=
  fun n a hn ha => prm.exists_ne_zero_linear_root n a hn ha

end R_108

/-- **`RING_000108` is a left PCI ring** (`PROP_000147`; DaRT: `has_on_left` unknown). -/
@[dart_ring_property]
theorem P_147_left_R_108 (prm : R_108.Param.{u}) : P_147.left (R_108 prm) :=
  P_147.well_defined (DiffPoly.equivOrePoly prm.D).symm
    (OrePoly.DiffPCI.forall_proper_cyclic_injective _ prm.linearRoots prm.firstOrderSolvable)

/-- **`RING_000108` is a right PCI ring** (`PROP_000147`, `has_on_right = true`). -/
@[dart_ring_property]
theorem P_147_right_R_108 (prm : R_108.Param.{u}) : P_147.right (R_108 prm) :=
  P_147.well_defined (RingEquiv.op (DiffPoly.equivOrePoly prm.D).symm)
    (OrePoly.DiffPCI.forall_proper_cyclic_injective_right _ prm.linearRoots
      prm.firstOrderSolvable)

end

section

universe u

/-! ### `RING_000108` (Kolchin's simple V-domain) is involutive (`PROP_000163`)

`R = k[y; D]` with `y a = a y + D(a)` and `k` commutative.  In `Rᵐᵒᵖ` (product `∘`) put `Y = −y`:
`Y ∘ a = a·(−y) = −a y` and `a ∘ Y + D(a) = −y a + D(a) = −a y`.  So the universal property of
the differential polynomial ring (`DiffPoly.lift`) gives an anti-endomorphism
`φ : R →+* Rᵐᵒᵖ`, `a ↦ a`, `y ↦ −y`; `φ` applied twice fixes `k` and `y`, so it is the identity
(`DiffPoly.ringHom_ext`), and `star r = (φ r).unop` is an involution. -/

namespace R_108

variable (prm : R_108.Param.{u})

/-- The constants `k → Rᵐᵒᵖ` (`k` is commutative). -/
noncomputable def Cop : prm.k →+* (DiffPoly prm.D)ᵐᵒᵖ :=
  (DiffPoly.C prm.D).toOpposite fun a b => by
    change DiffPoly.C prm.D a * DiffPoly.C prm.D b = DiffPoly.C prm.D b * DiffPoly.C prm.D a
    rw [← map_mul, ← map_mul, mul_comm]

theorem hY (a : prm.k) : MulOpposite.op (-DiffPoly.X prm.D) * Cop prm a
    = Cop prm a * MulOpposite.op (-DiffPoly.X prm.D) + Cop prm (prm.D a) := by
  apply MulOpposite.unop_injective
  change DiffPoly.C prm.D a * (-DiffPoly.X prm.D)
    = -DiffPoly.X prm.D * DiffPoly.C prm.D a + DiffPoly.C prm.D (prm.D a)
  rw [neg_mul, DiffPoly.X_mul_C, mul_neg]
  abel

/-- The anti-endomorphism `a ↦ a`, `y ↦ −y`. -/
noncomputable def φ : DiffPoly prm.D →+* (DiffPoly prm.D)ᵐᵒᵖ :=
  DiffPoly.lift (Cop prm) (MulOpposite.op (-DiffPoly.X prm.D)) (hY prm)

theorem φ_C (a : prm.k) : φ prm (DiffPoly.C prm.D a) = MulOpposite.op (DiffPoly.C prm.D a) :=
  DiffPoly.lift_C (hY prm) a

theorem φ_X : φ prm (DiffPoly.X prm.D) = MulOpposite.op (-DiffPoly.X prm.D) :=
  DiffPoly.lift_X (hY prm)

theorem antiHomSq_φ : antiHomSq (φ prm) = RingHom.id (DiffPoly prm.D) := by
  refine DiffPoly.ringHom_ext (fun a => ?_) ?_
  · rw [antiHomSq_apply, φ_C, MulOpposite.unop_op, φ_C]; rfl
  · rw [antiHomSq_apply, φ_X, MulOpposite.unop_op, map_neg, φ_X, MulOpposite.unop_neg,
      MulOpposite.unop_op, neg_neg]; rfl

end R_108

/-- **`RING_000108` is involutive** (`PROP_000163`). -/
@[dart_ring_property]
theorem P_163_R_108 (prm : R_108.Param) : P_163 (R_108 prm) :=
  ⟨starRingOfAntiHom (R_108.φ prm) (R_108.antiHomSq_φ prm)⟩

end

end DartLean
