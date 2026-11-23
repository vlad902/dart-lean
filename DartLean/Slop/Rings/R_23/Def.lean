module

public import DartLean.Slop.Polynomial.MvPolynomialSqZero
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Attributes
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

/-! # `RING_000023 = 𝔽₂[x, y]/(x, y)²`

`R_23` is stated literally as DaRT gives it; `I_23` is syntactically `(x, y)²`, so `R_23` is
definitionally the generic `MvPolynomialSqZero.Q (Fin 2) (ZMod 2)` and all of its structure
(residue map, locality, `𝔪² = 0`, `≅ 𝔽₂ ⋉ 𝔽₂²`) is specialized from `DartLean.MvPolynomialSqZero`. -/

open MvPolynomial

namespace DartLean

/-- The irrelevant ideal `(x, y) ⊆ 𝔽₂[x, y]`. -/
noncomputable def J_23 : Ideal (MvPolynomial (Fin 2) (ZMod 2)) :=
  Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)))

/-- The defining ideal of DART `RING_000023`: `(x, y)² ⊆ 𝔽₂[x, y]`. -/
noncomputable def I_23 : Ideal (MvPolynomial (Fin 2) (ZMod 2)) := J_23 ^ 2

/-- `I_23` is the generic `(x_i)²` of `MvPolynomialSqZero`. -/
theorem I_23_eq : I_23 = MvPolynomialSqZero.irr (Fin 2) (ZMod 2) ^ 2 := rfl

/-- DART `RING_000023`, the eight-element local ring `𝔽₂[x, y]/(x, y)²`. -/
@[implicit_reducible]
noncomputable def R_23 := MvPolynomial (Fin 2) (ZMod 2) ⧸ I_23

noncomputable instance : CommRing R_23 := by unfold R_23; infer_instance

instance : Nontrivial R_23 :=
  inferInstanceAs (Nontrivial (MvPolynomialSqZero.Q (Fin 2) (ZMod 2)))

instance : IsLocalRing R_23 :=
  inferInstanceAs (IsLocalRing (MvPolynomialSqZero.Q (Fin 2) (ZMod 2)))

instance : Ring.KrullDimLE 0 R_23 :=
  inferInstanceAs (Ring.KrullDimLE 0 (MvPolynomialSqZero.Q (Fin 2) (ZMod 2)))

/-- The residue map `𝔽₂[x, y] → R_23`. -/
noncomputable def π_23 : MvPolynomial (Fin 2) (ZMod 2) →+* R_23 := Ideal.Quotient.mk I_23

theorem π_23_surjective : Function.Surjective π_23 := Ideal.Quotient.mk_surjective

instance : IsNoetherianRing R_23 :=
  isNoetherianRing_of_surjective _ _ π_23 π_23_surjective

/-- Evaluation at the origin, the residue field map `R_23 → 𝔽₂` (`MvPolynomialSqZero.ev`). -/
noncomputable def ev_23 : R_23 →+* ZMod 2 := MvPolynomialSqZero.ev

@[simp]
theorem ev_23_π (f : MvPolynomial (Fin 2) (ZMod 2)) :
    ev_23 (π_23 f) = MvPolynomial.eval 0 f := rfl

/-- The maximal ideal `(x, y)/(x, y)²` squares to zero. -/
theorem mul_eq_zero_of_ev_eq_zero {x y : R_23} (hx : ev_23 x = 0) (hy : ev_23 y = 0) :
    x * y = 0 :=
  MvPolynomialSqZero.mul_eq_zero_of_ev_eq_zero hx hy

/-! ### `R_23 ≅ 𝔽₂ ⋉ 𝔽₂²` and the normal form `a + b x + c y` -/

/-- **`R_23 ≅ 𝔽₂ ⋉ 𝔽₂^{Fin 2}`** (`MvPolynomialSqZero.ringEquivTSZ`). -/
noncomputable def R_23_ringEquivTSZ : R_23 ≃+* MvPolynomialSqZero.TSZ (Fin 2) (ZMod 2) :=
  MvPolynomialSqZero.ringEquivTSZ

/-- The trivial square-zero extension `𝔽₂ ⋉ 𝔽₂²`. -/
abbrev T23sub := TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)

/-- `R_23 → 𝔽₂ ⋉ 𝔽₂²`: `MvPolynomialSqZero.toTSZ` followed by `𝔽₂^{Fin 2} ≅ 𝔽₂²`;
`x ↦ (0, (1, 0))`, `y ↦ (0, (0, 1))`. -/
noncomputable def toT_23 : R_23 →+* T23sub :=
  (TrivSqZeroExt.map (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)).toLinearMap).toRingHom.comp
    (MvPolynomialSqZero.toTSZ (σ := Fin 2) (R := ZMod 2))

theorem nf_23 (a b c : ZMod 2) :
    C a + C b * X 0 + C c * X 1 = MvPolynomialSqZero.nf (σ := Fin 2) a ![b, c] := by
  simp [MvPolynomialSqZero.nf, Fin.sum_univ_two, add_assoc]

/-- The eight-element normal form: every element of `R_23` is `a + b x + c y`. -/
theorem R_23_exists_repr (z : R_23) :
    ∃ a b c : ZMod 2, z = π_23 (C a + C b * X 0 + C c * X 1) := by
  obtain ⟨f, rfl⟩ := π_23_surjective z
  obtain ⟨a, b, h⟩ := MvPolynomialSqZero.mk_eq_mk_nf (σ := Fin 2) f
  refine ⟨a, b 0, b 1, ?_⟩
  rw [nf_23, show ![b 0, b 1] = b from funext fun i ↦ by fin_cases i <;> rfl]
  exact h

theorem toT_23_repr (a b c : ZMod 2) :
    toT_23 (π_23 (C a + C b * X 0 + C c * X 1)) =
      TrivSqZeroExt.inl a + TrivSqZeroExt.inr (b, c) := by
  rw [nf_23]
  change TrivSqZeroExt.map _ (MvPolynomialSqZero.aevalTSZ _) = _
  rw [MvPolynomialSqZero.aevalTSZ_nf, map_add, TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr]
  rfl

theorem R_23.toT_23_bijective : Function.Bijective toT_23 := by
  let e := LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)
  have hm : Function.Bijective (TrivSqZeroExt.map e.toLinearMap) :=
    Function.bijective_iff_has_inverse.mpr ⟨TrivSqZeroExt.map e.symm.toLinearMap,
      fun x ↦ by ext <;> simp, fun x ↦ by ext <;> simp⟩
  exact hm.comp MvPolynomialSqZero.toTSZ_bijective

/-- `R_23` is in bijection with `𝔽₂ × 𝔽₂ × 𝔽₂`, hence has exactly eight elements. -/
noncomputable def coordEquiv_23 : (ZMod 2 × ZMod 2 × ZMod 2) ≃ R_23 :=
  (Equiv.ofBijective toT_23 R_23.toT_23_bijective).symm

instance : Finite R_23 := Finite.of_equiv _ coordEquiv_23

attribute [dart_ring] R_23

end DartLean
