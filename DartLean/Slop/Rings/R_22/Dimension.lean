module

public import DartLean.Slop.Rings.R_22.Properties
public import DartLean.Slop.Rings.R_6.Dimension
public import DartLean.Slop.ChainConditions.CompositionLengthOp
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UniformDimConstructions

@[expose] public section

namespace DartLean

/-- DART's `DIM_000003` (cardinality) for `RING_000022` (`ℤ⟨x,y⟩/(y², yx)`): **`ℵ₀`**.
Countable by `P_149_R_22`; infinite because `evalx : ℤ[X] → R_22` has the left inverse `π`. -/
@[dart_ring_fact]
theorem R_22_card_eq : Cardinal.mk R_22 = Cardinal.aleph0 := by
  have : Countable R_22 := P_149_R_22
  have : Infinite R_22 := Infinite.of_injective R_22.evalx (fun _ _ h => by
    have := congrArg R_22.pi h; rwa [R_22.pi_evalx, R_22.pi_evalx] at this)
  exact Cardinal.mk_eq_aleph0 R_22

/-- DART's `DIM_000002` (composition length) for `RING_000022` (`ℤ⟨x,y⟩/(y², yx)`): `∞`.
Killing `y` gives a surjection `R_22 ↠ ℤ[x]` (`R_22.pi_surjective`), and `ℤ[x]` has infinite
composition length (`R_6_length_eq`), so neither ring is Artinian. -/
@[dart_ring_fact]
theorem R_22_length_eq : Module.length R_22 R_22 = ⊤ :=
  length_self_eq_top_of_surjective R_22.pi R_22.pi_surjective R_6_length_eq

/-- DART's `DIM_000002` (composition length) for `RING_000022`, **right** value: `∞`.
The opposite of the surjection `R_22 ↠ ℤ[x]` is a surjection `R_22ᵐᵒᵖ ↠ ℤ[x]ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_22_length_op_eq : Module.length R_22ᵐᵒᵖ R_22ᵐᵒᵖ = ⊤ :=
  length_op_eq_top_of_surjective R_22.pi R_22.pi_surjective R_6_length_op_eq

/-- **DART's `DIM_000001` for `RING_000022`: `2`.**  `π : ℤ⟨x,y⟩/(y², yx) ↠ ℤ[x]` kills `y` and
has square-zero kernel `ℤ[x]·y` (`R_22.mul_eq_zero_of_pi_eq_zero`), so the classical Krull
dimension is that of `ℤ[x]`, namely `dim ℤ + 1 = 2`. -/
@[dart_ring_fact]
theorem R_22_krullDim_eq : ringClassicalKrullDim R_22 = 2 := by
  rw [ringClassicalKrullDim_eq_of_surjective_of_ker_mul R_22.pi
      (fun p => ⟨R_22.evalx p, R_22.pi_evalx p⟩)
      (fun _ _ hx hy => R_22.mul_eq_zero_of_pi_eq_zero hx hy),
    ringClassicalKrullDim_eq_ringKrullDim, Polynomial.ringKrullDim_of_isNoetherianRing,
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
  rfl

/-- **`DIM_000005` for `RING_000022`: weak global dimension `∞`.**  `y` is a loop at the
square-zero ideal `ker π = ℤ[x]·y` (`π : R_22 ↠ ℤ[x]`): `(ker π) y = 0 = y (ker π)`, and the
`y`-coefficient `ycoeff` is left `ℤ[x]`-linear on `ker π` with `ycoeff y = 1`, so
`R_22 ⧸ ker π ≅ ℤ[x]` is a direct summand of `ker π`. -/
@[dart_ring_fact]
theorem R_22_weakGlobalDim_eq : weakGlobalDim R_22 = ⊤ := by
  refine GlobalDimNonReduced.weakGlobalDim_eq_top_of_loop_char R_22.pi R_22.pi_surjective
    (v := R_22.y) R_22.pi_y ?_ (fun a ha => R_22.mul_eq_zero_of_pi_eq_zero ha R_22.pi_y)
    (fun a ha => R_22.mul_eq_zero_of_pi_eq_zero R_22.pi_y ha)
    (R_22.ycoeff.comp (RingHom.ker R_22.pi).subtype.toAddMonoidHom) ?_ ?_
  · rw [R_22.y_eq_nf, Ne, R_22.nf_eq_zero_iff]; simp
  · rintro r ⟨x, hx⟩
    have hx' : R_22.pi x = 0 := hx
    change R_22.ycoeff (r * x) = R_22.pi r * R_22.ycoeff x
    rw [R_22.eq_nf r, R_22.eq_nf x, R_22.nf_mul, R_22.ycoeff_nf, R_22.pi_nf, R_22.ycoeff_nf,
      hx']
    simp
  · change R_22.ycoeff R_22.y = 1
    rw [R_22.y_eq_nf, R_22.ycoeff_nf]

/-- **`DIM_000004` (left) for `RING_000022`: global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_22_globalDimension_eq : globalDimension.{0} R_22 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_22_weakGlobalDim_eq

open MulOpposite in
/-- **`DIM_000004` (right) for `RING_000022`: global dimension `∞`.**  On the right, `y R = ℤ y`
is a copy of `ℤ = R ⧸ ker ε` (`y a = ε(a) y`) which the constant term of the `y`-coefficient
splits off `ker ε`; and `ℤ` is not flat as a right module since `y ∉ (ker ε) y` (`a y` has
`y`-coefficient `π(a)`, with zero constant term).  This is the flat loop of
`GlobalDimNonReduced.weakGlobalDim_eq_top_of_loop_char'` run in `R_22ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_22_globalDimension_op_eq : globalDimension.{0} R_22ᵐᵒᵖ = ⊤ := by
  refine GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top ?_
  have hnf : ∀ z : R_22, z = R_22.nf (R_22.pi z) (R_22.ycoeff z) := R_22.eq_nf
  refine GlobalDimNonReduced.weakGlobalDim_eq_top_of_loop_char' R_22.epsOp
    (fun k => ⟨op (k : R_22), by simp [R_22.epsOp]⟩) (v := op R_22.y) (by simp [R_22.epsOp])
    (fun a ha => ?_) (fun a ha h => ?_)
    ⟨⟨fun x => (R_22.ycoeff (unop x.val)).coeff 0, by simp⟩, fun x y => by simp⟩
    (fun r x => ?_) ?_
  · change op (R_22.y * unop a) = 0
    have ha' : R_22.eps (unop a) = 0 := ha
    rw [R_22.y_mul, ha']; simp
  · have ha' : R_22.eps (unop a) = 0 := ha
    have h' : unop a * R_22.y = R_22.y := congrArg unop h
    rw [hnf (unop a), R_22.y_eq_nf, R_22.nf_mul, R_22.nf_eq_iff] at h'
    rw [hnf (unop a), R_22.eps_nf] at ha'
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h'.2
    simp [ha'] at this
  · obtain ⟨x, hx⟩ := x
    have hx' : R_22.eps (unop x) = 0 := hx
    change (R_22.ycoeff (unop x * unop r)).coeff 0 =
      R_22.eps (unop r) * (R_22.ycoeff (unop x)).coeff 0
    rw [hnf (unop x), hnf (unop r), R_22.nf_mul, R_22.ycoeff_nf, R_22.eps_nf, R_22.ycoeff_nf]
    rw [hnf (unop x), R_22.eps_nf] at hx'
    rw [Polynomial.coeff_zero_eq_eval_zero] at hx'
    simp [Polynomial.coeff_zero_eq_eval_zero, hx']
  · change (R_22.ycoeff R_22.y).coeff 0 = 1
    rw [R_22.y_eq_nf, R_22.ycoeff_nf]; simp

section
open Polynomial in
/-- **DART's `DIM_000006` for `RING_000022`**, left: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_22_udim_eq : udim R_22 R_22 = 2 :=
  UDC.udim_pair_eq_two R_22.nf ((Polynomial.C).comp Polynomial.constantCoeff)
    R_22.exists_nf (fun h => R_22.nf_eq_iff.mp h) R_22.nf_add
    (fun p q p' q' => by rw [R_22.nf_mul]; rfl) R_22.nf_zero X_ne_zero (by simp)
end

end DartLean
