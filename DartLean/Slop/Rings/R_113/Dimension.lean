module

public import DartLean.Slop.Rings.R_113.Subsets
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_113.Uniform

@[expose] public section

namespace DartLean

/-- **`#R_113 = ℵ₀`** (DART `DIM_000003`): countable, and infinite since the normal-form coordinates contain `𝔽₂[X]`. -/
@[dart_ring_fact]
theorem R_113_card_eq : Cardinal.mk R_113 = Cardinal.aleph0 := by
  have : Countable R_113 := P_149_R_113
  have : Infinite R_113 := by
    refine Infinite.of_injective (fun p : Polynomial (ZMod 2) =>
      R_113.coordEquiv.symm ⟨0, 0, p, 0, 0, 0, 0, 0, 0⟩) fun p q h => ?_
    have := congrArg R_113.coordEquiv h
    simpa using congrArg R_113.Coord.g this
  exact Cardinal.mk_eq_aleph0 R_113

namespace R_113

open Polynomial Coord

/-- `Q ∘ coordEquiv : R_113 ↠ 𝔽₂[x]`. -/
noncomputable def chiQ : R_113 →+* Polynomial (ZMod 2) :=
  qqHom.comp coordEquiv.toRingEquiv.toRingHom

theorem chiQ_apply (x : R_113) : chiQ x = qq (coordEquiv x) := rfl

theorem chiQ_surjective : Function.Surjective chiQ := fun p =>
  ⟨coordEquiv.symm (A2fun p), by rw [chiQ_apply, AlgEquiv.apply_symm_apply, qq_A2fun]⟩

end R_113

open R_113 Coord in
/-- **`DIM_000001` for `RING_000113`: classical Krull dimension `1`.**  `Q : R_113 ↠ 𝔽₂[x]` has
kernel the prime radical (`R_113_mem_primeRadical_iff`), so it lies in every prime and
`Q` identifies the prime spectra; `𝔽₂[x]` has Krull dimension `1`. -/
@[dart_ring_fact]
theorem R_113_krullDim_eq : ringClassicalKrullDim R_113 = 1 := by
  rw [ringClassicalKrullDim_eq_of_surjective chiQ chiQ_surjective fun P hP x hx =>
    mem_primeRadical.mp ((R_113_mem_primeRadical_iff x).mpr hx) P hP]
  exact ringClassicalKrullDim_polynomial_divisionRing (ZMod 2)

open R_113 Coord GlobalDimNonReduced in
/-- **`DIM_000005` for `RING_000113`: weak global dimension `∞`.**  A loop for left modules:
with `χ = Q : R_113 ↠ 𝔽₂[x]` and `v = a₀`, the kernel `N = ker Q` kills `a₀` from the left
(`N a₀ = 0`), `a₀ ∉ a₀ N` (the `a₀`-coordinate `g` of `a₀ n` is `f₀(n) = 0`), and the
`g`-coordinate is a left `R`-linear map `N → 𝔽₂[x]` (`g(r n) = Q(r) g(n)` since `f₀(n) = 0`)
sending `a₀ ↦ 1`. -/
@[dart_ring_fact]
theorem R_113_weakGlobalDim_eq : weakGlobalDim R_113 = ⊤ := by
  have hf0 : ∀ a : R_113, chiQ a = 0 → (coordEquiv a).f0 = 0 := fun a h => f0_eq_zero_of_qq h
  set v : R_113 := coordEquiv.symm (gen 0) with hv
  have hcv : coordEquiv v = gen 0 := by simp [hv]
  have hvχ : chiQ v = 0 := by rw [chiQ_apply, hcv]; simp [gen, qq]
  let β : RingHom.ker chiQ →+ Polynomial (ZMod 2) :=
    { toFun := fun x => (coordEquiv x.val).g
      map_zero' := by simp
      map_add' := fun x y => by simp }
  refine weakGlobalDim_eq_top_of_loop_char' chiQ chiQ_surjective hvχ ?_ ?_ β ?_ ?_
  · intro a ha
    apply coordEquiv.injective
    have h0 := hf0 a ha
    have hq : qq (coordEquiv a) = 0 := ha
    rw [map_mul, hcv, map_zero]
    ext : 1 <;> simp [gen, hq, h0, tau, r0]
  · intro a ha h
    have h0 := hf0 a ha
    have := congrArg (fun y => (coordEquiv y).g) h
    simp only [map_mul, hcv, mul_g] at this
    simp [gen, qq, h0] at this
  · intro r x
    have h0 := hf0 x.val x.property
    change (coordEquiv (r * x.val)).g = chiQ r * (coordEquiv x.val).g
    rw [map_mul, mul_g, h0, chiQ_apply]
    simp
  · change (coordEquiv v).g = 1
    rw [hcv]; simp [gen]

open R_113 GlobalDimNonReduced in
/-- **`DIM_000004` (left) for `RING_000113`: global dimension `∞`** (`gl.dim ≥ w.gl.dim`). -/
@[dart_ring_fact]
theorem R_113_globalDimension_eq : globalDimension.{0} R_113 = ⊤ :=
  globalDimension_eq_top_of_weakGlobalDim_eq_top R_113_weakGlobalDim_eq

namespace R_113

open Coord MulOpposite

/-- `f₀ ∘ coordEquiv`, as a ring map out of `R_113ᵐᵒᵖ` (the target `𝔽₂` is commutative). -/
noncomputable def chiOp : R_113ᵐᵒᵖ →+* ZMod 2 where
  toFun x := (coordEquiv x.unop).f0
  map_one' := by simp
  map_mul' x y := by simp [mul_comm]
  map_zero' := by simp
  map_add' x y := by simp

theorem chiOp_apply (x : R_113ᵐᵒᵖ) : chiOp x = (coordEquiv x.unop).f0 := rfl

end R_113

open R_113 Coord MulOpposite GlobalDimNonReduced in
/-- **`DIM_000004` (right) for `RING_000113`: global dimension `∞`.**  A loop for right
modules: with `χ = f₀` and `v = b₀`, `b₀ n = f₀(n) b₀ = 0` for `n ∈ ker f₀` (`gen4_mul_eq`),
`n b₀ ≠ b₀` (its `r₀`-coordinate is `f₀(n) = 0`), and `r₀` (the constant `b₀`-coefficient) is a
right `R`-linear map `ker f₀ → 𝔽₂` with `r₀(b₀) = 1`. -/
@[dart_ring_fact]
theorem R_113_globalDimension_op_eq : globalDimension.{0} R_113ᵐᵒᵖ = ⊤ := by
  refine globalDimension_eq_top_of_weakGlobalDim_eq_top ?_
  have hsurj : Function.Surjective chiOp := fun c =>
    ⟨op (algebraMap (ZMod 2) R_113 c), by simp [chiOp_apply, Algebra.algebraMap_eq_smul_one]⟩
  set v : R_113ᵐᵒᵖ := op (coordEquiv.symm (gen 4)) with hv
  have hcv : coordEquiv v.unop = gen 4 := by simp [hv]
  have hvχ : chiOp v = 0 := by rw [chiOp_apply, hcv]; rfl
  let β : RingHom.ker chiOp →+ ZMod 2 :=
    { toFun := fun x => r0 (coordEquiv x.val.unop)
      map_zero' := by simp [r0]
      map_add' := fun x y => by simp [r0] }
  refine weakGlobalDim_eq_top_of_loop_char' chiOp hsurj hvχ ?_ ?_ β ?_ ?_
  · intro a ha
    have h0 : (coordEquiv a.unop).f0 = 0 := ha
    apply MulOpposite.unop_injective
    apply coordEquiv.injective
    rw [unop_mul, map_mul, hcv, gen4_mul_eq, h0]
    simp
  · intro a ha h
    have h0 : (coordEquiv a.unop).f0 = 0 := ha
    have := congrArg (fun y : R_113ᵐᵒᵖ => r0 (coordEquiv y.unop)) h
    have hq : (qq (coordEquiv a.unop)).coeff 0 = 0 := by rw [qq_coeff_zero, h0]
    simp only [unop_mul, map_mul, hcv, r0, mul_n0, Polynomial.coeff_add,
      Polynomial.mul_coeff_zero, hq, zero_mul, Polynomial.coeff_X_zero] at this
    simp [gen] at this
  · intro r x
    have h0 : (coordEquiv x.val.unop).f0 = 0 := x.property
    change r0 (coordEquiv (x.val.unop * r.unop)) = chiOp r * r0 (coordEquiv x.val.unop)
    have hq : (qq (coordEquiv x.val.unop)).coeff 0 = 0 := by rw [qq_coeff_zero, h0]
    rw [map_mul, chiOp_apply]
    simp only [r0, mul_n0, Polynomial.coeff_add, Polynomial.mul_coeff_zero, hq, zero_mul,
      zero_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]
  · change r0 (coordEquiv v.unop) = 1
    rw [hcv]; simp [gen, r0]

section
/-- **DART's `DIM_000006` for `RING_000113`**, left: uniform dimension `7`.  (The right uniform
dimension is infinite.) -/
@[dart_ring_fact]
theorem R_113_udim_eq : udim R_113 R_113 = 7 := by
  rw [udim_ringEquiv R_113.coordEquiv.toRingEquiv]
  exact R_113.Coord.udim_eq_seven
end

end DartLean
