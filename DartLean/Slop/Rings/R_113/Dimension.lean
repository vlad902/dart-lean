module

public import DartLean.Slop.Rings.R_113.Subsets
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_113.Uniform

@[expose] public section

namespace DartLean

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

section
/-- **DART's `DIM_000006` for `RING_000113`**, left: uniform dimension `7`.  (The right uniform
dimension is infinite.) -/
@[dart_ring_fact]
theorem R_113_udim_eq : udim R_113 R_113 = 7 := by
  rw [udim_ringEquiv R_113.coordEquiv.toRingEquiv]
  exact R_113.Coord.udim_eq_seven
end

end DartLean
