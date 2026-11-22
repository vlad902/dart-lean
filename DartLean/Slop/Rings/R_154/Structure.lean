module

public import DartLean.Slop.Rings.R_154.P_163

@[expose] public section

namespace DartLean

section

open Complex Matrix


/-- `1/(2-i) ∈ ℚ(i)`, but not in `V₁ = ℤ[i]_(2-i)`. -/
noncomputable def invPi_154 : ℂ := ((piGauss : GaussianInt) : ℂ)⁻¹

theorem piGauss_ne_zero_C : ((piGauss : GaussianInt) : ℂ) ≠ 0 := by
  intro h
  have := GaussianInt.toComplex_eq_zero.mp h
  exact absurd this (by decide)

theorem invPi_154_mul : invPi_154 * ((piGauss : GaussianInt) : ℂ) = ((1 : GaussianInt) : ℂ) := by
  rw [invPi_154, inv_mul_cancel₀ piGauss_ne_zero_C]
  simp

theorem invPi_154_mem_GaussRat : invPi_154 ∈ GaussRat :=
  ⟨1, piGauss, by decide, invPi_154_mul⟩

theorem invPi_154_notMem_V₁ : invPi_154 ∉ V₁ :=
  notMem_gaussLoc prime_piGauss dvd_rfl
    (fun h => prime_piGauss.not_isUnit (isUnit_of_dvd_one h)) invPi_154_mul

/-- The strictly-upper-triangular element `[[0, 1/(2-i)], [0, 0]]` of `R'`. -/
noncomputable def u_154Sub : R_154Sub :=
  ⟨R_154.elem 0 invPi_154, R_154.elem_mem (Subring.zero_mem _) invPi_154_mem_GaussRat⟩

/-- Its class in `R_154 = R' ⧸ I`. -/
noncomputable def u_154 : R_154 := R_154.mk u_154Sub

theorem u_154_ne_zero : u_154 ≠ 0 := by
  intro h
  have hrel : R_154Ideal.ringCon u_154Sub 0 := (RingCon.eq _).mp h
  rw [TwoSidedIdeal.rel_iff, sub_zero] at hrel
  rw [R_154Ideal, TwoSidedIdeal.mem_mk'] at hrel
  have h01 : (u_154Sub : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = invPi_154 := by
    simp [u_154Sub, R_154.elem]
  have h2 : (u_154Sub : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ∈ V₁ := hrel.2
  rw [h01] at h2
  exact invPi_154_notMem_V₁ h2

end


open Complex

namespace R_154

/-! # The left-ideal structure of `RING_000154`

Writing an element of `R_154` as a pair `(α, v)` with `α ∈ V = V₁ ∩ V₂` and `v ∈ ℚ(i)/V₁`
(multiplication `(α, v)(β, w) = (αβ, ᾱw + vβ)`), the ring has an obvious two-sided ideal

`M = {(0, v)} = ker (α-part) ≅ ℚ(i)/V₁`,

and the whole left-ideal lattice is organised by **one dichotomy**: a left ideal either sits
inside `M` or contains `M` (`le_Mideal_or_Mideal_le`).  The reason is that `M` is *divisible*
under the right action: for `α ≠ 0` and any `v`, `(0, v/α)·(α, u) = (0, v)`, so a single element
with nonzero `α`-part already drags the whole of `M` into the left ideal it generates.

That dichotomy is what makes `RING_000154` duo (`P_84`) and uniform (`P_105`). -/

/-- The `α`-part, as a ring homomorphism `R' →+* V`. -/
def alphaSubHom : R_154Sub →+* Vcap where
  toFun x := ⟨alpha x, alpha_mem x⟩
  map_one' := Subtype.ext alpha_one
  map_mul' x y := Subtype.ext (alpha_mul x y)
  map_zero' := Subtype.ext alpha_zero
  map_add' x y := Subtype.ext (alpha_add x y)

theorem alphaSubHom_le_ker : R_154Ideal.ringCon ≤ RingCon.ker alphaSubHom := by
  intro x y hxy
  change alphaSubHom x = alphaSubHom y
  rw [TwoSidedIdeal.rel_iff, mem_ideal_iff] at hxy
  have h := hxy.1
  rw [alpha_sub] at h
  exact Subtype.ext (sub_eq_zero.mp h)

/-- The `α`-part of `R_154`, as a ring homomorphism onto `V`. -/
def alphaHom : R_154 →+* Vcap := R_154Ideal.ringCon.lift alphaSubHom alphaSubHom_le_ker

theorem alphaHom_mk (x : R_154Sub) : alphaHom (mk x) = ⟨alpha x, alpha_mem x⟩ :=
  RingCon.lift_mk' alphaSubHom_le_ker x

/-- **`M`**: the two-sided ideal `{(0, v)}` of `R_154`, the kernel of the `α`-part. -/
def Mideal : Ideal R_154 := RingHom.ker alphaHom

theorem mem_Mideal_mk {x : R_154Sub} : mk x ∈ Mideal ↔ alpha x = 0 := by
  rw [Mideal, RingHom.mem_ker, alphaHom_mk, Subtype.ext_iff]
  simp

/-- `mk x = 0` exactly when the matrix `x` lies in the defining ideal. -/
theorem mk_eq_zero_iff {x : R_154Sub} : mk x = 0 ↔ alpha x = 0 ∧ vee x ∈ V₁ := by
  rw [← mem_ideal_iff]
  constructor
  · intro h
    have hrel : R_154Ideal.ringCon x 0 := (RingCon.eq _).mp h
    rwa [TwoSidedIdeal.rel_iff, sub_zero] at hrel
  · intro h
    refine (RingCon.eq (c := R_154Ideal.ringCon)).mpr ?_
    rwa [TwoSidedIdeal.rel_iff, sub_zero]

theorem mk_eq_mk_iff {x y : R_154Sub} : mk x = mk y ↔ alpha x = alpha y ∧ vee x - vee y ∈ V₁ := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, alpha_sub, vee_sub, sub_eq_zero]

/-- The "diagonal" element `(γ, 0)` of `R_154`. -/
def diag (γ : ↥Vcap) : R_154 := mk ⟨elem γ 0, elem_mem γ.property (Subring.zero_mem _)⟩

@[simp] theorem alphaHom_diag (γ : ↥Vcap) : alphaHom (diag γ) = γ := by
  rw [diag, alphaHom_mk]
  exact Subtype.ext (elem_apply_11 _ _)

theorem alphaHom_surjective : Function.Surjective alphaHom := fun γ => ⟨diag γ, alphaHom_diag γ⟩

/-- **`M` is divisible from the right by any nonzero `α`.**  A left ideal containing an element
whose `α`-part is nonzero contains all of `M`. -/
theorem Mideal_le_of_alpha_ne {L : Ideal R_154} {y : R_154Sub} (hy : mk y ∈ L)
    (hα : alpha y ≠ 0) : Mideal ≤ L := by
  rintro w hw
  obtain ⟨u, rfl⟩ := mk_surjective w
  rw [mem_Mideal_mk] at hw
  have hαg : alpha y ∈ GaussRat := Vcap_le_GaussRat (alpha_mem y)
  have ht : vee u * (alpha y)⁻¹ ∈ GaussRat :=
    Subring.mul_mem _ (vee_mem u) (inv_mem_GaussRat hαg hα)
  set s : R_154Sub := ⟨elem 0 (vee u * (alpha y)⁻¹), elem_mem (Subring.zero_mem _) ht⟩ with hs
  have hαs : alpha s = 0 := elem_apply_11 _ _
  have hvs : vee s = vee u * (alpha y)⁻¹ := elem_apply_01 _ _
  have hsy : s * y = u := by
    refine ext_coords ?_ ?_
    · rw [alpha_mul, hαs, zero_mul, hw]
    · rw [vee_mul, hαs, map_zero, zero_mul, zero_add, hvs, inv_mul_cancel_right₀ hα]
  have hprod : mk s * mk y = mk u := by rw [← map_mul, hsy]
  rw [← hprod]
  exact Ideal.mul_mem_left _ _ hy

/-- **The dichotomy**: every left ideal of `R_154` is comparable with `M`. -/
theorem le_Mideal_or_Mideal_le (L : Ideal R_154) : L ≤ Mideal ∨ Mideal ≤ L := by
  by_cases h : ∀ z ∈ L, z ∈ Mideal
  · exact Or.inl h
  · push Not at h
    obtain ⟨z, hz, hzM⟩ := h
    obtain ⟨y, rfl⟩ := mk_surjective z
    exact Or.inr (Mideal_le_of_alpha_ne hz fun hc => hzM (mem_Mideal_mk.mpr hc))

theorem u_154_mem_Mideal : u_154 ∈ Mideal := by
  rw [u_154, mem_Mideal_mk]
  exact elem_apply_11 _ _

theorem Mideal_ne_bot : Mideal ≠ ⊥ := fun h => u_154_ne_zero
  ((Submodule.mem_bot _).mp (h ▸ u_154_mem_Mideal))

end R_154

end DartLean
