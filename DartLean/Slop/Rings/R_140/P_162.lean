module

public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.Rings.R_140.Def

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000140` has an anti-automorphism (`PROP_000162`)

This is DART's headline fact about `RING_000140` — "division ring with an antihomomorphism but no
involution" — and it is Morandi–Sethuraman–Tignol's Proposition 3.4.  Write `Gal(K/ℚ) = ⟨σ, τ⟩`
with `σ³ = τ⁴ = 1` and `τστ⁻¹ = σ⁻¹` (metacyclic of order 12).  Then

  `f(a₀ + a₁ x + a₂ x²) = τ(a₀) + στ(a₁) x + σ²τ(a₂) x²`

is an anti-automorphism of `D = (K/F, σ, 11)`, because `11 ∈ ℚ` is fixed by `τ`.

Here `τ` is the automorphism of `K = F(θ)` that acts on `F = ℚ(α)` by the generator
`ρ : α ↦ (30 + 2α − 7α² + 8α³)/11` of `Gal(F/ℚ)` and **fixes `θ`**.  Since `ρ(√5) = −√5` and
`σθ` is a polynomial in `√5` and `θ`, this gives `τ σ τ⁻¹ = σ²= σ⁻¹` on the nose.

Note that `f` is deliberately *not* `F`-linear (it restricts to `ρ ≠ 1` on the centre `F`), which
is exactly why `RING_000140` has an anti-automorphism while `RING_000156` does not.
-/

/-! ### `ρ`, the generator of `Gal(F₁₄₀/ℚ)` -/

theorem aeval_r1_140 : Polynomial.aeval r1_140 q140 = 0 := by
  simpa only [q140, map_add, map_mul, map_pow, map_ofNat, aeval_X] using r1_140_isRoot

/-- `ρ : α ↦ (30 + 2α − 7α² + 8α³)/11`, a generator of `Gal(F₁₄₀/ℚ) ≅ ℤ/4`. -/
noncomputable def ρ140A : F140 →ₐ[ℚ] F140 :=
  AdjoinRoot.liftAlgHom q140 (Algebra.ofId ℚ F140) r1_140 aeval_r1_140

@[simp] theorem ρ140A_α : ρ140A α140 = r1_140 := AdjoinRoot.liftAlgHom_root _ _ _ _

/-- `ρ(√5) = −√5`: `ρ` restricts to the nontrivial automorphism of the quadratic subfield
`ℚ(√5) ⊆ F₁₄₀`. -/
theorem ρ140A_s : ρ140A s140 = -s140 := by
  rw [s140]
  simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, ρ140A_α]
  rw [r1_140]
  linear_combination (-(2048 / 14641) * α140 ^ 5 + (5376 / 14641) * α140 ^ 4 - (6240 / 14641) * α140 ^ 3 - (10148 / 14641) * α140 ^ 2 + (24584 / 14641) * α140 - (26286 / 14641)) * α140_quartic

/-- `ρ` is onto: `ρ(ρ³α) = α`, so every polynomial in `α` is hit. -/
theorem ρ140A_r3 : ρ140A r3_140 = α140 := by
  rw [r3_140]
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, map_div₀, ρ140A_α]
  rw [r1_140]
  linear_combination (-(2048 / 14641) * α140 ^ 5 + (5376 / 14641) * α140 ^ 4 - (6240 / 14641) * α140 ^ 3 - (2404 / 14641) * α140 ^ 2 + (11032 / 14641) * α140 - (16485 / 14641)) * α140_quartic

theorem ρ140A_surjective : Function.Surjective ρ140A := by
  intro μ
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective (g := q140) μ
  refine ⟨Polynomial.aeval r3_140 q, ?_⟩
  rw [show AdjoinRoot.mk q140 q = Polynomial.aeval α140 q from (AdjoinRoot.aeval_eq q).symm,
    ← Polynomial.aeval_algHom_apply, ρ140A_r3]

/-! ### `τ`, the order-4 element of `Gal(K₁₄₀/ℚ)` -/

/-- `τ`: acts as `ρ` on `F₁₄₀` and fixes `θ`. -/
noncomputable def τ140 : K140 →+* K140 :=
  AdjoinRoot.lift ((algebraMap F140 K140).comp ρ140A.toRingHom) θ140 (by
    simpa only [p140, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat]
      using θ140_cubic)

@[simp] theorem τ140_θ : τ140 θ140 = θ140 := AdjoinRoot.lift_root _

@[simp] theorem τ140_algebraMap (x : F140) :
    τ140 (algebraMap F140 K140 x) = algebraMap F140 K140 (ρ140A x) :=
  AdjoinRoot.lift_of _

theorem τ140_sK : τ140 sK140 = -sK140 := by
  rw [sK140, τ140_algebraMap, ρ140A_s, map_neg]

/-- `τ(σθ) = σ²θ`: this is the metacyclic relation `τστ⁻¹ = σ⁻¹`, read off from `ρ(√5) = −√5`. -/
theorem τ140_g140 : τ140 g140 = G140 := by
  rw [g140_eq, G140]
  simp only [map_add, map_sub, map_mul, map_div₀, map_neg, map_pow, map_one, map_ofNat,
    τ140_sK, τ140_θ]
  ring

theorem τ140_surjective : Function.Surjective τ140 := by
  intro μ
  obtain ⟨x, y, z, rfl⟩ := exists_coords140 μ
  obtain ⟨x', rfl⟩ := ρ140A_surjective x
  obtain ⟨y', rfl⟩ := ρ140A_surjective y
  obtain ⟨z', rfl⟩ := ρ140A_surjective z
  exact ⟨algebraMap F140 K140 x' + algebraMap F140 K140 y' * θ140
      + algebraMap F140 K140 z' * θ140 ^ 2, by
    simp only [map_add, map_mul, map_pow, τ140_algebraMap, τ140_θ]⟩

theorem τ140_injective : Function.Injective τ140 := τ140.injective

theorem τ140_lin (x y z : F140) (t : K140) :
    τ140 (algebraMap F140 K140 x + algebraMap F140 K140 y * t
        + algebraMap F140 K140 z * t ^ 2)
      = algebraMap F140 K140 (ρ140A x) + algebraMap F140 K140 (ρ140A y) * τ140 t
        + algebraMap F140 K140 (ρ140A z) * (τ140 t) ^ 2 := by
  simp only [map_add, map_mul, map_pow, τ140_algebraMap]

/-- **`τ σ = σ² τ`**, i.e. `τ σ τ⁻¹ = σ⁻¹`. -/
theorem τ140_σ140 (a : K140) : τ140 (σ140 a) = σ140 (σ140 (τ140 a)) := by
  obtain ⟨x, y, z, rfl⟩ := exists_coords140 a
  rw [σ140_lin, σ140_θ, τ140_lin, τ140_g140, τ140_lin, τ140_θ, σ140_lin2, σ140_θ, σ140_g140]

/-- `τ σ² = σ τ`. -/
theorem τ140_σ140_sq (a : K140) : τ140 (σ140 (σ140 a)) = σ140 (τ140 a) := by
  rw [τ140_σ140, τ140_σ140]
  exact IsCubeId.σ_cube (σ := σ140) _

/-! ### MST's anti-automorphism -/

/-- `f(a₀ + a₁x + a₂x²) = τ(a₀) + στ(a₁) x + σ²τ(a₂) x²` (MST, Prop. 3.4). -/
noncomputable def antiMap140 (a : Cyclic3 K140 σ140 11) : Cyclic3 K140 σ140 11 :=
  Cyclic3.mk ![τ140 (a.coeff 0), σ140 (τ140 (a.coeff 1)), σ140 (σ140 (τ140 (a.coeff 2)))]

@[simp] theorem antiMap140_coeff_zero (a : Cyclic3 K140 σ140 11) :
    (antiMap140 a).coeff 0 = τ140 (a.coeff 0) := rfl
@[simp] theorem antiMap140_coeff_one (a : Cyclic3 K140 σ140 11) :
    (antiMap140 a).coeff 1 = σ140 (τ140 (a.coeff 1)) := rfl
@[simp] theorem antiMap140_coeff_two (a : Cyclic3 K140 σ140 11) :
    (antiMap140 a).coeff 2 = σ140 (σ140 (τ140 (a.coeff 2))) := rfl

theorem antiMap140_add (a b : Cyclic3 K140 σ140 11) :
    antiMap140 (a + b) = antiMap140 a + antiMap140 b := by
  ext i; fin_cases i <;> simp

theorem antiMap140_zero : antiMap140 0 = 0 := by
  ext i; fin_cases i <;> simp

theorem antiMap140_one : antiMap140 1 = 1 := by
  ext i; fin_cases i <;> simp

/-- **The anti-multiplicativity of `f`.**  The three coordinate identities all come down to
`τσ = σ²τ`, `σ³ = 1`, and `τ(11) = 11`. -/
theorem antiMap140_mul (a b : Cyclic3 K140 σ140 11) :
    antiMap140 (a * b) = antiMap140 b * antiMap140 a := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      antiMap140_coeff_zero, antiMap140_coeff_one, antiMap140_coeff_two,
      Cyclic3.coeff_mul_zero, Cyclic3.coeff_mul_one, Cyclic3.coeff_mul_two,
      map_add, map_mul, map_ofNat, τ140_σ140, IsCubeId.σ_cube] <;>
    ring

theorem antiMap140_injective : Function.Injective antiMap140 := by
  intro a b h
  ext i
  have h0 := congrArg (fun c : Cyclic3 K140 σ140 11 => c.coeff 0) h
  have h1 := congrArg (fun c : Cyclic3 K140 σ140 11 => c.coeff 1) h
  have h2 := congrArg (fun c : Cyclic3 K140 σ140 11 => c.coeff 2) h
  simp only [antiMap140_coeff_zero, antiMap140_coeff_one, antiMap140_coeff_two] at h0 h1 h2
  fin_cases i
  · exact τ140_injective h0
  · exact τ140_injective (σ140.injective h1)
  · exact τ140_injective (σ140.injective (σ140.injective h2))

theorem antiMap140_surjective : Function.Surjective antiMap140 := by
  intro c
  obtain ⟨x0, hx0⟩ := τ140_surjective (c.coeff 0)
  obtain ⟨x1, hx1⟩ := τ140_surjective (σ140 (σ140 (c.coeff 1)))
  obtain ⟨x2, hx2⟩ := τ140_surjective (σ140 (c.coeff 2))
  refine ⟨Cyclic3.mk ![x0, x1, x2], ?_⟩
  ext i
  fin_cases i
  · simpa using hx0
  · change σ140 (τ140 x1) = _
    rw [hx1]
    exact IsCubeId.σ_cube (σ := σ140) _
  · change σ140 (σ140 (τ140 x2)) = _
    rw [hx2]
    exact IsCubeId.σ_cube (σ := σ140) _

/-- `f`, packaged as a ring homomorphism into the opposite ring. -/
noncomputable def antiHom140 : Cyclic3 K140 σ140 11 →+* (Cyclic3 K140 σ140 11)ᵐᵒᵖ where
  toFun a := MulOpposite.op (antiMap140 a)
  map_one' := by rw [antiMap140_one]; rfl
  map_mul' a b := by rw [antiMap140_mul, MulOpposite.op_mul]
  map_zero' := by rw [antiMap140_zero]; rfl
  map_add' a b := by rw [antiMap140_add, MulOpposite.op_add]

theorem antiHom140_bijective : Function.Bijective antiHom140 := by
  constructor
  · intro a b h
    exact antiMap140_injective (MulOpposite.op_injective h)
  · intro c
    obtain ⟨a, ha⟩ := antiMap140_surjective c.unop
    exact ⟨a, by
      change MulOpposite.op (antiMap140 a) = c
      rw [ha]
      rfl⟩

/-- **`PROP_000162` holds for `RING_000140`**, as DART records (citing Morandi–Sethuraman–Tignol):
`RING_000140` has an anti-automorphism.  `P_162` is a `SymmetricRingProperty`, so this covers
`has_on_left = has_on_right = true`. -/
@[dart_ring_property]
theorem P_162_R_140 : P_162 R_140 :=
  ⟨RingEquiv.ofBijective antiHom140 antiHom140_bijective⟩


end DartLean
