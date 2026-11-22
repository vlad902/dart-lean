module

public import DartLean.Slop.Rings.R_171.P_144
public import DartLean.Slop.RingProperties.P_67.Meta
public import DartLean.Slop.Rings.R_172.P_163
public import DartLean.Slop.RingProperties.P_70.Meta
public import DartLean.Slop.RingProperties.P_74.Meta

@[expose] public section

/-! # `R_172`: ring-property facts

Proofs of `P_m` facts about `R_172` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

universe u

/-! ### `RING_000172` is left and right Bézout (`PROP_000067`)

`R_172 = End_S(M ⊕ S)` (`S = R_171`, `M = eS`) is *not* isomorphic to `R_172²` (it has IBN,
`P_44_R_172`), but it still maps onto `R_172²` as a left module: `M ⊕ S` contains `S ≅ S⁴`
as a summand, so `(M ⊕ S)²` is a summand of `M ⊕ S`.  Concretely, with the four Cuntz isometries
`z_{ij} = xᵢxⱼ`, `w_{ij} = yⱼyᵢ` of `S` (`w_{ij} z_{kl} = δ_{ik} δ_{jl}`), the endomorphisms

  `αⱼ = [0 0; z_{j0}e z_{j1}]`,  `ρᵢ = [0 e w_{i0}; 0 w_{i1}]`

satisfy `ρᵢ αⱼ = δᵢⱼ` (`rho_mul_alpha`).  Then every two-generator left ideal is principal:
`R a + R b = R (α₀ a + α₁ b)`, since `a = ρ₀ (α₀ a + α₁ b)` and `b = ρ₁ (α₀ a + α₁ b)`.  The right
side follows from the involution `P_163_R_172`. -/

namespace R_172

open R_171 RR_24 R_172.P163

variable (prm : R_171.Param.{u})

/-- `xᵢ xⱼ`. -/
noncomputable def z (i j : Fin 2) : R_171 prm := R_171.x prm i * R_171.x prm j

/-- `yⱼ yᵢ`. -/
noncomputable def w (i j : Fin 2) : R_171 prm := R_171.y prm j * R_171.y prm i

theorem w_mul_z (i j k l : Fin 2) :
    w prm i j * z prm k l = if i = k ∧ j = l then 1 else 0 := by
  have h : w prm i j * z prm k l =
      R_171.y prm j * (R_171.y prm i * R_171.x prm k) * R_171.x prm l := by
    simp only [w, z, mul_assoc]
  rw [h, R_171.y_mul_x]
  by_cases hik : i = k
  · simp only [hik, ite_true, mul_one, R_171.y_mul_x, true_and]
  · simp [hik]

/-- `αⱼ = [0 0; z_{j0}e z_{j1}]`, i.e. `(m, t) ↦ (0, z_{j0} m + z_{j1} t)`. -/
noncomputable def alpha (j : Fin 2) : E prm :=
  mk4 prm 0 0 (z prm j 0 * R_171.e prm) (z prm j 1) (mul_zero _) (mul_zero _)

/-- `ρᵢ = [0 e w_{i0}; 0 w_{i1}]`, i.e. `(m, t) ↦ (e w_{i0} t, w_{i1} t)`. -/
noncomputable def rho (i : Fin 2) : E prm :=
  mk4 prm 0 (R_171.e prm * w prm i 0) 0 (w prm i 1) (mul_zero _)
    (by rw [← mul_assoc, R_171.e_mul_e])

section mk4

variable (a b c d : R_171 prm) (ha : R_171.e prm * a = a) (hb : R_171.e prm * b = b)

theorem A_mk4 : A prm (mk4 prm a b c d ha hb) = a * R_171.e prm := by
  change a * R_171.e prm + b * 0 = _; rw [mul_zero, add_zero]
theorem B_mk4 : B prm (mk4 prm a b c d ha hb) = b := by
  change a * 0 + b * 1 = _; rw [mul_zero, mul_one, zero_add]
theorem C_mk4 : C prm (mk4 prm a b c d ha hb) = c * R_171.e prm := by
  change c * R_171.e prm + d * 0 = _; rw [mul_zero, add_zero]
theorem D_mk4 : D prm (mk4 prm a b c d ha hb) = d := by
  change c * 0 + d * 1 = _; rw [mul_zero, mul_one, zero_add]

end mk4

theorem A_one : A prm (1 : E prm) = R_171.e prm := rfl
theorem B_one : B prm (1 : E prm) = 0 := rfl
theorem C_one : C prm (1 : E prm) = 0 := rfl
theorem D_one : D prm (1 : E prm) = 1 := rfl
theorem A_zero : A prm (0 : E prm) = 0 := rfl
theorem B_zero : B prm (0 : E prm) = 0 := rfl
theorem C_zero : C prm (0 : E prm) = 0 := rfl
theorem D_zero : D prm (0 : E prm) = 0 := rfl

theorem rho_mul_alpha (i j : Fin 2) :
    rho prm i * alpha prm j = if i = j then 1 else 0 := by
  have he := R_171.e_mul_e prm
  apply ext_ABCD prm
  · rw [A_mul, rho, alpha, A_mk4, A_mk4, B_mk4, C_mk4]
    have h : R_171.e prm * w prm i 0 * (z prm j 0 * R_171.e prm * R_171.e prm) =
        R_171.e prm * (w prm i 0 * z prm j 0) * R_171.e prm := by
      simp only [mul_assoc, he]
    simp only [zero_mul, zero_add, mul_zero]
    rw [h, w_mul_z]
    by_cases hij : i = j <;> simp [hij, he, A_one, A_zero]
  · rw [B_mul, rho, alpha, A_mk4, B_mk4, B_mk4, D_mk4]
    simp only [zero_mul, zero_add, mul_zero, mul_assoc]
    rw [w_mul_z]
    by_cases hij : i = j <;> simp [hij, B_one, B_zero]
  · rw [C_mul, rho, alpha, C_mk4, D_mk4, C_mk4, A_mk4]
    have h : w prm i 1 * (z prm j 0 * R_171.e prm * R_171.e prm) =
        w prm i 1 * z prm j 0 * R_171.e prm := by
      simp only [mul_assoc, he]
    simp only [zero_mul, zero_add, mul_zero]
    rw [h, w_mul_z]
    by_cases hij : i = j <;> simp [hij, C_one, C_zero]
  · rw [D_mul, rho, alpha, D_mk4, C_mk4, D_mk4, B_mk4]
    simp only [zero_mul, zero_add, mul_zero]
    rw [w_mul_z]
    by_cases hij : i = j <;> simp [hij, D_one, D_zero]

/-- Every two-generator left ideal of `R_172` is principal. -/
theorem span_pair_isPrincipal (a b : E prm) :
    (Ideal.span {a, b} : Ideal (E prm)).IsPrincipal := by
  refine ⟨⟨alpha prm 0 * a + alpha prm 1 * b, le_antisymm ?_ ?_⟩⟩
  · have h0 : a = rho prm 0 * (alpha prm 0 * a + alpha prm 1 * b) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, rho_mul_alpha, rho_mul_alpha]; simp
    have h1 : b = rho prm 1 * (alpha prm 0 * a + alpha prm 1 * b) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, rho_mul_alpha, rho_mul_alpha]; simp
    have hc := Submodule.mem_span_singleton_self (R := E prm) (alpha prm 0 * a + alpha prm 1 * b)
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · have := Submodule.smul_mem _ (rho prm 0) hc
      rwa [smul_eq_mul, ← h0] at this
    · have := Submodule.smul_mem _ (rho prm 1) hc
      rwa [smul_eq_mul, ← h1] at this
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

end R_172

/-- `RING_000172` is left Bézout. -/
@[dart_ring_property]
theorem P_67_left_R_172 (prm : R_172.Param.{u}) : P_67.left (R_172 prm) :=
  IsBezout.of_span_pair_isPrincipal (R_172.span_pair_isPrincipal prm)

/-- `RING_000172` is right Bézout. -/
@[dart_ring_property]
theorem P_67_right_R_172 (prm : R_172.Param.{u}) : P_67.right (R_172 prm) := by
  obtain ⟨_⟩ := P_163_R_172 prm
  exact P_67.well_defined (starRingEquiv (R := R_172 prm)) (P_67_left_R_172 prm)

end

section

universe u

/-! ### `RING_000172` is left and right hereditary (`PROP_000070`)

`R_172` is Morita equivalent to `R_171` (`RR_24`), hereditary is Morita invariant (`MP_1_P_70`),
and `R_171` is left and right hereditary (`P_70_left_R_171`, `P_70_right_R_171`). -/

/-- `RING_000172` is left hereditary. -/
@[dart_ring_property]
theorem P_70_left_R_172 (prm : R_172.Param.{u}) : P_70.left (R_172 prm) :=
  (RR_24 prm).symm.left_of_MP_1 MP_1_P_70 (P_70_left_R_171 prm)

/-- `RING_000172` is right hereditary. -/
@[dart_ring_property]
theorem P_70_right_R_172 (prm : R_172.Param.{u}) : P_70.right (R_172 prm) :=
  (RR_24 prm).op.symm.left_of_MP_1 MP_1_P_70 (P_70_right_R_171 prm)

end

section

universe u

/-! ### `RING_000172` is left and right primitive (`PROP_000074`)

`R_172` is Morita equivalent to `R_171` (`RR_24`), left primitivity is Morita invariant
(`MP_1_P_74`), and `R_171` is left and right primitive (`P_74_left_R_171`, `P_74_right_R_171`). -/

/-- `RING_000172` is left primitive. -/
@[dart_ring_property]
theorem P_74_left_R_172 (prm : R_172.Param.{u}) : P_74.left (R_172 prm) :=
  (RR_24 prm).symm.left_of_MP_1 MP_1_P_74 (P_74_left_R_171 prm)

/-- `RING_000172` is right primitive. -/
@[dart_ring_property]
theorem P_74_right_R_172 (prm : R_172.Param.{u}) : P_74.right (R_172 prm) :=
  (RR_24 prm).op.symm.left_of_MP_1 MP_1_P_74 (P_74_right_R_171 prm)

end

section

universe u

/-! ### `RING_000172` is compressible (`PROP_000144`)

`R_172 = End_S(eS ⊕ S)` (`S = R_171`) is isomorphic to the corner `hSh` of `S` for
`h = x₀ e y₀ + x₁ y₁` (`R_172.theta`: `φ ↦ Σ xᵢ φᵢⱼ yⱼ`, the entries of `φ` written with the
Cuntz isometries).  Corners of a corner are corners, and in `S` every corner centre is `k·g`
(`R_171.cornerCenter_scalar`), so `R_172` is compressible (`P_144_of_ringEquiv_corner`).
-/

section General

variable {k R T : Type*} [Field k] [Ring R] [Ring T] [Algebra k T]

/-- If `R ≅ hTh` and every corner centre of `T` is scalar, then `R` is compressible. -/
theorem P_144_of_ringEquiv_corner {h : T} (hh : IsIdempotentElem h) (Θ : R ≃+* hh.Corner)
    (H : ∀ g : T, IsIdempotentElem g → ∀ c ∈ cornerCenter g, ∃ r : k, c = r • g) :
    P_144 R := by
  intro G hG
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter hG)
  rintro c ⟨⟨s, rfl⟩, hcomm⟩
  have vmul : ∀ a b : hh.Corner, (a * b).val = a.val * b.val := fun _ _ => rfl
  set G' : T := (Θ G).val
  have hG' : IsIdempotentElem G' := by
    change (Θ G).val * (Θ G).val = (Θ G).val
    rw [← vmul, ← map_mul, hG.eq]
  have hhG : h * G' = G' := Corner.mul_val hh _
  have hGh : G' * h = G' := Corner.val_mul hh _
  have hc' : (Θ (G * s * G)).val ∈ cornerCenter G' := by
    refine ⟨⟨(Θ s).val, ?_⟩, ?_⟩
    · change G' * (Θ s).val * G' = _
      rw [map_mul, map_mul, vmul, vmul]
    rintro _ ⟨t, rfl⟩
    have ht : G' * t * G' = (Θ (G * Θ.symm (Corner.proj hh t) * G)).val := by
      rw [map_mul, map_mul, vmul, vmul, RingEquiv.apply_symm_apply, Corner.proj_val]
      rw [show G' * (h * t * h) * G' = (G' * h) * t * (h * G') by simp only [mul_assoc], hGh, hhG]
    change (Θ (G * s * G)).val * (G' * t * G') = (G' * t * G') * (Θ (G * s * G)).val
    rw [ht, ← vmul, ← vmul, ← map_mul, ← map_mul]
    exact congrArg (fun x => (Θ x).val) (hcomm _ ⟨_, rfl⟩)
  obtain ⟨r, hr⟩ := H G' hG' _ hc'
  -- the central element `Θ⁻¹(r h)`
  have hrh : r • h ∈ Subsemigroup.corner h := by
    rw [Subsemigroup.mem_corner_iff hh]
    exact ⟨by rw [mul_smul_comm, hh.eq], by rw [smul_mul_assoc, hh.eq]⟩
  set z : R := Θ.symm ⟨r • h, hrh⟩
  have hΘz : Θ z = ⟨r • h, hrh⟩ := Θ.apply_symm_apply _
  have hz : z ∈ Set.center R := by
    rw [Semigroup.mem_center_iff]
    intro w
    apply Θ.injective
    refine Subtype.ext ?_
    rw [map_mul, map_mul, vmul, vmul, hΘz]
    change (Θ w).val * (r • h) = (r • h) * (Θ w).val
    rw [mul_smul_comm, smul_mul_assoc, Corner.val_mul hh, Corner.mul_val hh]
  refine ⟨z, hz, Θ.injective (Subtype.ext ?_)⟩
  rw [map_mul, map_mul, vmul, vmul, hΘz]
  change G' * (r • h) * G' = (Θ (G * s * G)).val
  rw [hr, mul_smul_comm, smul_mul_assoc, hGh, hG'.eq]

end General

namespace R_172

open R_171 RR_24 R_172.P163 R_172

variable (prm : R_171.Param.{u})

local notation "xx" => R_171.x prm
local notation "yy" => R_171.y prm
local notation "ee" => R_171.e prm

/-- `Σ xᵢ φᵢⱼ yⱼ`. -/
noncomputable def T (φ : E prm) : R_171 prm :=
  xx 0 * A prm φ * yy 0 + xx 0 * B prm φ * yy 1 + xx 1 * C prm φ * yy 0 + xx 1 * D prm φ * yy 1

theorem T_add (φ ψ : E prm) : T prm (φ + ψ) = T prm φ + T prm ψ := by
  simp only [T, A_add, B_add, C_add, D_add, mul_add, add_mul]; abel

theorem T_mul (φ ψ : E prm) : T prm (φ * ψ) = T prm φ * T prm ψ := by
  simp only [T, A_mul, B_mul, C_mul, D_mul, mul_add, add_mul, mul_assoc, R_171.Cop.yx]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_add, add_zero, mul_zero]
  abel

theorem T_injective : Function.Injective (T prm) := by
  intro φ ψ h
  have key : ∀ i j : Fin 2, ∀ φ : E prm, yy i * (T prm φ * xx j) =
      ![![A prm φ, B prm φ], ![C prm φ, D prm φ]] i j := by
    intro i j φ
    fin_cases i <;> fin_cases j <;>
      simp [T, mul_add, add_mul, mul_assoc, R_171.Cop.yx, R_171.y_mul_x]
  apply ext_ABCD prm
  · simpa using (key 0 0 φ).symm.trans (h ▸ key 0 0 ψ)
  · simpa using (key 0 1 φ).symm.trans (h ▸ key 0 1 ψ)
  · simpa using (key 1 0 φ).symm.trans (h ▸ key 1 0 ψ)
  · simpa using (key 1 1 φ).symm.trans (h ▸ key 1 1 ψ)

theorem T_zero : T prm 0 = 0 := by simp [T, A_zero, B_zero, C_zero, D_zero]

theorem T_one : T prm 1 = xx 0 * ee * yy 0 + xx 1 * yy 1 := by
  simp [T, A_one, B_one, C_one, D_one]

/-- `h = x₀ e y₀ + x₁ y₁`, the image of `1`. -/
theorem h_idem : IsIdempotentElem (T prm 1) := by
  change T prm 1 * T prm 1 = T prm 1
  rw [← T_mul, one_mul]

theorem T_mem (φ : E prm) : T prm φ ∈ Subsemigroup.corner (T prm 1) := by
  rw [Subsemigroup.mem_corner_iff (h_idem prm)]
  exact ⟨by rw [← T_mul, one_mul], by rw [← T_mul, mul_one]⟩

/-- `R_172 → hSh`, `φ ↦ Σ xᵢ φᵢⱼ yⱼ`. -/
noncomputable def thetaHom : E prm →+* (h_idem prm).Corner where
  toFun φ := ⟨T prm φ, T_mem prm φ⟩
  map_one' := rfl
  map_mul' φ ψ := Subtype.ext (T_mul prm φ ψ)
  map_zero' := Subtype.ext (T_zero prm)
  map_add' φ ψ := Subtype.ext (T_add prm φ ψ)

theorem thetaHom_surjective : Function.Surjective (thetaHom prm) := by
  rintro ⟨s, hs⟩
  obtain ⟨hhs, hsh⟩ := (Subsemigroup.mem_corner_iff (h_idem prm)).1 hs
  have hy0 : yy 0 * T prm 1 = ee * yy 0 := by
    rw [T_one]; simp only [mul_add, ← mul_assoc, R_171.y_mul_x]; simp
  have hy1 : yy 1 * T prm 1 = yy 1 := by
    rw [T_one]; simp only [mul_add, ← mul_assoc, R_171.y_mul_x]; simp
  have hx0 : T prm 1 * xx 0 = xx 0 * ee := by
    rw [T_one]; simp only [add_mul, mul_assoc, R_171.y_mul_x]; simp
  have hx1 : T prm 1 * xx 1 = xx 1 := by
    rw [T_one]; simp only [add_mul, mul_assoc, R_171.y_mul_x]; simp
  have ha : ee * (yy 0 * s * xx 0) = yy 0 * s * xx 0 := by
    rw [← mul_assoc, ← mul_assoc, ← hy0, mul_assoc (yy 0), hhs]
  have hb : ee * (yy 0 * s * xx 1) = yy 0 * s * xx 1 := by
    rw [← mul_assoc, ← mul_assoc, ← hy0, mul_assoc (yy 0), hhs]
  have hsx0 : s * xx 0 * ee = s * xx 0 := by
    rw [mul_assoc, ← hx0, ← mul_assoc, hsh]
  refine ⟨mk4 prm (yy 0 * s * xx 0) (yy 0 * s * xx 1) (yy 1 * s * xx 0) (yy 1 * s * xx 1) ha hb,
    Subtype.ext ?_⟩
  change T prm _ = s
  simp only [T, A_mk4, B_mk4, C_mk4, D_mk4]
  rw [mul_assoc (yy 0 * s), mul_assoc (yy 1 * s), mul_assoc (yy 0), mul_assoc (yy 1),
    ← mul_assoc s, hsx0]
  have hxy := R_171.x_mul_y_add prm
  calc xx 0 * (yy 0 * (s * xx 0)) * yy 0 + xx 0 * (yy 0 * s * xx 1) * yy 1 +
        xx 1 * (yy 1 * (s * xx 0)) * yy 0 + xx 1 * (yy 1 * s * xx 1) * yy 1
      = (xx 0 * yy 0 + xx 1 * yy 1) * s * (xx 0 * yy 0 + xx 1 * yy 1) := by noncomm_ring
    _ = s := by rw [hxy, one_mul, mul_one]

/-- **`R_172 ≅ hSh`** for `h = x₀ e y₀ + x₁ y₁ ∈ S = R_171`. -/
noncomputable def theta : E prm ≃+* (h_idem prm).Corner :=
  RingEquiv.ofBijective (thetaHom prm)
    ⟨fun _ _ h => T_injective prm (congrArg Subtype.val h), thetaHom_surjective prm⟩

end R_172

/-- **`RING_000172` is compressible**: `R_172` is a corner `hSh` of `S = R_171`, whose corner
centres are all scalar (`R_171.cornerCenter_scalar`). -/
@[dart_ring_property]
theorem P_144_R_172 (prm : R_172.Param.{u}) : P_144 (R_172 prm) :=
  P_144_of_ringEquiv_corner (k := R_171.K prm) (R_172.h_idem prm) (R_172.theta prm)
    (R_171.cornerCenter_scalar prm)

end

end DartLean
