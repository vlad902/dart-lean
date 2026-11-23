module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.RingTheory.LocalRing.Defs

@[expose] public section

/-! # `𝔽₂[G]` for a group that is elementary abelian modulo a central involution

Let `G` be a group with a central element `z`, `z² = 1`, such that every square lies in
`{1, z}` and every commutator lies in `{1, z}` — i.e. `G/⟨z⟩` is an elementary abelian
`2`-group.  `Q₈` and `D₄` (both with `z` the central involution, `G/⟨z⟩ ≅ C₂ × C₂`) are the
examples used in this repo (`R_25 = 𝔽₂[Q₈]`, `R_218 = 𝔽₂[D₄]`).  The data is bundled as
`CentralInvolutionData G`.

The argument is elementary and avoids the usual induction on `|G|`.  Put `τ := 1 + z ∈ 𝔽₂[G]`.
Then `τ` is central with `τ² = 0`; `xy + yx ∈ τ·𝔽₂[G]` for all `x y` (commutators lie in
`{1, z}`); and `x² = ε(x) + τw` for some `w` (squares lie in `{1, z}`), where
`ε : 𝔽₂[G] → 𝔽₂` is the augmentation.  Hence `ε x = 0 ⟹ x⁴ = (τw)² = 0`, so the augmentation
ideal is nil, and:

* `isUnit_iff_aug`, `isNilpotent_iff_aug`: units are `ε ≠ 0`, nilpotents are `ε = 0`;
* `isLocalRing`, `jacobson_eq_augIdeal`: `𝔽₂[G]` is local with radical `ker ε`;
* `isIdempotentElem_iff`: the only idempotents are `0` and `1`. -/

namespace DartLean

namespace GroupAlgebraF2

open MonoidAlgebra

/-- A central element `z` of `G` with `z² = 1` such that `G/⟨z⟩` is an elementary abelian
`2`-group: all squares and all commutators lie in `{1, z}`. -/
structure CentralInvolutionData (G : Type*) [Group G] where
  /-- The central involution. -/
  z : G
  z_mul_comm : ∀ g : G, z * g = g * z
  z_mul_z : z * z = 1
  mul_self_cases : ∀ g : G, g * g = 1 ∨ g * g = z
  mul_comm_cases : ∀ g h : G, h * g = g * h ∨ h * g = g * h * z

variable {G : Type*} [Group G]

/-- Characteristic two. -/
theorem add_self (x : MonoidAlgebra (ZMod 2) G) : x + x = 0 := by
  have h : ((2 : ℕ) : ZMod 2) • x = (2 : ℕ) • x := Nat.cast_smul_eq_nsmul _ _ _
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_smul, two_nsmul] at h
  exact h.symm

/-! ### The augmentation -/

variable (G) in
/-- The augmentation map `ε : 𝔽₂[G] → 𝔽₂`, sending every group element to `1`. -/
noncomputable def aug : MonoidAlgebra (ZMod 2) G →ₐ[ZMod 2] ZMod 2 :=
  MonoidAlgebra.lift (ZMod 2) (ZMod 2) G 1

theorem aug_apply (x : MonoidAlgebra (ZMod 2) G) : aug G x = x.coeff.sum fun _ c => c := by
  simp [aug, MonoidAlgebra.lift_apply']

@[simp] theorem aug_single (m : G) (c : ZMod 2) :
    aug G (single m c : MonoidAlgebra (ZMod 2) G) = c := by simp [aug]

theorem sq_mul_self : ∀ r : ZMod 2, r * r = r := by decide

variable (G) in
/-- The augmentation ideal `ker ε`. -/
noncomputable def augIdeal : Ideal (MonoidAlgebra (ZMod 2) G) :=
  RingHom.ker (aug G : MonoidAlgebra (ZMod 2) G →+* ZMod 2)

theorem mem_augIdeal {x : MonoidAlgebra (ZMod 2) G} : x ∈ augIdeal G ↔ aug G x = 0 :=
  RingHom.mem_ker

/-! ### The central square-zero element `τ = 1 + z` -/

variable (D : CentralInvolutionData G)
include D

/-- The central square-zero element `1 + z`. -/
noncomputable def τ : MonoidAlgebra (ZMod 2) G := 1 + single D.z 1

theorem τ_commute (x : MonoidAlgebra (ZMod 2) G) : Commute (τ D) x :=
  (Commute.one_left x).add_left
    (single_commute (fun m' => D.z_mul_comm m') (fun _ => Commute.all _ _) x)

theorem τ_mul_τ : τ D * τ D = 0 := by
  have hs : (single D.z 1 : MonoidAlgebra (ZMod 2) G) * single D.z 1 = 1 := by
    rw [single_mul_single, D.z_mul_z, mul_one]; rfl
  have : τ D * τ D = (1 + single D.z 1) + (1 + single D.z (1 : ZMod 2)) := by
    simp only [τ, add_mul, mul_add, one_mul, mul_one, hs]
    abel
  rw [this, add_self]

/-- `divτ w` says that `w` is a multiple of `τ`. -/
def divτ (w : MonoidAlgebra (ZMod 2) G) : Prop := ∃ v, w = τ D * v

theorem divτ_zero : divτ D 0 := ⟨0, (mul_zero _).symm⟩

theorem divτ_add {w₁ w₂ : MonoidAlgebra (ZMod 2) G} (h₁ : divτ D w₁) (h₂ : divτ D w₂) :
    divτ D (w₁ + w₂) := by
  obtain ⟨v₁, rfl⟩ := h₁
  obtain ⟨v₂, rfl⟩ := h₂
  exact ⟨v₁ + v₂, (mul_add ..).symm⟩

theorem divτ_smul (r : ZMod 2) {w : MonoidAlgebra (ZMod 2) G} (h : divτ D w) :
    divτ D (r • w) := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨r • v, (mul_smul_comm ..).symm⟩

private theorem divτ_of_mul_add_mul (m : G) (y : MonoidAlgebra (ZMod 2) G) :
    divτ D (of (ZMod 2) G m * y + y * of (ZMod 2) G m) := by
  induction y using MonoidAlgebra.induction_on with
  | of n =>
      simp only [of_apply, single_mul_single, mul_one]
      rcases D.mul_comm_cases m n with h | h
      · rw [h, add_self]; exact divτ_zero D
      · refine ⟨single (m * n) 1, ?_⟩
        rw [h, (τ_commute D _).eq, τ, mul_add, mul_one, single_mul_single, mul_one]
  | add y₁ y₂ h₁ h₂ =>
      have e : of (ZMod 2) G m * (y₁ + y₂) + (y₁ + y₂) * of (ZMod 2) G m =
          (of (ZMod 2) G m * y₁ + y₁ * of (ZMod 2) G m) +
          (of (ZMod 2) G m * y₂ + y₂ * of (ZMod 2) G m) := by
        noncomm_ring
      rw [e]; exact divτ_add D h₁ h₂
  | smul r y h =>
      have e : of (ZMod 2) G m * (r • y) + (r • y) * of (ZMod 2) G m =
          r • (of (ZMod 2) G m * y + y * of (ZMod 2) G m) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_add]
      rw [e]; exact divτ_smul D r h

/-- `G` is abelian modulo `z`, so `xy + yx` is always a multiple of `τ = 1 + z`. -/
theorem divτ_mul_add_mul (x y : MonoidAlgebra (ZMod 2) G) : divτ D (x * y + y * x) := by
  induction x using MonoidAlgebra.induction_on with
  | of m => exact divτ_of_mul_add_mul D m y
  | add x₁ x₂ h₁ h₂ =>
      have e : (x₁ + x₂) * y + y * (x₁ + x₂) = (x₁ * y + y * x₁) + (x₂ * y + y * x₂) := by
        noncomm_ring
      rw [e]; exact divτ_add D h₁ h₂
  | smul r x h =>
      have e : (r • x) * y + y * (r • x) = r • (x * y + y * x) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_add]
      rw [e]; exact divτ_smul D r h

/-- Modulo `τ · 𝔽₂[G]`, squaring is the augmentation: this is the Frobenius on the commutative
quotient `𝔽₂[G/⟨z⟩]`, whose group has exponent `2`. -/
theorem sq_eq (x : MonoidAlgebra (ZMod 2) G) : ∃ w, x * x = aug G x • (1 : MonoidAlgebra (ZMod 2) G) + τ D * w := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
      rcases D.mul_self_cases m with h | h
      · refine ⟨0, ?_⟩
        rw [of_apply, single_mul_single, mul_one, h, aug_single, mul_zero, add_zero, one_smul]
        rfl
      · refine ⟨1, ?_⟩
        rw [of_apply, single_mul_single, mul_one, h, aug_single, mul_one, one_smul, τ,
          ← add_assoc, add_self, zero_add]
  | add x y hx hy =>
      obtain ⟨w₁, h₁⟩ := hx
      obtain ⟨w₂, h₂⟩ := hy
      obtain ⟨w₃, h₃⟩ := divτ_mul_add_mul D x y
      refine ⟨w₁ + w₂ + w₃, ?_⟩
      have e : (x + y) * (x + y) = x * x + y * y + (x * y + y * x) := by noncomm_ring
      rw [e, h₁, h₂, h₃, map_add, add_smul, mul_add, mul_add]
      abel
  | smul r x hx =>
      obtain ⟨w, h⟩ := hx
      refine ⟨r • w, ?_⟩
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq_mul_self, h, map_smul, smul_add, smul_smul,
        mul_smul_comm, smul_eq_mul]

theorem pow_four_eq_zero {x : MonoidAlgebra (ZMod 2) G} (h : aug G x = 0) : x ^ 4 = 0 := by
  obtain ⟨w, hw⟩ := sq_eq D x
  rw [h, zero_smul, zero_add] at hw
  have h4 : x ^ 4 = (x * x) * (x * x) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two, pow_two]
  have hcomm : (τ D * w) * (τ D * w) = (τ D * τ D) * (w * w) := by
    calc (τ D * w) * (τ D * w) = τ D * ((w * τ D) * w) := by simp only [mul_assoc]
      _ = τ D * ((τ D * w) * w) := by rw [(τ_commute D w).eq]
      _ = (τ D * τ D) * (w * w) := by simp only [mul_assoc]
  rw [h4, hw, hcomm, τ_mul_τ, zero_mul]

theorem isNilpotent_iff_aug (x : MonoidAlgebra (ZMod 2) G) : IsNilpotent x ↔ aug G x = 0 := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨4, pow_four_eq_zero D h⟩⟩
  have hp : aug G x ^ n = 0 := by rw [← map_pow, hn, map_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · simp at hp
  · exact (pow_eq_zero_iff hn'.ne').mp hp

theorem isUnit_iff_aug (x : MonoidAlgebra (ZMod 2) G) : IsUnit x ↔ aug G x ≠ 0 := by
  constructor
  · intro hx h0
    have : IsUnit (aug G x) := hx.map (aug G)
    rw [h0] at this
    exact not_isUnit_zero this
  · intro h
    have h1 : aug G (x + 1) = 0 := by
      have : aug G x = 1 := by
        revert h; generalize aug G x = r; revert r; decide
      rw [map_add, map_one, this]
      decide
    have hnil : IsNilpotent (x + 1) := (isNilpotent_iff_aug D _).2 h1
    have : (1 : MonoidAlgebra (ZMod 2) G) + (x + 1) = x := by
      rw [← add_assoc, add_comm (1 : MonoidAlgebra (ZMod 2) G) x, add_assoc, add_self, add_zero]
    exact this ▸ hnil.isUnit_one_add

/-- `𝔽₂[G]` is a local ring. -/
theorem isLocalRing : IsLocalRing (MonoidAlgebra (ZMod 2) G) where
  isUnit_or_isUnit_of_add_one {a b} hab := by
    have h : aug G a + aug G b = 1 := by rw [← map_add, hab, map_one]
    rw [isUnit_iff_aug D, isUnit_iff_aug D]
    revert h; generalize aug G a = r; generalize aug G b = s; revert r s; decide

theorem augIdeal_isMaximal : (augIdeal G).IsMaximal := by
  rw [Ideal.isMaximal_def]
  refine ⟨fun h => ?_, fun J hJ => ?_⟩
  · have h1 : (1 : MonoidAlgebra (ZMod 2) G) ∈ augIdeal G := h ▸ Submodule.mem_top
    rw [mem_augIdeal, map_one] at h1
    exact one_ne_zero h1
  · obtain ⟨x, hxJ, hxK⟩ := IsConcreteLE.exists_of_lt hJ
    exact Ideal.eq_top_of_isUnit_mem J hxJ
      ((isUnit_iff_aug D x).2 fun h => hxK (mem_augIdeal.2 h))

/-- Every maximal left ideal of `𝔽₂[G]` is the augmentation ideal. -/
theorem eq_augIdeal_of_isMaximal (J : Ideal (MonoidAlgebra (ZMod 2) G)) (hJ : J.IsMaximal) :
    J = augIdeal G := by
  have hJle : J ≤ augIdeal G := fun y hy => by
    rw [mem_augIdeal]
    by_contra h
    exact hJ.out.1 (Ideal.eq_top_of_isUnit_mem J hy ((isUnit_iff_aug D y).2 h))
  rcases hJle.lt_or_eq with h | h
  · exact absurd (hJ.out.2 (augIdeal G) h) (augIdeal_isMaximal D).out.1
  · exact h

theorem jacobson_eq_augIdeal : Ring.jacobson (MonoidAlgebra (ZMod 2) G) = augIdeal G := by
  have := augIdeal_isMaximal D
  refine le_antisymm (Ring.jacobson_le_of_isMaximal (augIdeal G)) ?_
  rw [Ring.jacobson_eq_sInf_isMaximal]
  exact le_sInf fun J hJ => (eq_augIdeal_of_isMaximal D J hJ).ge

/-- The only idempotents of `𝔽₂[G]` are `0` and `1`. -/
theorem isIdempotentElem_iff (e : MonoidAlgebra (ZMod 2) G) :
    IsIdempotentElem e ↔ e = 0 ∨ e = 1 := by
  refine ⟨fun he => ?_, fun h => ?_⟩
  · have ha : aug G e * aug G e = aug G e := by rw [← map_mul, he.eq]
    have hcases : aug G e = 0 ∨ aug G e = 1 := by
      revert ha; generalize aug G e = r; revert r; decide
    rcases hcases with h0 | h1
    · exact Or.inl (he.eq_zero_of_isNilpotent ((isNilpotent_iff_aug D e).2 h0))
    · right
      have hf : 1 - e = 0 := he.one_sub.eq_zero_of_isNilpotent
        ((isNilpotent_iff_aug D _).2 (by rw [map_sub, map_one, h1, sub_self]))
      exact (sub_eq_zero.mp hf).symm
  · rcases h with rfl | rfl
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

end GroupAlgebraF2

end DartLean
