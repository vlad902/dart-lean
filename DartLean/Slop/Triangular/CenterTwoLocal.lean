module

public import DartLean.Slop.Rings.R_100103.CenterTopRegular
public import DartLean.Slop.Radicals.SemilocalRefutations
public import DartLean.Slop.Triangular.TriangularRefutations
public import DartLean.Slop.RingTheorems.T_103
public import DartLean.RingMetaProperty

/-!
# A semiperfect ring whose centre is not semiperfect

Let `A₂ := ℤ_(2)` and `A₃ := ℤ_(3)` (as subrings of `ℚ`, `CenterTopRegular.Zp`) and
`R := [[A₂, ℚ], [0, A₃]]` (`A₂`, `A₃` acting on `ℚ` by multiplication).  (First, J. Algebra 381
(2013) §6 uses `[[ℤ_(p), ℚ], [0, ℤ_(q)]]`; here `p = 2`, `q = 3`.)

* **`R` is semiperfect** (`P_25_R`): `J(R) = [[2A₂, ℚ], [0, 3A₃]]`, `R/J(R) ≅ 𝔽₂ × 𝔽₃` is
  Artinian (`P_24_trivSqZeroExt`, `P_24_prod`), and an idempotent mod `J(R)` lifts to one of the
  four diagonal idempotents `[[ε, 0], [0, ε']]`, `ε, ε' ∈ {0, 1}`, because both corners are local.
* **`Z(R) ≅ Zc := ℤ_(2) ∩ ℤ_(3)`** (`centerEquiv`): a central element has zero off-diagonal
  entry (commute with `E₁₁`) and equal diagonal entries (commute with `[[0, 1], [0, 0]]`).
* **`Zc` is not lift/rad** (`not_P_26_Zc`): `6 ∈ J(Zc)` (`1 + 6y` is a unit in both `ℤ_(2)` and
  `ℤ_(3)`), so `3` is idempotent mod `J(Zc)`, but the only idempotents of the domain `Zc` are `0`
  and `1`, and neither `-3` nor `-2` lies in `J(Zc)` (`1 - 3 = -2` and `1 + 2 = 3` are not units).
  Hence `Zc` is not semiperfect either (`LOG_000103`).

So `MP_10` fails for `P_25` and `P_26`.
-/

@[expose] public section

universe u

namespace DartLean

namespace CenterTwoLocal

open CenterTopRegular

/-- `ℤ_(2)`. -/
abbrev A2 : Subring ℚ := Zp 2 Nat.prime_two
/-- `ℤ_(3)`. -/
abbrev A3 : Subring ℚ := Zp 3 Nat.prime_three

/-- The off-diagonal bimodule `ℚ`. -/
def N : Type := ℚ

instance : AddCommGroup N := inferInstanceAs (AddCommGroup ℚ)
instance : Module A2 N := Module.compHom ℚ A2.subtype
instance : Module A3ᵐᵒᵖ N :=
  Module.compHom ℚ (A3.subtype.comp ((RingEquiv.toOpposite A3).symm : A3ᵐᵒᵖ →+* A3))
instance : SMulCommClass A2 A3ᵐᵒᵖ N where
  smul_comm a b n := mul_left_comm (a : ℚ) ((MulOpposite.unop b : A3) : ℚ) (show ℚ from n)

/-- `R = [[ℤ_(2), ℚ], [0, ℤ_(3)]]`. -/
abbrev R : Type := Triangular A2 A3 N

/-! ### Units and the maximal ideal of `ℤ_(p)` -/

/-- `p` is not a unit of `ℤ_(p)`. -/
theorem not_isUnit_p {p : ℕ} (hp : p.Prime) : ¬ IsUnit ((p : ℕ) : Zp p hp) := by
  rintro ⟨u, hu⟩
  apply inv_p_not_mem_Zp hp
  have hmul : ((u : Zp p hp) : ℚ) * ((u⁻¹ : (Zp p hp)ˣ) : Zp p hp) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
  rw [hu] at hmul
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have : (((u⁻¹ : (Zp p hp)ˣ) : Zp p hp) : ℚ) = (p : ℚ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm]; simpa using hmul)
  exact this ▸ (u⁻¹ : (Zp p hp)ˣ).val.property

/-- `1 + p y` is a unit of `ℤ_(p)`. -/
theorem isUnit_one_add_p_mul {p : ℕ} (hp : p.Prime) (y : Zp p hp) :
    IsUnit (1 + ((p : ℕ) : Zp p hp) * y) := by
  by_contra h
  have hm : 1 + ((p : ℕ) : Zp p hp) * y ∈ IsLocalRing.maximalIdeal (Zp p hp) := h
  have hp' : ((p : ℕ) : Zp p hp) ∈ IsLocalRing.maximalIdeal (Zp p hp) := not_isUnit_p hp
  have h1 : (1 : Zp p hp) ∈ IsLocalRing.maximalIdeal (Zp p hp) := by
    have := sub_mem hm (Ideal.mul_mem_right y _ hp')
    rwa [add_sub_cancel_right] at this
  exact (IsLocalRing.maximalIdeal.isMaximal (Zp p hp)).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1)

/-- In a local ring an element idempotent modulo the radical is congruent to `0` or `1`. -/
theorem exists_idem_of_local {A : Type*} [CommRing A] [IsLocalRing A] {a : A}
    (ha : a * a - a ∈ Ring.jacobson A) : ∃ c : A, c * c = c ∧ c - a ∈ Ring.jacobson A := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at ha ⊢
  have hprod : a * (a - 1) ∈ IsLocalRing.maximalIdeal A := by
    rw [mul_sub, mul_one]; exact ha
  rcases (IsLocalRing.maximalIdeal.isMaximal A).isPrime.mem_or_mem hprod with h | h
  · exact ⟨0, by simp, by simpa using (IsLocalRing.maximalIdeal A).neg_mem h⟩
  · exact ⟨1, by simp, by simpa [neg_sub] using (IsLocalRing.maximalIdeal A).neg_mem h⟩

/-! ### `R` is semiperfect -/

theorem P_24_R : P_24 R :=
  SemilocalRefute.P_24_trivSqZeroExt
    (SemilocalRefute.P_24_prod (SemilocalRefute.P_24_of_isLocalRing A2)
      (SemilocalRefute.P_24_of_isLocalRing A3))

theorem liftRad_R : P25.LiftRad R := by
  rw [P25.liftRad_iff]
  intro x hx
  rw [TrivSqZeroExt.mem_jacobson_iff, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul,
    mem_jacobson_prod_iff] at hx
  obtain ⟨c, hc, hca⟩ := exists_idem_of_local hx.1
  obtain ⟨d, hd, hdb⟩ := exists_idem_of_local hx.2
  refine ⟨Triangular.mk c d 0, ?_, ?_⟩
  · rw [Triangular.mk_mul_mk, hc, hd]; simp
  · rw [TrivSqZeroExt.mem_jacobson_iff, TrivSqZeroExt.fst_sub, Triangular.fst_mk,
      mem_jacobson_prod_iff]
    exact ⟨hca, hdb⟩

/-- **`R = [[ℤ_(2), ℚ], [0, ℤ_(3)]]` is semiperfect** (`PROP_000025`). -/
theorem P_25_R : P_25 R := ⟨P_24_R, liftRad_R⟩

/-- **`R` is lift/rad** (`PROP_000026`). -/
theorem P_26_R : P_26 R := (T_103.mp P_25_R).1

/-! ### The centre -/

/-- `ℤ_(2) ∩ ℤ_(3) ⊆ ℚ`. -/
abbrev Zc : Subring ℚ := A2 ⊓ A3

/-- The scalar matrix `[[z, 0], [0, z]]`. -/
def scalar (z : Zc) : R := Triangular.mk ⟨z, z.property.1⟩ ⟨z, z.property.2⟩ 0

theorem scalar_mem_center (z : Zc) : scalar z ∈ Subring.center R := by
  refine Subring.mem_center_iff.mpr fun g => ?_
  obtain ⟨a, b, n, rfl⟩ : ∃ a b n, g = Triangular.mk a b n :=
    ⟨_, _, _, (Triangular.mk_fst_snd g).symm⟩
  rw [scalar, Triangular.mk_mul_mk, Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff]
  refine ⟨mul_comm _ _, mul_comm _ _, ?_⟩
  change (a : ℚ) * 0 + (z : ℚ) * (show ℚ from n) = (z : ℚ) * (show ℚ from n) + (b : ℚ) * 0
  ring

/-- `z ↦ [[z, 0], [0, z]]` as a ring hom into the centre. -/
def scalarHom : Zc →+* Subring.center R where
  toFun z := ⟨scalar z, scalar_mem_center z⟩
  map_one' := Subtype.ext (by
    change Triangular.mk _ _ 0 = 1
    rw [← Triangular.mk_one_one_zero]; rfl)
  map_mul' z w := Subtype.ext (by
    change scalar (z * w) = scalar z * scalar w
    rw [scalar, scalar, scalar, Triangular.mk_mul_mk]
    refine Triangular.mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
    simp)
  map_zero' := Subtype.ext (by
    change Triangular.mk _ _ 0 = 0
    rw [← Triangular.mk_zero_zero_zero]; rfl)
  map_add' z w := Subtype.ext (by
    change scalar (z + w) = scalar z + scalar w
    rw [scalar, scalar, scalar, Triangular.mk_add_mk]
    refine Triangular.mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
    simp)

/-- **`Z(R) ≅ ℤ_(2) ∩ ℤ_(3)`.** -/
noncomputable def centerEquiv : Zc ≃+* Subring.center R := by
  refine RingEquiv.ofBijective scalarHom ⟨fun z w h => ?_, fun ⟨x, hx⟩ => ?_⟩
  · have h' := congrArg (fun y : Subring.center R => (((y : R).fst.1 : A2) : ℚ)) h
    change (((scalar z).fst.1 : A2) : ℚ) = (((scalar w).fst.1 : A2) : ℚ) at h'
    rw [scalar, scalar, Triangular.fst_mk, Triangular.fst_mk] at h'
    exact Subtype.ext h'
  · have hsm := Triangular.fst_smul_eq_op_snd_smul_of_mem_center (z := x) hx (show N from (1 : ℚ))
    change (x.fst.1 : ℚ) * 1 = (x.fst.2 : ℚ) * 1 at hsm
    rw [mul_one, mul_one] at hsm
    obtain ⟨a, b, n, rfl⟩ : ∃ a b n, x = Triangular.mk a b n :=
      ⟨_, _, _, (Triangular.mk_fst_snd x).symm⟩
    have he := Subring.mem_center_iff.mp hx Triangular.e
    rw [Triangular.e, Triangular.mk_mul_mk, Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff] at he
    have hn : n = 0 := by simpa using he.2.2
    simp only [Triangular.fst_mk] at hsm
    refine ⟨⟨(a : ℚ), a.property, hsm ▸ b.property⟩, Subtype.ext ?_⟩
    change Triangular.mk _ _ 0 = Triangular.mk a b n
    rw [hn, Triangular.mk_eq_mk_iff]
    exact ⟨rfl, Subtype.ext hsm, rfl⟩

/-! ### `ℤ_(2) ∩ ℤ_(3)` is not lift/rad -/

/-- The inclusion `Zc → ℤ_(2)`. -/
def toA2 : Zc →+* A2 := Subring.inclusion inf_le_left
/-- The inclusion `Zc → ℤ_(3)`. -/
def toA3 : Zc →+* A3 := Subring.inclusion inf_le_right

theorem isUnit_of_isUnit_toA {z : Zc} (h2 : IsUnit (toA2 z)) (h3 : IsUnit (toA3 z)) :
    IsUnit z := by
  obtain ⟨u, hu⟩ := h2
  obtain ⟨v, hv⟩ := h3
  have hz0 : (z : ℚ) ≠ 0 := by
    intro h0
    have hmul : ((u : A2) : ℚ) * ((u⁻¹ : A2ˣ) : A2) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
    rw [hu] at hmul
    change (z : ℚ) * _ = 1 at hmul
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have hinv : ∀ (S : Subring ℚ) (w : Sˣ), ((w : S) : ℚ) = z → (z : ℚ)⁻¹ ∈ S := by
    intro S w hw
    have hmul : ((w : S) : ℚ) * ((w⁻¹ : Sˣ) : S) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
    rw [hw] at hmul
    have : (((w⁻¹ : Sˣ) : S) : ℚ) = (z : ℚ)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul)
    exact this ▸ (w⁻¹ : Sˣ).val.property
  have h2' := hinv A2 u (by rw [hu]; rfl)
  have h3' := hinv A3 v (by rw [hv]; rfl)
  refine ⟨⟨z, ⟨(z : ℚ)⁻¹, h2', h3'⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · change (z : ℚ) * (z : ℚ)⁻¹ = 1; exact mul_inv_cancel₀ hz0
  · change (z : ℚ)⁻¹ * (z : ℚ) = 1; exact inv_mul_cancel₀ hz0

theorem six_mem_jacobson : (6 : Zc) ∈ Ring.jacobson Zc := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  refine isUnit_of_isUnit_toA ?_ ?_
  · have := isUnit_one_add_p_mul Nat.prime_two (3 * toA2 y)
    convert this using 1
    rw [map_add, map_mul, map_one, map_ofNat]; push_cast; ring
  · have := isUnit_one_add_p_mul Nat.prime_three (2 * toA3 y)
    convert this using 1
    rw [map_add, map_mul, map_one, map_ofNat]; push_cast; ring

theorem not_mem_jacobson_of_not_isUnit {x : Zc} (y : Zc) (h2 : ¬ IsUnit (toA2 (1 + y * x))) :
    x ∉ Ring.jacobson Zc := fun hx =>
  h2 ((TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx y).map toA2)

theorem not_mem_jacobson_of_not_isUnit' {x : Zc} (y : Zc) (h3 : ¬ IsUnit (toA3 (1 + y * x))) :
    x ∉ Ring.jacobson Zc := fun hx =>
  h3 ((TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx y).map toA3)

/-- **`ℤ_(2) ∩ ℤ_(3)` is not lift/rad** (`PROP_000026`). -/
theorem not_P_26_Zc : ¬ P_26 Zc := by
  intro h
  have hidem : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson Zc) 3) := by
    rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]
    convert six_mem_jacobson using 1
    norm_num
  obtain ⟨e, he, hee⟩ := h _ hidem
  have hmem : e - 3 ∈ Ring.jacobson Zc := Ideal.Quotient.eq.mp hee
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with rfl | rfl
  · -- `-3 ∈ J`, but `1 + 1·(-3) = -2` is not a unit of `ℤ_(2)`
    refine not_mem_jacobson_of_not_isUnit 1 ?_ hmem
    intro hu
    apply not_isUnit_p Nat.prime_two
    have : toA2 (1 + 1 * (0 - 3)) = -((2 : ℕ) : A2) := by
      rw [map_add, map_mul, map_sub, map_one, map_zero, map_ofNat]; push_cast; ring
    rw [this] at hu
    exact IsUnit.neg_iff _ |>.mp hu
  · -- `-2 ∈ J`, but `1 + (-1)·(-2) = 3` is not a unit of `ℤ_(3)`
    refine not_mem_jacobson_of_not_isUnit' (-1) ?_ hmem
    intro hu
    apply not_isUnit_p Nat.prime_three
    have : toA3 (1 + -1 * (1 - 3)) = ((3 : ℕ) : A3) := by
      rw [map_add, map_mul, map_sub, map_neg, map_one, map_ofNat]; push_cast; ring
    rwa [this] at hu

/-- **`ℤ_(2) ∩ ℤ_(3)` is not semiperfect** (`PROP_000025`, via `LOG_000103`). -/
theorem not_P_25_Zc : ¬ P_25 Zc := fun h => not_P_26_Zc (T_103.mp h).1

/-- `Z(ULift R) ≅ ULift Zc`. -/
noncomputable def centerULiftEquiv : Subring.center (ULift.{u} R) ≃+* ULift.{u} Zc :=
  ((Subring.centerCongr (ULift.ringEquiv (R := R))).trans centerEquiv.symm).trans
    (ULift.ringEquiv (R := Zc)).symm

/-- **Generic refutation of `MP_10`** from `R`: any property that `R` has but
`ℤ_(2) ∩ ℤ_(3)` lacks is not inherited by centres. -/
theorem not_MP_10_of_R {P : RingProperty.{u}} (h1 : P.left (ULift.{u} R))
    (h2 : ¬ P.left (ULift.{u} Zc)) : ¬ MP_10.{u} P := fun h =>
  h2 (P.well_defined centerULiftEquiv (h h1))

end CenterTwoLocal

end DartLean
