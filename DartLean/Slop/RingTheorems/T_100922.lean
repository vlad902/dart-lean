module

public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.Divisibility.CuntzPairBezout
public import DartLean.Slop.Regular.CuntzRegularHelpers

public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100922` — continuous (right) ∧ ¬IBN ⟹ Bezout on both sides

**Proof** (left-handed, `T100922.exists_cuntz`).  Let `R` be left continuous (`P_92.left`) without
IBN, `J = J(R)`, `Q = R ⧸ J`.
1. **Utumi** (Trans. AMS 118 (1965) Lemma 4.1, Thm 4.6): `Q` is von Neumann regular and left CS.
   Formalized: `isSemiregularRing_of_isCSRing_of_isC2`, `isVonNeumannRegular_quotient_of_isSemiregularRing`,
   `CleanContinuous.isCSRing_quotient_jacobson`.
2. IBN pulls back along `R → Q`, so `Q` lacks IBN.
3. **Goodearl** (K. R. Goodearl, *Von Neumann Regular Rings*, Pitman 1979, 13.17/13.18 and
   10.16/10.21, mirrored to left modules): a regular left CS ring without IBN has a Cuntz pair
   `t̄ᵢ s̄ⱼ = δᵢⱼ` (`CuntzRegular.exists_cuntz_of_isCSRing`).  No nonzero central corner of `Q` is
   directly finite (a directly finite one is unit-regular, hence IBN); so `Q` has no nonzero abelian
   central idempotent and is left self-injective (13.18), and a maximal orthogonal family of
   properly infinite central idempotents glues to `1` (10.16 (a) ⟹ (b), 10.21).
4. The relations lift modulo `J` (`T100922.lift_cuntz`: elementwise row reduction, units `1 + J`).
5. A Cuntz pair makes a ring left Bezout (`Ra + Rb = R(s₁a + s₂b)`, `isBezout_of_cuntz`), and
   swapping the roles of `s` and `t` gives a Cuntz pair of `Rᵐᵒᵖ`, so `R` is right Bezout too.

No literature source states the rule; the
argument is this project's, from the cited ingredients.  The condition "`R` has a Cuntz pair" is
the self-dual statement `2R ≲ R`; it is what the rule really proves (properly infinite).
-/

namespace T100922

variable {R : Type u} [Ring R]

/-- **Cuntz relations lift modulo the Jacobson radical** (`t₂ s₁ ∈ J` is not even needed). -/
theorem lift_cuntz {s₁ s₂ t₁ t₂ : R} (h11 : t₁ * s₁ - 1 ∈ Ring.jacobson R)
    (h12 : t₁ * s₂ ∈ Ring.jacobson R) (h22 : t₂ * s₂ - 1 ∈ Ring.jacobson R) :
    ∃ s₁ s₂ t₁ t₂ : R, t₁ * s₁ = 1 ∧ t₁ * s₂ = 0 ∧ t₂ * s₁ = 0 ∧ t₂ * s₂ = 1 := by
  have hunit : ∀ x : R, x - 1 ∈ Ring.jacobson R → IsUnit x := fun x hx => by
    have := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.1 hx) 1
    simpa using this
  obtain ⟨a, ha⟩ := hunit _ h11
  set u := t₁ * s₁ with hu
  -- normalize `t₁`
  set t₁' := (↑a⁻¹ : R) * t₁ with ht₁'
  have e11 : t₁' * s₁ = 1 := by rw [ht₁', mul_assoc, ← hu, ← ha, Units.inv_mul]
  have e12 : t₁' * s₂ ∈ Ring.jacobson R := by
    rw [ht₁', mul_assoc]; exact Ideal.mul_mem_left _ _ h12
  -- clear `t₂ s₁`
  set t₂' := t₂ - (t₂ * s₁) * t₁' with ht₂'
  have f21 : t₂' * s₁ = 0 := by rw [ht₂', sub_mul, mul_assoc, e11, mul_one, sub_self]
  have f22 : t₂' * s₂ - 1 ∈ Ring.jacobson R := by
    have : t₂' * s₂ - 1 = (t₂ * s₂ - 1) - (t₂ * s₁) * (t₁' * s₂) := by
      rw [ht₂']; noncomm_ring
    rw [this]
    exact Ideal.sub_mem _ h22 (Ideal.mul_mem_left _ _ e12)
  obtain ⟨c, hc⟩ := hunit _ f22
  set t₂'' := (↑c⁻¹ : R) * t₂' with ht₂''
  have g21 : t₂'' * s₁ = 0 := by rw [ht₂'', mul_assoc, f21, mul_zero]
  have g22 : t₂'' * s₂ = 1 := by rw [ht₂'', mul_assoc, ← hc, Units.inv_mul]
  -- clear `t₁ s₂`
  refine ⟨s₁, s₂, t₁' - (t₁' * s₂) * t₂'', t₂'', ?_, ?_, g21, g22⟩
  · rw [sub_mul, mul_assoc (t₁' * s₂) t₂'' s₁, g21, mul_zero, sub_zero, e11]
  · rw [sub_mul, mul_assoc (t₁' * s₂) t₂'' s₂, g22, mul_one, sub_self]

/-- **Core (left-handed)**: a left continuous ring without IBN has a Cuntz pair. -/
theorem exists_cuntz (h92 : P_92.left R) (hibn : ¬ InvariantBasisNumber R) :
    ∃ s₁ s₂ t₁ t₂ : R, t₁ * s₁ = 1 ∧ t₁ * s₂ = 0 ∧ t₂ * s₁ = 0 ∧ t₂ * s₂ = 1 := by
  obtain ⟨hcs, hC2⟩ := (p92_left_iff R).1 h92
  have hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R) :=
    isVonNeumannRegular_quotient_of_isSemiregularRing (isSemiregularRing_of_isCSRing_of_isC2 hcs hC2)
  have hcsQ : IsCSRing (R ⧸ Ring.jacobson R) := CleanContinuous.isCSRing_quotient_jacobson hcs hC2
  have hibnQ : ¬ InvariantBasisNumber (R ⧸ Ring.jacobson R) := fun h =>
    hibn (invariantBasisNumber_of_ringHom (Ideal.Quotient.mk (Ring.jacobson R)))
  obtain ⟨S₁, S₂, T₁, T₂, h11, h12, h21, h22⟩ :=
    CuntzRegular.exists_cuntz_of_isCSRing hreg hcsQ hibnQ
  obtain ⟨s₁, rfl⟩ := Ideal.Quotient.mk_surjective S₁
  obtain ⟨s₂, rfl⟩ := Ideal.Quotient.mk_surjective S₂
  obtain ⟨t₁, rfl⟩ := Ideal.Quotient.mk_surjective T₁
  obtain ⟨t₂, rfl⟩ := Ideal.Quotient.mk_surjective T₂
  simp only [← map_mul] at h11 h12 h21 h22
  rw [← map_one (Ideal.Quotient.mk (Ring.jacobson R)), Ideal.Quotient.eq] at h11 h22
  rw [← map_zero (Ideal.Quotient.mk (Ring.jacobson R)), Ideal.Quotient.eq, sub_zero] at h12
  exact lift_cuntz h11 h12 h22

/-- A Cuntz pair makes a ring Bezout on both sides. -/
theorem bezout_of_cuntz {s₁ s₂ t₁ t₂ : R} (h11 : t₁ * s₁ = 1) (h12 : t₁ * s₂ = 0)
    (h21 : t₂ * s₁ = 0) (h22 : t₂ * s₂ = 1) : P_67.left R ∧ P_67.right R := by
  refine ⟨isBezout_of_cuntz s₁ s₂ t₁ t₂ h11 h12 h21 h22,
    isBezout_of_cuntz (MulOpposite.op t₁) (MulOpposite.op t₂) (MulOpposite.op s₁)
      (MulOpposite.op s₂) ?_ ?_ ?_ ?_⟩ <;>
    simp [← MulOpposite.op_mul, h11, h12, h21, h22]

end T100922

/-- **T_100922, mirror (left-handed core)**: a left continuous ring without IBN is Bezout on both
sides. -/
theorem T_100922_left {R : Type u} [Ring R] (h92 : P_92.left R) (h44 : ¬ P_44 R) :
    P_67.left R ∧ P_67.right R :=
  let ⟨_, _, _, _, h11, h12, h21, h22⟩ := T100922.exists_cuntz h92 h44
  T100922.bezout_of_cuntz h11 h12 h21 h22

/-- **T_100922**: a right continuous ring without IBN is Bezout on both sides. -/
@[dart_ring_theorem]
theorem T_100922 {R : Type u} [Ring R] :
    P_92.right R ∧ ¬ P_44 R → P_67.left R ∧ P_67.right R := by
  rintro ⟨h92, h44⟩
  obtain ⟨s₁, s₂, t₁, t₂, h11, h12, h21, h22⟩ :=
    T100922.exists_cuntz h92 fun h => h44 (MulOpposite.invariantBasisNumber_iff.mp h)
  refine T100922.bezout_of_cuntz (s₁ := t₁.unop) (s₂ := t₂.unop) (t₁ := s₁.unop) (t₂ := s₂.unop)
    ?_ ?_ ?_ ?_ <;>
    simp [← MulOpposite.unop_mul, h11, h12, h21, h22]

end DartLean
