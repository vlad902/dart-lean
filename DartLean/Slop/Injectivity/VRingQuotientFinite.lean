module

public import DartLean.Slop.Injectivity.VRingSummation
public import DartLean.Slop.Injectivity.VRingCapturedIdeal
public import DartLean.Slop.Localization.FIMaximalQuotient
public import DartLean.Slop.Injectivity.FIPiRegular
public import DartLean.Slop.Injectivity.OrthogonalShift
public import DartLean.Slop.RingTheorems.T_233

@[expose] public section

/-! # The right maximal quotient of a left V, right FI-injective ring is directly finite

A unilateral shift would give a nonzero captured idempotent inside its defect.
The powers of the shift give infinitely many orthogonal copies of that idempotent.
A simple module supported on its captured ideal is injective by the V hypothesis,
contradicting the summation obstruction.
-/

namespace DartLean.VRingQuotientFinite

open MulOpposite

variable {R Q : Type*} [Ring R] [Ring Q]

/-- A nonzero captured idempotent in a shift defect gives a contradiction. -/
theorem false_of_captured_subdefect (hV : P_75.left R) (j : R →+* Q)
    (hQ : IsVonNeumannRegular Q) (hI : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ)
    {u v e : Q} (huv : u * v = 1) (he : IsIdempotentElem e) (he₀ : e ≠ 0)
    (hue : u * e = 0) (hev : e * v = 0)
    (hcap : ∀ a ∈ TwoSidedIdeal.span {e}, a ∈ Set.range j) : False := by
  let I := (TwoSidedIdeal.span {e}).asIdeal
  obtain ⟨L, hL, heL, hT⟩ := P75.exists_baer_quotient_of_mem_captured_ideal hV j I
    (fun a ha => hcap a ha) he he₀ (TwoSidedIdeal.subset_span (Set.mem_singleton e))
  let T := Q ⧸ (L : Submodule Q Q)
  let : IsSimpleModule Q T := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hL)
  let t : T := L.mkQ e
  have ht : t ≠ 0 := fun h => heL ((Submodule.Quotient.mk_eq_zero L).mp h)
  have het : e • t = t := by
    change e • L.mkQ e = L.mkQ e
    rw [← map_smul, smul_eq_mul, he.eq]
  let x (i : ℕ) := v ^ i * e
  let y (i : ℕ) := e * u ^ i
  let p (i : ℕ) := x i * y i
  have hxy (i k : ℕ) : y i * x k = if i = k then e else 0 :=
    shift_products huv he hue hev i k
  have hxx (i : ℕ) : x i * e = x i := by dsimp [x]; rw [mul_assoc, he.eq]
  have hyy (i : ℕ) : e * y i = y i := by dsimp [y]; rw [← mul_assoc, he.eq]
  have hp (i k : ℕ) (hik : i ≠ k) : p i * p k = 0 := by
    change (x i * y i) * (x k * y k) = 0
    rw [mul_assoc, ← mul_assoc (y i), hxy]
    simp [hik]
  have hpx (i : ℕ) : p i * x i = x i := by
    change (x i * y i) * x i = x i
    rw [mul_assoc, hxy]
    simpa using hxx i
  have hyp (i : ℕ) : y i * p i = y i := by
    change y i * (x i * y i) = y i
    rw [← mul_assoc, hxy]
    simpa using hyy i
  exact VRingSummation.not_injective_of_orthogonal_copies hQ hI
    (g := fun _ => e) (p := p) (x := x) (v := y)
    ht (fun _ => het) (fun _ => he.eq) hp hpx hyy hyp (fun i => by simpa using hxy i i) hT.injective

/-- The maximal right quotient, presented via the maximal left quotient of the opposite. -/
abbrev RightQuotient (R : Type*) [Ring R] := (MaxLeftQuotientRing Rᵐᵒᵖ)ᵐᵒᵖ

/-- The canonical embedding into the maximal right quotient. -/
def rightMap (R : Type*) [Ring R] : R →+* RightQuotient R :=
  (MaxLeftQuotientRing.ofRing (B := Rᵐᵒᵖ)).op.comp (RingEquiv.opOp R).toRingHom

theorem rightMap_injective : Function.Injective (rightMap R) := by
  intro a b hab
  exact op_injective (MaxLeftQuotientRing.ofRing_injective (op_injective hab))

/-- The left V hypothesis kills the radical, so the opposite ring's FI-injectivity gives
the nonsingularity needed for its maximal left quotient. -/
theorem nonsingular_op (hV : P_75.left R) (hFI : P_108.right R) : IsLeftNonsingular Rᵐᵒᵖ :=
  FIPiRegular.isLeftNonsingular hFI (P_6.symmetric (show Ring.jacobson R = ⊥ from hV R))

theorem regular_rightQuotient (hns : IsLeftNonsingular Rᵐᵒᵖ) :
    IsVonNeumannRegular (RightQuotient R) := by
  intro x
  obtain ⟨y, hy⟩ := MaxLeftQuotientRing.isVonNeumannRegular hns x.unop
  exact ⟨op y, by simpa only [op_mul, op_unop, mul_assoc] using congrArg op hy⟩

theorem injective_op_rightQuotient (hns : IsLeftNonsingular Rᵐᵒᵖ) :
    Module.Injective (RightQuotient R)ᵐᵒᵖ (RightQuotient R)ᵐᵒᵖ := by
  let A := MaxLeftQuotientRing Rᵐᵒᵖ
  let : Module.Injective A A := MaxLeftQuotientRing.injective hns
  exact Module.Injective.of_ringEquiv (RingEquiv.opOp A) (RingEquiv.opOp A).toSemilinearEquiv

/-- A captured idempotent equivalent to an orthogonal summand generates a captured ideal on
the right. -/
theorem capture_of_paired (hns : IsLeftNonsingular Rᵐᵒᵖ) (hFI : P_108.right R)
    {e a b : RightQuotient R} (he : IsIdempotentElem e) (hbase : e ∈ Set.range (rightMap R))
    (hab : a * b = e) (ha : e * a * (1 - e) = a) (hb : (1 - e) * b * e = b) :
    ∀ x ∈ TwoSidedIdeal.span {e}, x ∈ Set.range (rightMap R) := by
  have he' : IsIdempotentElem e.unop := congrArg unop he.eq
  have hbase' : e.unop ∈ Set.range (MaxLeftQuotientRing.ofRing (B := Rᵐᵒᵖ)) := by
    obtain ⟨r, hr⟩ := hbase
    exact ⟨op r, congrArg unop hr⟩
  have hab' : b.unop * a.unop = e.unop := congrArg unop hab
  have ha' : (1 - e.unop) * a.unop * e.unop = a.unop := by
    simpa only [unop_mul, unop_sub, unop_one, mul_assoc] using congrArg unop ha
  have hb' : e.unop * b.unop * (1 - e.unop) = b.unop := by
    simpa only [unop_mul, unop_sub, unop_one, mul_assoc] using congrArg unop hb
  have lift_range {a : RightQuotient R} (h : a.unop ∈
      Set.range (MaxLeftQuotientRing.ofRing (B := Rᵐᵒᵖ))) :
      a ∈ Set.range (rightMap R) := by
    obtain ⟨r, hr⟩ := h
    exact ⟨r.unop, unop_injective hr⟩
  apply P75.capture_span_of_mul_of_offDiagonal (rightMap R) he
  · intro q
    exact lift_range ((MaxLeftQuotientRing.capture_oneSided_of_equivalent_orthogonal
      hns hFI he' hbase' hab' hb' ha' q.unop).2)
  · intro q
    apply lift_range
    simpa only [unop_mul, unop_sub, unop_one, mul_assoc] using
      (MaxLeftQuotientRing.capture_offDiagonal hns hFI he' hbase' q.unop).2

theorem isDedekindFinite_rightQuotient (hV : P_75.left R) (hFI : P_108.right R) :
    IsDedekindFiniteMonoid (RightQuotient R) := by
  classical
  constructor
  intro u v huv
  by_contra hvu
  let d := 1 - v * u
  have hd : IsIdempotentElem d := (show IsIdempotentElem (v * u) from by
    calc
      (v * u) * (v * u) = v * (u * v) * u := by noncomm_ring
      _ = v * u := by rw [huv, mul_one]).one_sub
  have hd₀ : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hvu)
  have hns := nonsingular_op hV hFI
  obtain ⟨E, hE, hE₀, hdE, hEd, hbase⟩ := MaxLeftQuotientRing.exists_captured_subprojection
    hns hFI (show IsIdempotentElem d.unop from congrArg unop hd.eq)
    (fun h => hd₀ (unop_injective h))
  let e : RightQuotient R := op E
  have he : IsIdempotentElem e := congrArg op hE.eq
  have he₀ : e ≠ 0 := fun h => hE₀ (op_injective h)
  have hde : d * e = e := congrArg op hEd
  have hed : e * d = e := congrArg op hdE
  have hud : u * d = 0 := by
    change u * (1 - v * u) = 0
    rw [mul_sub, mul_one, ← mul_assoc, huv, one_mul, sub_self]
  have hdv : d * v = 0 := by
    change (1 - v * u) * v = 0
    rw [sub_mul, one_mul, mul_assoc, huv, mul_one, sub_self]
  have hue : u * e = 0 := by rw [← hde, ← mul_assoc, hud, zero_mul]
  have hev : e * v = 0 := by rw [← hed, mul_assoc, hdv, mul_zero]
  have hbase' : e ∈ Set.range (rightMap R) := by
    obtain ⟨r, hr⟩ := hbase
    exact ⟨r.unop, congrArg op hr⟩
  have hab : (e * u) * (v * e) = e := by
    rw [mul_assoc, ← mul_assoc u v e, huv, one_mul, he.eq]
  have ha : e * (e * u) * (1 - e) = e * u := by
    rw [← mul_assoc, he.eq, mul_sub, mul_one, mul_assoc, hue, mul_zero, sub_zero]
  have hb : (1 - e) * (v * e) * e = v * e := by
    rw [mul_assoc, mul_assoc v, he.eq, sub_mul, one_mul, ← mul_assoc, hev, zero_mul, sub_zero]
  exact false_of_captured_subdefect hV (rightMap R) (regular_rightQuotient hns)
    (injective_op_rightQuotient hns) huv he he₀ hue hev
    (capture_of_paired hns hFI he hbase' hab ha hb)

/-- Direct finiteness of the base ring, used as an intermediate result. -/
theorem isDedekindFinite_of_leftV_of_rightFI (hV : P_75.left R) (hFI : P_108.right R) :
    IsDedekindFiniteMonoid R := by
  let := isDedekindFinite_rightQuotient hV hFI
  exact IsDedekindFiniteMonoid.of_injective (rightMap R) rightMap_injective

end DartLean.VRingQuotientFinite
