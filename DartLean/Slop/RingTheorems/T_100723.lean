module

public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100723` — left PID ∧ right ACCP ∧ `J ≠ 0` ⟹ semilocal

**Proof.**  This project's own argument.  Let `R`
be a domain whose left ideals are all principal, with ACC on principal right ideals, and pick
`0 ≠ a ∈ J(R)`.

1. For a left ideal `I = R b ⊇ R a` write `a = c b` and send `I ↦ c R`.  Cancellation in the
   domain makes this well defined on the ideal lattice and order-*reversing*:
   `R b ≤ R b'` gives `c' R ≤ c R`, and `c R ≤ c' R` gives `R b' ≤ R b`.
2. A strictly descending chain of left ideals containing `R a` is therefore sent to a strictly
   ascending chain of principal right ideals, which right ACCP forbids: the left ideals of `R`
   containing `R a` satisfy DCC.
3. `R a ≤ J(R)`, so the left ideals of `R ⧸ J(R)` (which pull back to left ideals containing
   `J(R)`) satisfy DCC: `R ⧸ J(R)` is left Artinian, i.e. `R` is semilocal.

Only DCC on the interval `[R a, R]` is used (the ACC half of "finite length" is not needed).
Right ACCP cannot be dropped (`R_100730`: a left PID with
`J ≠ 0` that is not semilocal and not right ACCP).
-/

namespace PIDACCPSemilocal

variable {R : Type u} [Ring R] [IsPrincipalIdealRing R]

/-- A generator of a principal left ideal. -/
noncomputable def gen (I : Ideal R) : R := Submodule.IsPrincipal.generator I

theorem span_gen (I : Ideal R) : Ideal.span {gen I} = I :=
  Submodule.IsPrincipal.span_singleton_generator I

theorem exists_cofactor {a : R} (I : {I : Ideal R // Ideal.span {a} ≤ I}) :
    ∃ c : R, c * gen I.val = a := by
  have ha : a ∈ I.val := I.property (Ideal.subset_span rfl)
  rw [← span_gen I.val] at ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
  exact ⟨c, hc⟩

/-- The cofactor `c` with `a = c * gen I`. -/
noncomputable def cof {a : R} (I : {I : Ideal R // Ideal.span {a} ≤ I}) : R :=
  (exists_cofactor I).choose

theorem cof_mul {a : R} (I : {I : Ideal R // Ideal.span {a} ≤ I}) : cof I * gen I.val = a :=
  (exists_cofactor I).choose_spec

/-- `I ↦ c R` (as a principal left ideal of `Rᵐᵒᵖ`). -/
noncomputable def toRight {a : R} (I : {I : Ideal R // Ideal.span {a} ≤ I}) :
    {K : Ideal Rᵐᵒᵖ // K.IsPrincipal} :=
  ⟨Ideal.span {op (cof I)}, ⟨_, rfl⟩⟩

theorem le_of_toRight_le [IsDomain R] {a : R} (ha : a ≠ 0) {I I' : {I : Ideal R // Ideal.span {a} ≤ I}}
    (h : toRight I ≤ toRight I') : I' ≤ I := by
  have hmem : op (cof I) ∈ Ideal.span {op (cof I')} := h (Ideal.subset_span rfl)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
  have hc : cof I = cof I' * s.unop := by
    have := congrArg unop hs
    simpa using this.symm
  have hc' : cof I' ≠ 0 := by
    intro h0; apply ha; rw [← cof_mul I', h0, zero_mul]
  have hb : gen I'.val = s.unop * gen I.val := by
    apply mul_left_cancel₀ hc'
    rw [cof_mul I', ← mul_assoc, ← hc, cof_mul I]
  change I'.val ≤ I.val
  rw [← span_gen I'.val, Ideal.span_singleton_le_iff_mem, hb]
  exact Ideal.mul_mem_left _ _ (Submodule.IsPrincipal.generator_mem I.val)

theorem toRight_le_of_le [IsDomain R] {a : R} (ha : a ≠ 0) {I I' : {I : Ideal R // Ideal.span {a} ≤ I}}
    (h : I ≤ I') : toRight I' ≤ toRight I := by
  have hmem : gen I.val ∈ Ideal.span {gen I'.val} := by
    rw [span_gen]; exact h (Submodule.IsPrincipal.generator_mem I.val)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
  have hb' : gen I'.val ≠ 0 := by
    intro h0; apply ha; rw [← cof_mul I', h0, mul_zero]
  have hc : cof I' = cof I * t := by
    apply mul_right_cancel₀ hb'
    rw [cof_mul I', mul_assoc, ht, cof_mul I]
  change Ideal.span {op (cof I')} ≤ Ideal.span {op (cof I)}
  rw [Ideal.span_singleton_le_iff_mem, hc, op_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem strictAnti_toRight [IsDomain R] {a : R} (ha : a ≠ 0) :
    StrictAnti (toRight (a := a)) := fun _ _ h =>
  lt_of_le_not_ge (toRight_le_of_le ha h.le) fun h' => h.not_ge (le_of_toRight_le ha h')

/-- DCC on the left ideals containing `R a`. -/
theorem wellFoundedLT_interval [IsDomain R] (h88 : P_88.right R) {a : R} (ha : a ≠ 0) :
    WellFoundedLT {I : Ideal R // Ideal.span {a} ≤ I} := by
  have : WellFoundedGT {K : Ideal Rᵐᵒᵖ // K.IsPrincipal} := h88
  exact (strictAnti_toRight ha).wellFoundedLT

end PIDACCPSemilocal

variable {R : Type u} [Ring R]

/-- **T_100723** (matching `T_100723/LOG.yaml`, side codes `2:65 ∧ 3:88 ∧ ¬0:6 ⟹ 0:24`):
*left PID ∧ right ACCP ∧ `J(R) ≠ 0` ⟹ semilocal.* -/
@[dart_ring_theorem]
theorem T_100723 : P_65.left R ∧ P_88.right R ∧ ¬ P_6 R → P_24 R := by
  rintro ⟨⟨hdom, hpir⟩, h88, h6⟩
  obtain ⟨a, haJ, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h6 : Ring.jacobson R ≠ ⊥)
  have hwf := PIDACCPSemilocal.wellFoundedLT_interval h88 ha
  let J := Ring.jacobson R
  let f : Ideal (R ⧸ J) → {I : Ideal R // Ideal.span {a} ≤ I} := fun K =>
    ⟨K.comap (Ideal.Quotient.mk J), fun x hx => by
      have hJ : Ideal.span {a} ≤ J := (Ideal.span_singleton_le_iff_mem _).mpr haJ
      have : x ∈ J := hJ hx
      change Ideal.Quotient.mk J x ∈ K
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr this]
      exact K.zero_mem⟩
  have hf : StrictMono f := by
    intro K K' h
    change K.comap (Ideal.Quotient.mk J) < K'.comap (Ideal.Quotient.mk J)
    exact lt_of_le_of_ne (Ideal.comap_mono h.le) fun he =>
      h.ne (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective he)
  have : WellFoundedLT (Ideal (R ⧸ J)) := hf.wellFoundedLT
  change IsArtinian (R ⧸ J) (R ⧸ J)
  exact this

/-- **T_100723, mirror** (side codes `3:65 ∧ 2:88 ∧ ¬0:6 ⟹ 0:24`). -/
theorem T_100723_right : P_65.right R ∧ P_88.left R ∧ ¬ P_6 R → P_24 R := by
  rintro ⟨h65, h88, h6⟩
  have h6' : ¬ P_6 Rᵐᵒᵖ := fun h => h6 ((SymmetricRingProperty.symmetric_iff' R P_6).mpr h)
  have h88' : P_88.right Rᵐᵒᵖ := P_88.well_defined (RingEquiv.opOp R) h88
  exact (SymmetricRingProperty.symmetric_iff' R P_24).mpr (T_100723 (R := Rᵐᵒᵖ) ⟨h65, h88', h6'⟩)

end DartLean
