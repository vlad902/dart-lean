module

public import DartLean.Slop.Rings.R_101639.SelfInjective
public import DartLean.Slop.Rings.R_101639.SelfInjectiveTower.BoundedFPF
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.RingTheorems.T_84
public import DartLean.Slop.RingTheorems.T_96

@[expose] public section

/-! # R_101639: ring properties

`R = R_101639 K = A∞ᵐᵒᵖ`.  Right `R`-modules are left `A∞`-modules, so (left-handed convention,
`P.right R = P.toPred Rᵐᵒᵖ ≅ P.toPred A∞`):

* `P_23` local, hence `P_25` semiperfect (`T_96`);
* `P_80.right`: `A∞` is left self-injective (`R_101639.injective_self`);
* `P_79.right`: `A∞` is left self-injective and every nonzero left ideal `L` contains
  `0 ≠ y ∈ L ∩ l(J)` (uniformity against `w0 = s(0, id) ∈ l(J)`), and `y r = ε(r) y`; Faith–Page
  Cor. 1.4 (`R_101639.P_79_left_of_injective_of_bounded`);
* `P_81.left`: every maximal left ideal of `R` is `J`, and `J · w0ᵒᵖ = 0` in `R`;
* `¬ P_81.right`: `R` right Kasch would embed `A∞ ⧸ J` in `A∞` as a left ideal, giving
  `0 ≠ x ∈ r_{A∞}(J) = 0` (`R_101639.eq_zero_of_forall_mul_eq_zero`);
* `¬ P_78.right` (`T_84`: right PF ⟹ right Kasch);
* right regular elements of `R` are units (`isUnit_of_mul_right_regular`): a nonunit `c` has
  `c · w0ᵒᵖ = 0`. -/

namespace DartLean

open R_101639 MulOpposite

variable (prm : R_101639.Param)

/-- `R_101639` is local. -/
theorem P_23_R_101639 : P_23 (R_101639 prm) :=
  P_23.symmetric (R := Ainf prm.K) (show IsLocalRing (Ainf prm.K) from inferInstance)

/-- `R_101639` is semiperfect. -/
theorem P_25_R_101639 : P_25 (R_101639 prm) := T_96 (P_23_R_101639 prm)

/-- `R_101639` is right self-injective. -/
theorem P_80_right_R_101639 : P_80.right (R_101639 prm) :=
  (RingProperty.left_iff_right_op (P := P_80) (Ainf prm.K)).mp injective_self

namespace R_101639

variable {K : Type} [Field K]

/-- `w0 · r = εA r · w0`, so `w0` is normalizing. -/
theorem exists_mul_eq_mul_w0 (s : Ainf K) (r : Ainf K) :
    ∃ r' : Ainf K, s * w0 * r = r' * (s * w0) :=
  ⟨algebraMap K (Ainf K) (εA K r), by
    rw [mul_assoc, w0_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm]⟩

/-- **`A∞` is left FPF** (Faith–Page Cor. 1.4). -/
theorem P_79_left_Ainf : P_79.left (Ainf K) := by
  refine R_101639.P_79_left_of_injective_of_bounded injective_self fun L hL => ?_
  obtain ⟨a, haL, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  obtain ⟨r, s, hrs, hne⟩ := R_101639.exists_mul_eq_mul_ne_zero injective_self ha0 w0_ne_zero
  refine ⟨r * a, L.smul_mem r haL, hne, fun t => ?_⟩
  rw [hrs]
  exact exists_mul_eq_mul_w0 s t

/-- `A∞` is not left Kasch: `A∞ ⧸ J` does not embed in `A∞`, since `r(J) = 0`. -/
theorem not_P_81_left_Ainf : ¬ P_81.left (Ainf K) := by
  intro h
  let J : Ideal (Ainf K) := RingHom.ker (εA K : Ainf K →+* K)
  have hJ : ∀ j, j ∈ J ↔ εA K j = 0 := fun j => RingHom.mem_ker
  have h1 : (1 : Ainf K) ∉ J := by rw [hJ, map_one]; exact one_ne_zero
  have hcoat : IsCoatom J := by
    refine ⟨fun htop => h1 (htop ▸ Submodule.mem_top), fun I hI => ?_⟩
    obtain ⟨x, hxI, hxJ⟩ := exists_mem_notMem_of_lt hI
    rw [hJ] at hxJ
    exact Ideal.eq_top_of_isUnit_mem _ hxI (isUnit_of_εA_ne_zero hxJ)
  have hsimple : IsSimpleModule (Ainf K) (Ainf K ⧸ J) := (isSimpleModule_iff_isCoatom).mpr hcoat
  obtain ⟨I, -, ⟨e⟩⟩ := h (Ainf K ⧸ J) hsimple
  let x : Ainf K := (e (Submodule.Quotient.mk 1) : Ainf K)
  have hx0 : x ≠ 0 := by
    intro hx
    have : e (Submodule.Quotient.mk 1) = 0 := Subtype.ext hx
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero] at this
    exact h1 this
  apply hx0
  refine eq_zero_of_forall_mul_eq_zero fun j hj => ?_
  have : j • (Submodule.Quotient.mk 1 : Ainf K ⧸ J) = 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero, hJ]
    exact hj
  have h' := congrArg (fun m => ((e m : I) : Ainf K)) this
  simp only [map_smul, LinearEquiv.map_zero, SetLike.val_smul, smul_eq_mul,
    ZeroMemClass.coe_zero] at h'
  exact h'

end R_101639

/-- `R_101639` is right FPF. -/
theorem P_79_right_R_101639 : P_79.right (R_101639 prm) :=
  (RingProperty.left_iff_right_op (P := P_79) (Ainf prm.K)).mp R_101639.P_79_left_Ainf

/-- A nonunit `c` of `R_101639` has `c · w0ᵒᵖ = 0`. -/
theorem R_101639.mul_op_w0_of_not_isUnit {c : R_101639 prm} (hc : ¬ IsUnit c) :
    c * op (w0 : Ainf prm.K) = 0 := by
  have hc' : ¬ IsUnit c.unop := fun hu => hc (isUnit_unop.mp hu)
  rw [← op_unop c, ← op_mul, w0_mul_of_εA (εA_eq_zero_of_not_isUnit hc'), op_zero]

/-- `R_101639` is left Kasch: every maximal left ideal is killed on the right by `w0ᵒᵖ ≠ 0`. -/
theorem P_81_left_R_101639 : P_81.left (R_101639 prm) := by
  refine p81_left_of_forall_isMaximal_ann fun m hm => ⟨op w0, ?_, fun x hx => ?_⟩
  · rw [Ne, op_eq_zero_iff]; exact w0_ne_zero
  · refine R_101639.mul_op_w0_of_not_isUnit prm fun hu => hm.ne_top ?_
    exact Ideal.eq_top_of_isUnit_mem _ hx hu

/-- `R_101639` is not right Kasch. -/
theorem not_P_81_right_R_101639 : ¬ P_81.right (R_101639 prm) := fun h =>
  R_101639.not_P_81_left_Ainf ((RingProperty.left_iff_right_op (P := P_81) (Ainf prm.K)).mpr h)

/-- `R_101639` is not right pseudo-Frobenius. -/
theorem not_P_78_right_R_101639 : ¬ P_78.right (R_101639 prm) := fun h =>
  not_P_81_right_R_101639 prm (T_84.mp h).1

/-- **Right regular elements of `R_101639` are units** (Faticoni's `𝒞_r(0)`: `r(c) = 0`). -/
theorem R_101639.isUnit_of_mul_right_regular {c : R_101639 prm} (hc : ∀ x, c * x = 0 → x = 0) :
    IsUnit c := by
  by_contra hu
  have := hc _ (R_101639.mul_op_w0_of_not_isUnit prm hu)
  rw [op_eq_zero_iff] at this
  exact w0_ne_zero this

end DartLean
