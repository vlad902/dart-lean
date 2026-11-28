module

public import DartLean.Slop.Regular.OreIBN
public import DartLean.Slop.Regular.StablyFinite
public import DartLean.Slop.RingTheorems.T_27
public import DartLean.Slop.RingTheorems.T_100536

/-! # Invariant basis number from finite width on a bimodule

The ring of operators commuting with the finite-width action on a nonzero
bimodule is stably finite. A unital action from the other side therefore
gives invariant basis number, without requiring a faithful action.
-/

@[expose] public section

namespace DartLean.FPFBimoduleIBN

open MulOpposite

universe u

/-- A module of finite uniform dimension has a stably finite endomorphism ring. -/
theorem isStablyFiniteRing_end {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]
    (hwidth : HasFiniteUniformDimension S M) : IsStablyFiniteRing (Module.End S M) := by
  classical
  refine ⟨fun n => ⟨fun {a b} hab => ?_⟩⟩
  let E := (endVecRingEquivMatrixEnd (Fin n) S M).symm
  have h : E a * E b = 1 := by rw [← map_mul, hab, map_one]
  have hdf := StablyFinite.isDedekindFiniteMonoid_moduleEnd (hasFiniteUniformDimension_pi_fin hwidth n)
  apply E.injective
  rw [map_mul, map_one]
  exact hdf.mul_eq_one_symm h

/-- A zero ring fails IBN, already in ranks zero and one. -/
theorem not_invariantBasisNumber_of_subsingleton {R : Type*} [Ring R] [Subsingleton R] :
    ¬ InvariantBasisNumber R := by
  intro h
  have he := (invariantBasisNumber_iff_matrix (R := R)).mp h 0 1 0 0
  exact Nat.zero_ne_one (he (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- A unital action by linear endomorphisms of a nonzero finite-width module
suffices for invariant basis number, even if the acting ring has a kernel. -/
theorem invariantBasisNumber_of_end_action {R S M : Type*} [Ring R] [Ring S]
    [AddCommGroup M] [Module S M] [Nontrivial M]
    (f : R →+* Module.End S M) (hwidth : HasFiniteUniformDimension S M) :
    InvariantBasisNumber R := by
  have : IsStablyFiniteRing (Module.End S M) := isStablyFiniteRing_end hwidth
  exact invariantBasisNumber_of_ringHom f

section Bimodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Nontrivial M]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

/-- A nonzero unital bimodule of finite right uniform dimension implies IBN. -/
theorem invariantBasisNumber_of_right_width (hwidth : HasFiniteUniformDimension Rᵐᵒᵖ M) :
    InvariantBasisNumber R :=
  invariantBasisNumber_of_end_action (Module.toModuleEnd Rᵐᵒᵖ M) hwidth

/-- A nonzero unital bimodule of finite left uniform dimension implies IBN. -/
theorem invariantBasisNumber_of_left_width (hwidth : HasFiniteUniformDimension R M) :
    InvariantBasisNumber R := by
  have : SMulCommClass Rᵐᵒᵖ R M := SMulCommClass.symm R Rᵐᵒᵖ M
  exact MulOpposite.invariantBasisNumber_iff.mp
    (invariantBasisNumber_of_end_action (Module.toModuleEnd R M) hwidth)

end Bimodule

private def idealRightAction {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    Rᵐᵒᵖ →+* Module.End R I where
  toFun r :=
    { toFun := fun x => ⟨x.val * r.unop, I.mul_mem_right _ x.property⟩
      map_add' := fun x y => Subtype.ext (add_mul x.val y.val _)
      map_smul' := fun a x => Subtype.ext (by
        change a * x.val * r.unop = a * (x.val * r.unop)
        rw [mul_assoc]) }
  map_zero' := LinearMap.ext fun x => Subtype.ext (mul_zero x.val)
  map_one' := LinearMap.ext fun x => Subtype.ext (mul_one x.val)
  map_add' := fun r s => LinearMap.ext fun x => Subtype.ext (mul_add x.val r.unop s.unop)
  map_mul' := fun r s => LinearMap.ext fun x => Subtype.ext (mul_assoc x.val s.unop r.unop).symm

/-- A nonzero two-sided ideal of finite left uniform dimension implies IBN. -/
theorem invariantBasisNumber_of_ideal {R : Type*} [Ring R]
    (I : Ideal R) [I.IsTwoSided] (hne : I ≠ ⊥) (hwidth : HasFiniteUniformDimension R I) :
    InvariantBasisNumber R := by
  have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hne
  exact MulOpposite.invariantBasisNumber_iff.mp
    (invariantBasisNumber_of_end_action (idealRightAction I) hwidth)

/-- A nonzero finite-width two-sided ideal in any quotient gives IBN in the original ring. -/
theorem invariantBasisNumber_of_quotient_ideal {R : Type*} [Ring R]
    (K : Ideal R) [K.IsTwoSided] (I : Ideal (R ⧸ K)) [I.IsTwoSided]
    (hne : I ≠ ⊥) (hwidth : HasFiniteUniformDimension (R ⧸ K) I) : InvariantBasisNumber R := by
  have := invariantBasisNumber_of_ideal I hne hwidth
  exact invariantBasisNumber_of_ringHom (Ideal.Quotient.mk K)

/-- A single nonzero finite-left-width radical layer suffices for IBN. -/
theorem invariantBasisNumber_of_radical_layer {R : Type*} [Ring R] (n : ℕ)
    (hne : Ideal.map (Ideal.Quotient.mk (Ring.jacobson R ^ (n + 1))) (Ring.jacobson R ^ n) ≠ ⊥)
    (hwidth : HasFiniteUniformDimension (R ⧸ Ring.jacobson R ^ (n + 1))
      (Ideal.map (Ideal.Quotient.mk (Ring.jacobson R ^ (n + 1))) (Ring.jacobson R ^ n))) :
    InvariantBasisNumber R := by
  let K := Ring.jacobson R ^ (n + 1)
  let ρ := Ideal.Quotient.mk K
  let I := Ideal.map ρ (Ring.jacobson R ^ n)
  have : RingHomSurjective ρ := ⟨Ideal.Quotient.mk_surjective⟩
  have : I.IsTwoSided := inferInstanceAs (Ideal.map ρ (Ring.jacobson R ^ n)).IsTwoSided
  exact invariantBasisNumber_of_quotient_ideal K I hne hwidth

/-- A single nonzero finite-right-width radical layer suffices for IBN. -/
theorem invariantBasisNumber_of_right_radical_layer {R : Type*} [Ring R] (n : ℕ)
    (hne : Ideal.map (Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ ^ (n + 1))) (Ring.jacobson Rᵐᵒᵖ ^ n) ≠ ⊥)
    (hwidth : HasFiniteUniformDimension (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ ^ (n + 1))
      (Ideal.map (Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ ^ (n + 1))) (Ring.jacobson Rᵐᵒᵖ ^ n))) :
    InvariantBasisNumber R :=
  MulOpposite.invariantBasisNumber_iff.mp (invariantBasisNumber_of_radical_layer n hne hwidth)

/-- A nonzero right FPF ring has IBN if the radical has finite left uniform dimension. -/
theorem invariantBasisNumber_of_right_fpf_of_left_radical_width {R : Type u} [Ring R] [Nontrivial R]
    (hfpf : P_79.right R) (hwidth : HasFiniteUniformDimension R (Ring.jacobson R)) :
    InvariantBasisNumber R := by
  by_cases hJ : Ring.jacobson R = ⊥
  · have hns : P_73.right R := (T_609.mpr ⟨hfpf, T_27 hJ⟩).2
    have : IsStablyFiniteRing R := T_100536 ⟨hns, hfpf⟩
    infer_instance
  · exact invariantBasisNumber_of_ideal _ hJ hwidth

/-- A nonzero right FPF ring has IBN if the radical has finite right uniform dimension. -/
theorem invariantBasisNumber_of_right_fpf_of_right_radical_width {R : Type u} [Ring R] [Nontrivial R]
    (hfpf : P_79.right R) (hwidth : HasFiniteUniformDimension Rᵐᵒᵖ (Ring.jacobson Rᵐᵒᵖ)) :
    InvariantBasisNumber R := by
  by_cases hJ : Ring.jacobson Rᵐᵒᵖ = ⊥
  · have hns : P_73.right R := ((T_609_left (R := Rᵐᵒᵖ)).mpr ⟨hfpf, T_27 hJ⟩).2
    have : IsStablyFiniteRing R := T_100536 ⟨hns, hfpf⟩
    infer_instance
  · exact MulOpposite.invariantBasisNumber_iff.mp (invariantBasisNumber_of_ideal _ hJ hwidth)

end DartLean.FPFBimoduleIBN
