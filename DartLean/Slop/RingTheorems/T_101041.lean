module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.RingProperties.P_153.Def
public import DartLean.Slop.Dimension.AlmostDedekindDimOne
public import DartLean.Slop.RingTheorems.T_100036

@[expose] public section

universe u

namespace DartLean

/-! # `T_101041` — almost Dedekind ∧ ¬semiprimitive ⟹ top regular

**Citation.**  None: this project's own (elementary) proof; we searched DaRT's publications for
almost Dedekind domains and top regular rings and found no statement of it.

**Proof.**  Let `R` be an almost Dedekind domain with `J = J(R) ≠ 0`.  `R` is not a field (a
field has `J = 0`), so all its localizations at maximal ideals are DVRs and `R` has Krull
dimension `≤ 1` (`AlmostDedekindDim.krullDimLE_one_of_forall_dvr`).  Every prime of `R ⧸ J`
pulls back to a prime containing `J ≠ 0`, hence a nonzero prime, hence maximal: `R ⧸ J` is
zero-dimensional.  It is reduced, since `J` is an intersection of maximal ideals.  A reduced
zero-dimensional commutative ring is von Neumann regular
(`isVonNeumannRegular_of_isReduced_of_krullDimLE_zero`).

The general statement proved is `TopRegularOfDimOne.P_31_of_krullDimLE_one`: *any* commutative
domain of Krull dimension `≤ 1` with nonzero Jacobson radical is top regular; the DVR condition
is used only to get dimension `≤ 1`.
-/

namespace TopRegularOfDimOne

variable {A : Type u} [CommRing A]

/-- `A ⧸ J(A)` is reduced for any commutative ring `A`. -/
theorem isReduced_quotient_jacobson : IsReduced (A ⧸ Ring.jacobson A) := by
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
  rw [Ideal.Quotient.eq_zero_iff_mem]
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf] at hn ⊢
  intro m hm
  exact (show Ideal.IsMaximal m from hm).isPrime.mem_of_pow_mem n (hn m hm)

/-- **A commutative domain of dimension `≤ 1` with `J ≠ 0` is top regular.** -/
theorem P_31_of_krullDimLE_one [IsDomain A] [Ring.KrullDimLE 1 A]
    (hJ : Ring.jacobson A ≠ ⊥) : P_31 A := by
  have : IsReduced (A ⧸ Ring.jacobson A) := isReduced_quotient_jacobson
  have : Ring.KrullDimLE 0 (A ⧸ Ring.jacobson A) := by
    refine Ring.KrullDimLE.mk₀ fun Q hQ => ?_
    have hc : (Q.comap (Ideal.Quotient.mk (Ring.jacobson A))).IsPrime := Ideal.comap_isPrime _ Q
    have hle : Ring.jacobson A ≤ Q.comap (Ideal.Quotient.mk (Ring.jacobson A)) := fun x hx => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Q.zero_mem
    have hne : Q.comap (Ideal.Quotient.mk (Ring.jacobson A)) ≠ ⊥ :=
      fun h => hJ (le_bot_iff.mp (h ▸ hle))
    have hmax := Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹_› _ hne hc
    have := Ideal.IsMaximal.map_of_surjective_of_ker_le (f := Ideal.Quotient.mk (Ring.jacobson A))
      (m := Q.comap (Ideal.Quotient.mk (Ring.jacobson A))) Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hle)
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at this
  exact isVonNeumannRegular_of_isReduced_of_krullDimLE_zero

end TopRegularOfDimOne

variable {R : Type u} [Ring R]

/-- **T_101041** (matching `T_101041/LOG.yaml`, `0:153 ∧ ¬0:6 ⟹ 0:31`): *an almost Dedekind domain
that is not semiprimitive is top regular.* -/
@[dart_ring_theorem]
theorem T_101041 : P_153 R ∧ ¬ P_6 R → P_31 R := by
  rintro ⟨⟨hc, hd, hp⟩, h6⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  rcases hp with hF | hloc
  · exfalso
    apply h6
    let := hF.toField
    exact (Ideal.eq_bot_or_top _).resolve_right (Ring.jacobson_lt_top (R := R)).ne
  · have : Ring.KrullDimLE 1 R := AlmostDedekindDim.krullDimLE_one_of_forall_dvr hloc
    exact TopRegularOfDimOne.P_31_of_krullDimLE_one h6

end DartLean
