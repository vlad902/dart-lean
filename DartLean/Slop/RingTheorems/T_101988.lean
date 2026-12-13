module

public import DartLean.Slop.FPF.FPFHullUnitAssembly
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.FPF.FPFHullFiniteType

@[expose] public section

/-! # T_101988 — Co-Hopfian finitely pseudo-Frobenius rings are self-injective

The quotient of the endomorphism ring of an injective hull by its essential-kernel ideal
is biregular and has a full abelian idempotent. In each simple quotient, basis selection
from a finite frame at this idempotent converts a trace into a unit. Central-idempotent
patching lifts the local units to a unit of the hull quotient. The underlying endomorphism
maps the regular module and a prescribed hull vector into the regular module.
Co-Hopficity makes its restriction to the regular module surjective.
-/

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- Left-handed formulation of the co-Hopfian FPF self-injectivity theorem. -/
theorem T_101988_left : P_79.left R ∧ P_83.left R → P_80.left R := by
  rintro ⟨h79, h83⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  let Q := Module.End R E ⧸ QCNonIBN.singularIdeal R E
  obtain ⟨e, he, hab, hfull⟩ := FPFHullTrace.exists_full_abelianIdem hι h79
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
    (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hι.injective_module)
  let ε : Q := e.unop
  have hε : IsIdempotentElem ε := congrArg unop he.eq
  have hεop : IsIdempotentElem (op ε) := by change IsIdempotentElem e; exact he
  have hDop : P_12 hεop.Corner := P_12_corner_of_isAbelianIdem hreg he hab
  have hD : P_12 hε.Corner := (P_12.symmetric_iff _).mpr
    (P_12.well_defined (opCornerEquiv' hε hεop).symm hDop)
  obtain ⟨m, a, b, hs⟩ := Corner.exists_sum_mul_mul_eq_one hfull
  have hs' : ∑ i, (b i).unop * ε * (a i).unop = 1 := by
    have H := congrArg ((opAddEquiv : Q ≃+ Qᵐᵒᵖ).symm) hs
    rw [map_sum] at H
    change ∑ i, (b i).unop * (ε * (a i).unop) = 1 at H
    simpa only [mul_assoc] using H
  obtain ⟨k, H, hH⟩ := FPFHullTrace.exists_trace_assembly_of_support
    (FPFHullTrace.exists_central_support hι h79)
    (FPFHullTrace.multiplierClass hι).range
    (fun c hc hcc => FPFHullTrace.center_idempotent_mem_range hι h79 hc hcc)
    hε hD (fun i => (b i).unop) (fun i => (a i).unop) hs'
  refine FPFHullTrace.injective_of_trace_assembly hι h79 h83 H ?_
  intro n d hd
  obtain ⟨t, i, j, c, hu⟩ := hH d hd
  choose r hr using fun l => (c l).property
  refine ⟨t, i, fun l => some (j l), r, ?_⟩
  simpa only [hr, Option.elim_some] using hu

/-- A right FPF, right co-Hopfian ring is right self-injective. -/
@[dart_ring_theorem]
theorem T_101988 : P_79.right R ∧ P_83.right R → P_80.right R :=
  T_101988_left (R := Rᵐᵒᵖ)

end DartLean
