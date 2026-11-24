module

public import DartLean.Slop.Rings.R_81.Properties
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_81.Socle
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

/-- `R_81` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_81_zeroDivisors_eq (prm : R_81.Param) :
    zeroDivisors (R_81 prm) = (units (R_81 prm))ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr (P_14_R_81 prm)

/-- **Idempotents**: `R_81` is a ring of operators, and its idempotents are the projections (onto a
submodule along a complement) that it contains. -/
theorem R_81_mem_idempotents_iff (prm : R_81.Param.{u}) (x : (R_81 prm)) :
    x ∈ idempotents (R_81 prm) ↔
      ∃ (p q : Submodule (F_81 prm) (GoodearlBergman.K (F_81 prm))) (h : IsCompl p q),
        ((show ↥(GoodearlBergman.Qsub (F_81 prm)) from x) : GoodearlBergman.E (F_81 prm)) = p.projection q h :=
  subring_isIdempotentElem_iff_exists_projection _ (show ↥(GoodearlBergman.Qsub (F_81 prm)) from x)

/-- `idempotents (R_81 prm)` as a set (`R_81_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_81_idempotents_eq (prm : R_81.Param.{u}) :
    (idempotents (R_81 prm) : Set ((R_81 prm))) =
      {x : (R_81 prm) | ∃ (p q : Submodule (F_81 prm) (GoodearlBergman.K (F_81 prm)))
        (h : IsCompl p q),
        ((show ↥(GoodearlBergman.Qsub (F_81 prm)) from x) : GoodearlBergman.E (F_81 prm)) =
        p.projection q h} :=
  Set.ext fun y => R_81_mem_idempotents_iff (x := y)

/-- **Units** (`SUBSET_000002`): `R_81` is a von Neumann regular ring of operators on `K`, so its
units are exactly the operators that are bijective (`subring_isUnit_iff_bijective_of_regular`). -/
theorem R_81_mem_units_iff (prm : R_81.Param.{u}) (x : R_81 prm) :
    x ∈ units (R_81 prm) ↔
      Function.Bijective ((show ↥(GoodearlBergman.Qsub (F_81 prm)) from x) :
        GoodearlBergman.E (F_81 prm)) :=
  subring_isUnit_iff_bijective_of_regular (GoodearlBergman.Qsub (F_81 prm)) (P_14_R_81 prm x)

/-- `units (R_81 prm)` as a set (`R_81_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_81_units_eq (prm : R_81.Param.{u}) :
    (units (R_81 prm) : Set (R_81 prm)) =
      {x : R_81 prm | Function.Bijective
        ((show ↥(GoodearlBergman.Qsub (F_81 prm)) from x) : GoodearlBergman.E (F_81 prm))} :=
  Set.ext fun y => R_81_mem_units_iff (x := y)

open R_81 in
/-- `Ring.socle (R_81 prm)` as a set (`R_81_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_81_socle_eq (prm : R_81.Param.{u}) :
    (Ring.socle (R_81 prm) : Set (R_81 prm)) =
      {x : R_81 prm | (LinearMap.range (toEnd prm x)).FG} :=
  Set.ext fun y => R_81_mem_socle_iff (x := y)

namespace R_81

/-- **The nilpotency test of `R_81`**: the symbol `ψ(x) ∈ F((t))` vanishes, the range `x(K)` of the
operator `x` is finite-dimensional (of dimension `d`), and the characteristic polynomial of `x`
restricted to its invariant range `x(K)` is `X ^ d`. -/
def RangeCharpolyNil (prm : R_81.Param.{u}) (x : R_81 prm) : Prop :=
  GoodearlBergman.psiQ (F_81 prm) x = 0 ∧
    ∃ _ : Module.Finite (F_81 prm) (LinearMap.range (toEnd prm x)),
      LinearMap.charpoly ((toEnd prm x).restrict (p := LinearMap.range (toEnd prm x))
          (q := LinearMap.range (toEnd prm x)) (fun v _ => LinearMap.mem_range_self _ v)) =
        Polynomial.X ^ Module.finrank (F_81 prm) (LinearMap.range (toEnd prm x))

/-- `x` is nilpotent iff it satisfies the symbol and characteristic-polynomial test. -/
theorem isNilpotent_iff_rangeCharpolyNil (prm : R_81.Param.{u}) (x : R_81 prm) :
    IsNilpotent x ↔ RangeCharpolyNil prm x := by
  have hinj := toEnd_injective prm
  have hnil : IsNilpotent x ↔ IsNilpotent (toEnd prm x) := by
    constructor
    · exact fun h => h.map (toEnd prm)
    · rintro ⟨n, hn⟩
      exact ⟨n, hinj (by rw [map_pow, hn, map_zero])⟩
  rw [hnil]
  have hmaps : ∀ v ∈ LinearMap.range (toEnd prm x), toEnd prm x v ∈ LinearMap.range (toEnd prm x) :=
    fun v _ => LinearMap.mem_range_self _ v
  constructor
  · intro hN
    have hpsi : GoodearlBergman.psiQ (F_81 prm) x = 0 := by
      obtain ⟨n, hn⟩ := hN
      have : (GoodearlBergman.psiQ (F_81 prm) x) ^ n = 0 := by
        rw [← map_pow]
        have : x ^ n = 0 := hinj (by rw [map_pow, hn, map_zero])
        rw [this, map_zero]
      exact pow_eq_zero_iff'.mp this |>.1
    have hJ := GoodearlBergman.isJ_of_mem_Qsub_of_psi_eq_zero
      (x := ((show ↥(GoodearlBergman.Qsub (F_81 prm)) from x) : GoodearlBergman.E (F_81 prm)))
      (show ↥(GoodearlBergman.Qsub (F_81 prm)) from x).property hpsi
    have : Module.Finite (F_81 prm) (LinearMap.range (toEnd prm x)) := hJ.1
    refine ⟨hpsi, ‹_›, ?_⟩
    have hG : IsNilpotent ((toEnd prm x).restrict hmaps) := Module.End.isNilpotent.restrict hmaps hN
    exact (LinearMap.isNilpotent_iff_charpoly _).mp hG
  · rintro ⟨hpsi, hfin, hc⟩
    have hFG : (LinearMap.range (toEnd prm x)).FG := Module.Finite.iff_fg.mp hfin
    refine (isNilpotent_iff_pow_finrank_range_succ _ hFG).mpr ?_
    have := LinearMap.aeval_self_charpoly ((toEnd prm x).restrict hmaps)
    rw [hc, map_pow, Polynomial.aeval_X] at this
    refine LinearMap.ext fun v => ?_
    rw [pow_succ, mul_apply_eq_comp, LinearMap.zero_apply]
    have h2 := LinearMap.congr_fun this ⟨toEnd prm x v, LinearMap.mem_range_self _ v⟩
    rw [Module.End.pow_restrict, LinearMap.restrict_apply, LinearMap.zero_apply] at h2
    exact congrArg Subtype.val h2

end R_81

/-- **Nilpotents of `R_81`** (`SUBSET_000003`): the elements with vanishing symbol whose operator is
nilpotent of the expected shape, i.e. whose restriction to the finite-dimensional range `x(K)` has
characteristic polynomial `X ^ dim x(K)`. -/
@[dart_ring_fact]
theorem R_81_nilpotents_eq (prm : R_81.Param.{u}) :
    (nilpotents (R_81 prm) : Set (R_81 prm)) = {x : R_81 prm | R_81.RangeCharpolyNil prm x} :=
  Set.ext fun x => R_81.isNilpotent_iff_rangeCharpolyNil prm x

end DartLean
