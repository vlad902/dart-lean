module

public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_67.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_67.P_14
public import DartLean.Slop.Rings.R_67.Socle
public import DartLean.Slop.Rings.R_67.Symbol
public import DartLean.Slop.EventuallyToeplitz.SterSNilpotents

@[expose] public section

namespace DartLean

/-- `R_67` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_67_zeroDivisors_eq (prm : R_67.Param) : zeroDivisors (R_67 prm) = (units (R_67 prm))ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr (P_14_R_67 prm)

/-- **Idempotents**: `R_67` is a ring of operators, and its idempotents are the projections (onto a
submodule along a complement) that it contains. -/
theorem R_67_mem_idempotents_iff (prm : R_67.Param.{u}) (x : (R_67 prm)) :
    x ∈ idempotents (R_67 prm) ↔
      ∃ (p q : Submodule ((R_70F prm)ᵐᵒᵖ) (SterS.W (R_70F prm))) (h : IsCompl p q),
        ((show ↥(R_67.sub prm) from x) : SterS.E (R_70F prm)) = p.projection q h :=
  subring_isIdempotentElem_iff_exists_projection _ (show ↥(R_67.sub prm) from x)

/-- `idempotents (R_67 prm)` as a set (`R_67_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_67_idempotents_eq (prm : R_67.Param.{u}) :
    (idempotents (R_67 prm) : Set ((R_67 prm))) =
      {x : (R_67 prm) | ∃ (p q : Submodule ((R_70F prm)ᵐᵒᵖ) (SterS.W (R_70F prm)))
        (h : IsCompl p q), ((show ↥(R_67.sub prm) from x) : SterS.E (R_70F prm)) = p.projection q h}
        :=
  Set.ext fun y => R_67_mem_idempotents_iff (x := y)

/-- **`SUB_8` (left socle)**: `M_fin(I_B)`, the matrices with finitely many nonzero entries, each of
finite rank (symbol `0` in `B = S(F, F)`) (`R_67.L.mem_socle_iff`, in `Socle.lean`). -/
theorem R_67_mem_socle_iff (prm : R_67.Param.{u}) (x : R_67 prm) :
    x ∈ Ring.socle (R_67 prm) ↔ SterS.FinEntries x.val ∧
      ∀ i j, SterS.symbol (F_67 prm) (F_67 prm) (SterS.entry x.val i j) = 0 :=
  R_67.L.mem_socle_iff x

/-- `Ring.socle (R_67 prm)` as a set (`R_67_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_67_socle_eq (prm : R_67.Param.{u}) :
    (Ring.socle (R_67 prm) : Set (R_67 prm)) =
      {x : R_67 prm | SterS.FinEntries x.val ∧ ∀ i j, SterS.symbol (F_67 prm) (F_67 prm)
        (SterS.entry x.val i j) = 0} :=
  Set.ext fun y => R_67_mem_socle_iff (x := y)

/-- **`SUB_7` (right socle)**: also `M_fin(I_B)` (`R_67` is semiprime). -/
theorem R_67_mem_socle_op_iff (prm : R_67.Param.{u}) (x : (R_67 prm)ᵐᵒᵖ) :
    x ∈ Ring.socle (R_67 prm)ᵐᵒᵖ ↔ SterS.FinEntries x.unop.val ∧
      ∀ i j, SterS.symbol (F_67 prm) (F_67 prm) (SterS.entry x.unop.val i j) = 0 :=
  R_67.L.op_mem_socle_op_iff x.unop

/-- `Ring.socle (R_67 prm)ᵐᵒᵖ` as a set (`R_67_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_67_socle_op_eq (prm : R_67.Param.{u}) :
    (Ring.socle (R_67 prm)ᵐᵒᵖ : Set ((R_67 prm)ᵐᵒᵖ)) =
      {x : (R_67 prm)ᵐᵒᵖ | SterS.FinEntries x.unop.val ∧ ∀ i j, SterS.symbol (F_67 prm) (F_67 prm)
        (SterS.entry x.unop.val i j) = 0} :=
  Set.ext fun y => R_67_mem_socle_op_iff (x := y)

/-- **Units** (`SUBSET_000002`): `R_67` is von Neumann regular inside the column-finite matrices
over `R₇₀`, so its units are exactly the matrices bijective as operators on `R₇₀^(ℕ)`
(`subring_isUnit_iff_bijective_of_regular`). -/
theorem R_67_mem_units_iff (prm : R_67.Param.{u}) (x : R_67 prm) :
    x ∈ units (R_67 prm) ↔
      Function.Bijective ((show ↥(R_67.sub prm) from x) : SterS.E (R_70F prm)) :=
  subring_isUnit_iff_bijective_of_regular (R_67.sub prm) (P_14_R_67 prm x)

/-- `units (R_67 prm)` as a set (`R_67_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_67_units_eq (prm : R_67.Param.{u}) :
    (units (R_67 prm) : Set (R_67 prm)) =
      {x : R_67 prm | Function.Bijective ((show ↥(R_67.sub prm) from x) : SterS.E (R_70F prm))} :=
  Set.ext fun y => R_67_mem_units_iff (x := y)

/-- Powers of `κ(λ) + N` (with `N` finite) are `κ(λᵏ) + N'` (with `N'` finite). -/
theorem R_67.pow_eq_kappa_add {prm : R_67.Param.{u}} {lam : F_67 prm} {N : SterS.E (R_70F prm)}
    (hN : SterS.FinEntries N) (k : ℕ) :
    ∃ N' : SterS.E (R_70F prm), SterS.FinEntries N' ∧
      (R_67.kappa prm lam + N) ^ k = R_67.kappa prm (lam ^ k) + N' := by
  induction k with
  | zero => exact ⟨0, SterS.finEntries_zero, by rw [pow_zero, pow_zero, map_one, add_zero]⟩
  | succ k ih =>
    obtain ⟨M, hM, hk⟩ := ih
    refine ⟨R_67.kappa prm (lam ^ k) * N + M * R_67.kappa prm lam + M * N, ?_, ?_⟩
    · rw [R_67.kappa_eq, R_67.kappa_eq]
      exact ((hN.diag_mul _).add (hM.mul_diag _)).add (hM.mul hN)
    · rw [pow_succ, hk, pow_succ, map_mul]
      noncomm_ring

/-- **Nilpotents** (`SUBSET_000003`): `x ∈ R_67` is nilpotent iff its rows vanish past some `N`
(so its scalar part `λ` is `0`) and its top-left `N × N` block is a nilpotent matrix over `R₇₀`. -/
theorem R_67_mem_nilpotents_iff (prm : R_67.Param.{u}) (x : R_67 prm) :
    x ∈ nilpotents (R_67 prm) ↔
      ∃ N, SterS.RowsVanish N ((show ↥(R_67.sub prm) from x) : SterS.E (R_70F prm)) ∧
        IsNilpotent (SterS.blk N ((show ↥(R_67.sub prm) from x) : SterS.E (R_70F prm))) := by
  change IsNilpotent x ↔ _
  rw [← IsNilpotent.map_iff (f := (R_67.sub prm).subtype) Subtype.val_injective]
  constructor
  · intro h
    obtain ⟨lam, N, hN, hx⟩ := x.property
    obtain ⟨k, hk⟩ := h
    obtain ⟨N', hN', hpow⟩ := R_67.pow_eq_kappa_add (lam := lam) hN k
    have hx' : (R_67.sub prm).subtype x = R_67.kappa prm lam + N := hx
    rw [hx', hpow] at hk
    have hfin : SterS.FinEntries (R_67.kappa prm (lam ^ k)) := by
      rw [eq_neg_of_add_eq_zero_left (G := SterS.E (R_70F prm)) hk]
      exact hN'.neg
    have hlam : lam = 0 := eq_zero_of_pow_eq_zero (R_67.eq_zero_of_finEntries_kappa hfin)
    have hxN : (R_67.sub prm).subtype x = N := by rw [hx', hlam, map_zero, zero_add]
    obtain ⟨S, -, hS⟩ := hN
    have hrv : SterS.RowsVanish (S.sup id + 1) N := fun v i hi =>
      SterS.FinEntries.apply_eq_zero hS v fun hmem => by
        have := Finset.le_sup (f := id) hmem
        simp only [id] at this
        omega
    rw [← hxN] at hrv
    refine ⟨_, hrv, (SterS.isNilpotent_iff_blk hrv).mp ⟨k, ?_⟩⟩
    rw [hx', hpow, hk]
  · rintro ⟨N, hN, hB⟩
    exact (SterS.isNilpotent_iff_blk hN).mpr hB

/-- `nilpotents (R_67 prm)` as a set (`R_67_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_67_nilpotents_eq (prm : R_67.Param.{u}) :
    (nilpotents (R_67 prm) : Set (R_67 prm)) =
      {x : R_67 prm | ∃ N, SterS.RowsVanish N ((show ↥(R_67.sub prm) from x) : SterS.E (R_70F prm)) ∧
        IsNilpotent (SterS.blk N ((show ↥(R_67.sub prm) from x) : SterS.E (R_70F prm)))} :=
  Set.ext fun y => R_67_mem_nilpotents_iff (x := y)

end DartLean
