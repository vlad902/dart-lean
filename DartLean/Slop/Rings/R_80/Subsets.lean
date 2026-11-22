module

public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_80.OpenMapping
public import DartLean.Slop.Rings.R_80.Socle

@[expose] public section

namespace DartLean

universe u

/-- **Idempotents**: `R_80` is a ring of operators, and its idempotents are the projections (onto a
submodule along a complement) that it contains. -/
theorem R_80_mem_idempotents_iff (prm : R_80.Param.{u}) (x : (R_80 prm)) :
    x ∈ idempotents (R_80 prm) ↔
      ∃ (p q : Submodule (F_80 prm) (Z_80 prm)) (h : IsCompl p q),
        ((show ↥(R_80.sub prm) from x) : E_80 prm) = p.projection q h :=
  subring_isIdempotentElem_iff_exists_projection _ (show ↥(R_80.sub prm) from x)

/-- `idempotents (R_80 prm)` as a set (`R_80_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_80_idempotents_eq (prm : R_80.Param.{u}) :
    (idempotents (R_80 prm) : Set ((R_80 prm))) =
      {x : (R_80 prm) | ∃ (p q : Submodule (F_80 prm) (Z_80 prm)) (h : IsCompl p q),
        ((show ↥(R_80.sub prm) from x) : E_80 prm) = p.projection q h} :=
  Set.ext fun y => R_80_mem_idempotents_iff (x := y)

/-- **Units** (`SUBSET_000002`): an element of O'Meara's algebra is a unit iff it is bijective as
an operator on `Z = X × Y`.  The inverse of a bijective element is automatically again in `B`
(open mapping for continuous operators on `F^ℕ × F^(ℕ)`, `R_80.inv_mem_sub`). -/
theorem R_80_mem_units_iff (prm : R_80.Param.{u}) (x : R_80 prm) :
    x ∈ units (R_80 prm) ↔
      Function.Bijective ((show ↥(R_80.sub prm) from x) : E_80 prm) := by
  refine ⟨fun h => Module.End.isUnit_iff _ |>.mp (h.map (R_80.sub prm).subtype), fun hb => ?_⟩
  set f : E_80 prm := ((show ↥(R_80.sub prm) from x) : E_80 prm)
  let e := LinearEquiv.ofBijective f hb
  let y : ↥(R_80.sub prm) := ⟨(e.symm : E_80 prm), R_80.inv_mem_sub (show f ∈ R_80.sub prm from
    (show ↥(R_80.sub prm) from x).property) hb⟩
  refine isUnit_iff_exists.mpr ⟨y, Subtype.ext (LinearMap.ext fun w => ?_),
    Subtype.ext (LinearMap.ext fun w => ?_)⟩
  · exact e.apply_symm_apply w
  · exact e.symm_apply_apply w

/-- `units (R_80 prm)` as a set (`R_80_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_80_units_eq (prm : R_80.Param.{u}) :
    (units (R_80 prm) : Set (R_80 prm)) =
      {x : R_80 prm | Function.Bijective ((show ↥(R_80.sub prm) from x) : E_80 prm)} :=
  Set.ext fun y => R_80_mem_units_iff (x := y)

namespace R_80

variable {prm : R_80.Param.{u}}

/-- The `0`-th coordinate functional of `Y`, a continuous functional. -/
noncomputable def phiY0 (prm : R_80.Param.{u}) : Z_80 prm →ₗ[F_80 prm] F_80 prm :=
  Finsupp.lapply 0 ∘ₗ LinearMap.snd (F_80 prm) (X_80 prm) (Y_80 prm)

theorem phiY0_cont : Admissible prm (phiY0 prm) := ⟨∅, fun u _ => by simp [phiY0]⟩

theorem phiY0_apply : phiY0 prm (0, Finsupp.single 0 1) = 1 := by simp [phiY0]

end R_80

/-- Zero divisors of `B` as a subring of `End_F(Z)` (see `R_80_mem_zeroDivisors_iff`). -/
theorem R_80.mem_zeroDivisors_sub_iff (prm : R_80.Param.{u}) (x : ↥(R_80.sub prm)) :
    x ∈ zeroDivisors ↥(R_80.sub prm) ↔
      ¬ Function.Injective (x : E_80 prm) ∨
        ∃ φ : Z_80 prm →ₗ[F_80 prm] F_80 prm, R_80.Admissible prm φ ∧ φ ≠ 0 ∧
          φ ∘ₗ (x : E_80 prm) = 0 := by
  classical
  set f : E_80 prm := (x : E_80 prm) with hfdef
  have hfx : ∀ y : ↥(R_80.sub prm), ((x * y : ↥(R_80.sub prm)) : E_80 prm) = f * y := fun _ => rfl
  have hxf : ∀ y : ↥(R_80.sub prm), ((y * x : ↥(R_80.sub prm)) : E_80 prm) = y * f := fun _ => rfl
  -- left: `x * y = 0` for some `y ≠ 0` iff `f` is not injective
  have hL : (¬ ∀ y : ↥(R_80.sub prm), x * y = 0 → y = 0) ↔ ¬ Function.Injective f := by
    constructor
    · intro h hinj
      push Not at h
      obtain ⟨y, hxy, hy⟩ := h
      apply hy
      refine Subtype.ext (LinearMap.ext fun w => hinj ?_)
      have := congrArg (fun g : ↥(R_80.sub prm) => (g : E_80 prm) w) hxy
      simp only [hfx] at this
      simpa using this
    · intro hinj h
      apply hinj
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      let y : ↥(R_80.sub prm) := ⟨(R_80.phiY0 prm).smulRight z,
        R_80.smulRight_mem_sub R_80.phiY0_cont z⟩
      have hy0 : x * y = 0 := Subtype.ext (LinearMap.ext fun w => by
        rw [hfx]; simp [y, LinearMap.smulRight_apply, hz])
      have := congrArg (fun g : ↥(R_80.sub prm) => (g : E_80 prm) (0, Finsupp.single 0 1))
        (h y hy0)
      simpa [y, LinearMap.smulRight_apply, R_80.phiY0_apply] using this
  -- right: `y * x = 0` for some `y ≠ 0` iff a nonzero continuous functional kills `f`
  have hR : (¬ ∀ y : ↥(R_80.sub prm), y * x = 0 → y = 0) ↔
      ∃ φ : Z_80 prm →ₗ[F_80 prm] F_80 prm, R_80.Admissible prm φ ∧ φ ≠ 0 ∧ φ ∘ₗ f = 0 := by
    constructor
    · intro h
      push Not at h
      obtain ⟨y, hyx, hy⟩ := h
      have hyf : (y : E_80 prm) * f = 0 := by rw [← hxf, hyx]; rfl
      have hy' : (y : E_80 prm) ≠ 0 := fun h0 => hy (Subtype.ext h0)
      obtain ⟨w, hw⟩ : ∃ w, (y : E_80 prm) w ≠ 0 := by
        by_contra hc; push Not at hc; exact hy' (LinearMap.ext hc)
      by_cases h1 : ((y : E_80 prm) w).1 = 0
      · have h2 : ((y : E_80 prm) w).2 ≠ 0 := fun h2 => hw (Prod.ext h1 h2)
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h2
        obtain ⟨S, -, hS, -⟩ := y.property.2
        refine ⟨Finsupp.lapply i ∘ₗ LinearMap.snd _ _ _ ∘ₗ (y : E_80 prm),
          ⟨S, fun u hu => by simp [hS u hu]⟩, fun h0 => hi ?_, ?_⟩
        · simpa using LinearMap.congr_fun h0 w
        · rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← Module.End.mul_eq_comp, hyf]
          simp
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp h1
        obtain ⟨S, hS⟩ := y.property.1 i
        refine ⟨LinearMap.proj (R := F_80 prm) (φ := fun _ : ℕ => F_80 prm) i ∘ₗ
          LinearMap.fst _ _ _ ∘ₗ (y : E_80 prm), ⟨S, fun u hu => by simp [hS u hu]⟩,
          fun h0 => hi ?_, ?_⟩
        · simpa using LinearMap.congr_fun h0 w
        · rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← Module.End.mul_eq_comp, hyf]
          simp
    · rintro ⟨φ, hφ, hφ0, hφf⟩ h
      let z : Z_80 prm := (0, Finsupp.single 0 1)
      let y : ↥(R_80.sub prm) := ⟨φ.smulRight z, R_80.smulRight_mem_sub hφ z⟩
      have hy0 : y * x = 0 := Subtype.ext (LinearMap.ext fun w => by
        rw [hxf]
        have : φ (f w) = 0 := LinearMap.congr_fun hφf w
        simp [y, LinearMap.smulRight_apply, this])
      apply hφ0
      refine LinearMap.ext fun w => ?_
      have := congrArg (fun g : ↥(R_80.sub prm) => ((g : E_80 prm) w).2 0) (h y hy0)
      simpa [y, LinearMap.smulRight_apply, z] using this
  rw [← hL, ← hR]
  simp only [zeroDivisors, Set.mem_ofPred_eq, mem_nonZeroDivisors_iff, not_and_or]


/-- **Zero divisors** (`SUBSET_000009`): `x ∈ R_80` is a zero divisor iff, as an operator on
`Z = X × Y`, it is not injective or it is killed by a nonzero continuous (`R_80.Admissible`) functional (i.e. its
range is not dense: `B` is the ring of continuous operators). -/
theorem R_80_mem_zeroDivisors_iff (prm : R_80.Param.{u}) (x : R_80 prm) :
    x ∈ zeroDivisors (R_80 prm) ↔
      ¬ Function.Injective ((show ↥(R_80.sub prm) from x) : E_80 prm) ∨
        ∃ φ : Z_80 prm →ₗ[F_80 prm] F_80 prm, R_80.Admissible prm φ ∧ φ ≠ 0 ∧
          φ ∘ₗ ((show ↥(R_80.sub prm) from x) : E_80 prm) = 0 :=
  R_80.mem_zeroDivisors_sub_iff prm x

/-- `zeroDivisors (R_80 prm)` as a set (`R_80_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_80_zeroDivisors_eq (prm : R_80.Param.{u}) :
    (zeroDivisors (R_80 prm) : Set (R_80 prm)) =
      {x : R_80 prm | ¬ Function.Injective ((show ↥(R_80.sub prm) from x) : E_80 prm) ∨ ∃ φ : Z_80
        prm →ₗ[F_80 prm] F_80 prm, R_80.Admissible prm φ ∧ φ ≠ 0 ∧ φ ∘ₗ
        ((show ↥(R_80.sub prm) from x) : E_80 prm) = 0} :=
  Set.ext fun y => R_80_mem_zeroDivisors_iff (x := y)

open R_80 in
/-- `Ring.socle (R_80 prm)` as a set (`R_80_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_80_socle_eq (prm : R_80.Param.{u}) :
    (Ring.socle (R_80 prm) : Set (R_80 prm)) =
      {x : R_80 prm | (LinearMap.range (toEnd prm x)).FG} :=
  Set.ext fun y => R_80_mem_socle_iff (x := y)

open R_80 in
/-- `Ring.socle (R_80 prm)ᵐᵒᵖ` as a set (`R_80_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_80_socle_op_eq (prm : R_80.Param.{u}) :
    (Ring.socle (R_80 prm)ᵐᵒᵖ : Set ((R_80 prm)ᵐᵒᵖ)) =
      {x : (R_80 prm)ᵐᵒᵖ | (LinearMap.range (toEnd prm x.unop)).FG} :=
  Set.ext fun y => R_80_mem_socle_op_iff (x := y)

end DartLean
