module

public import DartLean.Slop.Rings.R_173.Properties
public import DartLean.Slop.Rings.R_173.Def
public import DartLean.Slop.Rings.R_93.Subsets
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_173.P_13
public import DartLean.Slop.Socle.SocleSingularConstructions

@[expose] public section

namespace DartLean

open EndFinsupp

/-- The units of `ℚ·1 + FM_ω(ℚ) ⊆ End(ℚ^(ℕ))` are exactly its bijective elements: the inverse
of `q + F` is `q⁻¹ - q⁻¹ x⁻¹ F`, again of this form (`FM` is a left ideal). -/
theorem R_173_mem_units_iff (x : R_173) :
    x ∈ units R_173 ↔ Function.Bijective (R_173Sub.val x : Module.End ℚ (ℕ →₀ ℚ)) := by
  let x' : ↥R_173Sub := x
  change IsUnit x' ↔ _
  constructor
  · intro hx
    have hu : IsUnit (R_173Sub.val x' : Module.End ℚ (ℕ →₀ ℚ)) := hx.map R_173Sub.val
    exact (Module.End.isUnit_iff _).mp hu
  · intro hb
    set xe : Module.End ℚ (ℕ →₀ ℚ) := (x' : Module.End ℚ (ℕ →₀ ℚ)) with hxe
    obtain ⟨u, hu⟩ := (Module.End.isUnit_iff xe).mpr hb
    obtain ⟨q, hq⟩ := x'.property
    set Y : Module.End ℚ (ℕ →₀ ℚ) := ↑u⁻¹
    have hxY : xe * Y = 1 := by rw [← hu]; exact u.mul_inv
    have hYx : Y * xe = 1 := by rw [← hu]; exact u.inv_mul
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero] at hq
      replace hq := R_173FM_subset_R_58S hq
      have h1 : (1 : R_15) ∈ R_58S := by
        have := TwoSidedIdeal.mul_mem_right R_58S xe Y hq
        rwa [hxY] at this
      exact R_58S_ne_top (eq_top_iff.mpr fun y _ => by
        simpa using TwoSidedIdeal.mul_mem_left R_58S y 1 h1)
    have hYmem : Y ∈ R_173Sub := by
      refine ⟨q⁻¹, ?_⟩
      have heq : Y - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q⁻¹ =
          Y * -(q⁻¹ • (xe - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q)) := by
        have hYxv : ∀ v, Y (xe v) = v := fun v => by simpa using LinearMap.congr_fun hYx v
        refine LinearMap.ext fun v => ?_
        simp [Module.algebraMap_end_apply, map_smul, hYxv, smul_smul, inv_mul_cancel₀ hq0,
          sub_eq_add_neg, add_comm]
      rw [heq]
      exact R_173FM_mul_mem_left Y (R_173FM_neg_mem (R_173FM_smul_mem q⁻¹ hq))
    exact ⟨⟨x', ⟨Y, hYmem⟩, Subtype.ext hxY, Subtype.ext hYx⟩, rfl⟩

/-- `units R_173` as a set (`R_173_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_173_units_eq :
    (units R_173 : Set R_173) =
      {x : R_173 | Function.Bijective (R_173Sub.val x : Module.End ℚ (ℕ →₀ ℚ))} :=
  Set.ext fun y => R_173_mem_units_iff (x := y)

/-- `R_173 ⊆ R_93`, as `ℚ`-algebras. -/
noncomputable def R_173.toR_93 : R_173 →ₐ[ℚ] R_93 := Subalgebra.inclusion R_173Sub_le_R_93Sub

/-- An element of `R_173 = ℚ·1 + FM` with scalar part `0` lies in `FM`. -/
theorem R_173.toEnd_mem_FM_of_toQ_eq_zero {x : R_173} (hx : R_93.toQ (R_173.toR_93 x) = 0) :
    R_173.toEnd x ∈ R_173FM := by
  obtain ⟨q, hq⟩ := mem_R_173Sub.mp x.property
  have hq0 : q = 0 := by
    rw [← hx]
    exact (R_93.scalarPart_eq (x := R_173.toR_93 x) (R_173FM_subset_R_58S hq)).symm
  rw [hq0, map_zero, sub_zero] at hq
  exact hq

/-- **Idempotents**: the projections `e` onto a subspace along a complement with `e ∈ FM` (finitely
many nonzero matrix entries), and their complements `1 - e`. -/
theorem R_173_mem_idempotents_iff (x : R_173) :
    x ∈ idempotents R_173 ↔
      ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), p.projection q h ∈ R_173FM ∧
        (R_173.toEnd x = p.projection q h ∨ R_173.toEnd x = 1 - p.projection q h) := by
  have hiff : ∀ y : R_173, IsIdempotentElem y ↔ IsIdempotentElem (R_173.toEnd y) := fun y => by
    change y * y = y ↔ R_173.toEnd y * R_173.toEnd y = R_173.toEnd y
    rw [← map_mul, R_173.toEnd_injective.eq_iff]
  have key : ∀ y : R_173, IsIdempotentElem y → R_93.toQ (R_173.toR_93 y) = 0 →
      ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), p.projection q h ∈ R_173FM ∧
        R_173.toEnd y = p.projection q h := by
    intro y hy hq
    have hT : IsIdempotentElem (R_173.toEnd y) := (hiff y).mp hy
    have he := LinearMap.IsIdempotentElem.eq_projection hT
    refine ⟨_, _, LinearMap.IsIdempotentElem.isCompl hT, ?_, he⟩
    rw [← he]
    exact R_173.toEnd_mem_FM_of_toQ_eq_zero hq
  constructor
  · intro hx
    rcases R_93.toQ_eq_zero_or_one_of_isIdempotentElem (hx.map R_173.toR_93) with h0 | h1
    · obtain ⟨p, q, h, hp, he⟩ := key x hx h0
      exact ⟨p, q, h, hp, Or.inl he⟩
    · obtain ⟨p, q, h, hp, he⟩ := key (1 - x) (IsIdempotentElem.one_sub hx)
        (by rw [map_sub, map_one, map_sub, map_one, h1, sub_self])
      refine ⟨p, q, h, hp, Or.inr ?_⟩
      rw [← he, map_sub, map_one, sub_sub_cancel]
  · rintro ⟨p, q, h, -, he | he⟩
    · exact (hiff x).mpr (he ▸ Submodule.isIdempotentElem_projection h)
    · exact (hiff x).mpr (he ▸ (Submodule.isIdempotentElem_projection h).one_sub)

/-- `idempotents R_173` as a set (`R_173_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_173_idempotents_eq :
    (idempotents R_173 : Set R_173) =
      {x : R_173 | ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), p.projection q h ∈ R_173FM ∧
        (R_173.toEnd x = p.projection q h ∨ R_173.toEnd x = 1 - p.projection q h)} :=
  Set.ext fun y => R_173_mem_idempotents_iff (x := y)

/-- **Zero divisors**: `R_173` is unit regular, so the zero divisors are the non-units, i.e. the
elements acting non-bijectively on `ℚ^(ℕ)`. -/
theorem R_173_mem_zeroDivisors_iff (x : R_173) :
    x ∈ zeroDivisors R_173 ↔ ¬ Function.Bijective (R_173Sub.val x : Module.End ℚ (ℕ →₀ ℚ)) := by
  have hvnr : IsVonNeumannRegular R_173 := fun y => by
    obtain ⟨u, hu⟩ := P_13_R_173 y
    exact ⟨u, hu⟩
  rw [zeroDivisors_eq_compl_units_of_vnr hvnr, Set.mem_compl_iff, R_173_mem_units_iff]

/-- `zeroDivisors R_173` as a set (`R_173_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_173_zeroDivisors_eq :
    (zeroDivisors R_173 : Set R_173) =
      {x : R_173 | ¬ Function.Bijective (R_173Sub.val x : Module.End ℚ (ℕ →₀ ℚ))} :=
  Set.ext fun y => R_173_mem_zeroDivisors_iff (x := y)

/-- **Nilpotents** of `ℚ + FM_ω(ℚ)`: the elements `F ∈ FM` (scalar part `0`) whose restriction
to `range F` has, in some basis of `range F`, characteristic polynomial `X ^ rank F`. -/
theorem R_173_mem_nilpotents_iff (x : R_173) :
    x ∈ nilpotents R_173 ↔ R_173.toEnd x ∈ R_173FM ∧
      ∃ (n : ℕ) (b : Module.Basis (Fin n) ℚ (LinearMap.range (R_173.toEnd x))),
        (LinearMap.toMatrix b b ((R_173.toEnd x).restrict
          fun v (_ : v ∈ LinearMap.range (R_173.toEnd x)) =>
            LinearMap.mem_range_self (R_173.toEnd x) v)).charpoly = Polynomial.X ^ n := by
  rw [← isNilpotent_and_fg_range_iff_exists_basis_charpoly]
  constructor
  · intro hx
    have hFM := R_173.toEnd_mem_FM_of_toQ_eq_zero
      (IsNilpotent.map (IsNilpotent.map hx R_173.toR_93) R_93.toQ).eq_zero
    exact ⟨hFM, IsNilpotent.map hx R_173.toEnd, mem_R_58S.mp (R_173FM_subset_R_58S hFM)⟩
  · rintro ⟨-, ⟨k, hk⟩, -⟩
    exact ⟨k, R_173.toEnd_injective (by rw [map_pow, hk, map_zero])⟩

/-- `nilpotents R_173` as a set (`R_173_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_173_nilpotents_eq :
    (nilpotents R_173 : Set R_173) =
      {x : R_173 | R_173.toEnd x ∈ R_173FM ∧
        ∃ (n : ℕ) (b : Module.Basis (Fin n) ℚ (LinearMap.range (R_173.toEnd x))),
          (LinearMap.toMatrix b b ((R_173.toEnd x).restrict
            fun v (_ : v ∈ LinearMap.range (R_173.toEnd x)) =>
              LinearMap.mem_range_self (R_173.toEnd x) v)).charpoly = Polynomial.X ^ n} :=
  Set.ext fun y => R_173_mem_nilpotents_iff (x := y)

theorem R_173.toEnd_algebraMap (q : ℚ) :
    R_173.toEnd (algebraMap ℚ R_173 q) = algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q :=
  R_173Sub.val.commutes q

/-- An element of `R_173 = ℚ·1 + FM` outside `FM` has nonzero scalar part `q`, and `q⁻¹` inverts it
modulo `FM` on both sides. -/
theorem R_173.exists_scalar_inv {x : R_173} (hx : R_173.toEnd x ∉ R_173FM) :
    ∃ q : ℚ, q ≠ 0 ∧ R_173.toEnd x - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q ∈ R_173FM := by
  obtain ⟨q, hq⟩ := mem_R_173Sub.mp x.property
  refine ⟨q, fun h0 => hx ?_, hq⟩
  rw [h0, map_zero, sub_zero] at hq
  exact hq

/-- **`SUB_8`**: the left socle of `R_173 = ℚ·1 + FM_ω(ℚ)` is `FM_ω(ℚ)`, the matrices with finitely
many nonzero entries.  `FM` is a sum of matrix units, each generating a minimal left ideal; an
element outside `FM` is a nonzero scalar plus an element of `FM`, hence invertible modulo `FM`, so a
larger socle would contain `1` and make `R_173` semisimple (`not_P_5_R_173`). -/
theorem R_173_mem_socle_iff (x : R_173) : x ∈ Ring.socle R_173 ↔ R_173.toEnd x ∈ R_173FM := by
  refine mem_socle_iff_of_exists_mul_sub_one (P := fun y => R_173.toEnd y ∈ R_173FM)
    (fun _ hy => mem_socle_of_finite_columns R_173.toEnd R_173.toEnd_injective
      R_173.rankOne_mem_range hy) (fun y hy => ?_) not_P_5_R_173 x
  obtain ⟨q, hq0, hq⟩ := R_173.exists_scalar_inv hy
  refine ⟨algebraMap ℚ R_173 q⁻¹, ?_⟩
  have : R_173.toEnd (algebraMap ℚ R_173 q⁻¹ * y - 1) =
      q⁻¹ • (R_173.toEnd y - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q) := by
    rw [map_sub, map_mul, map_one, R_173.toEnd_algebraMap, smul_sub,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one q, smul_mul_assoc, one_mul,
      smul_smul, inv_mul_cancel₀ hq0, one_smul]
  change R_173.toEnd _ ∈ R_173FM
  rw [this]
  exact R_173FM_smul_mem _ hq

/-- `Ring.socle R_173` as a set (`R_173_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_173_socle_eq :
    (Ring.socle R_173 : Set R_173) = {x : R_173 | R_173.toEnd x ∈ R_173FM} :=
  Set.ext fun y => R_173_mem_socle_iff (x := y)

/-- **`SUB_7`**: the right socle of `R_173` is also `FM_ω(ℚ)`. -/
theorem R_173_mem_socle_op_iff (x : R_173ᵐᵒᵖ) :
    x ∈ Ring.socle R_173ᵐᵒᵖ ↔ R_173.toEnd x.unop ∈ R_173FM := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  refine op_mem_socle_iff_of_exists_mul_sub_one (P := fun y => R_173.toEnd y ∈ R_173FM)
    (fun _ hy => op_mem_socle_of_finite_columns R_173.toEnd R_173.toEnd_injective
      R_173.rankOne_mem_range hy) (fun y hy => ?_) not_P_5_R_173 x
  obtain ⟨q, hq0, hq⟩ := R_173.exists_scalar_inv hy
  refine ⟨algebraMap ℚ R_173 q⁻¹, ?_⟩
  have : R_173.toEnd (y * algebraMap ℚ R_173 q⁻¹ - 1) =
      q⁻¹ • (R_173.toEnd y - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q) := by
    rw [map_sub, map_mul, map_one, R_173.toEnd_algebraMap, smul_sub,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one q, mul_smul_comm, mul_one,
      smul_smul, inv_mul_cancel₀ hq0, one_smul]
  change R_173.toEnd _ ∈ R_173FM
  rw [this]
  exact R_173FM_smul_mem _ hq

end DartLean
