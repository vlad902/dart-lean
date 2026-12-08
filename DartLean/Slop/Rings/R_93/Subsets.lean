module

public import DartLean.Slop.Rings.R_93.Properties
public import DartLean.Slop.Rings.R_93.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.RingTheorems.T_189
public import DartLean.Slop.RingTheorems.T_593
public import DartLean.Slop.Socle.SocleSingularConstructions
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Data.EReal.Inv
public import Mathlib.LinearAlgebra.Eigenspace.Zero

@[expose] public section

namespace DartLean

/-- `R_93` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_93_zeroDivisors_eq : zeroDivisors R_93 = (units R_93)ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr P_14_R_93

/-- The units of `ℚ·1 + S ⊆ End(ℚ^(ℕ))` are exactly its bijective elements: the inverse of
`q + F` (`F` finite rank) is `q⁻¹ - q⁻¹ F x⁻¹`, again of this form (and `q ≠ 0`, as finite-rank
maps are not bijective). -/
theorem R_93_mem_units_iff (x : R_93) :
    x ∈ units R_93 ↔ Function.Bijective (R_93Sub.val x : Module.End ℚ (ℕ →₀ ℚ)) := by
  let x' : ↥R_93Sub := x
  change IsUnit x' ↔ _
  constructor
  · intro hx
    have hu : IsUnit (R_93Sub.val x' : Module.End ℚ (ℕ →₀ ℚ)) := hx.map R_93Sub.val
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
      have h1 : (1 : R_15) ∈ R_58S := by
        have := TwoSidedIdeal.mul_mem_right R_58S xe Y hq
        rwa [hxY] at this
      exact R_58S_ne_top (eq_top_iff.mpr fun y _ => by
        simpa using TwoSidedIdeal.mul_mem_left R_58S y 1 h1)
    have hYmem : Y ∈ R_93Sub := by
      refine ⟨q⁻¹, ?_⟩
      have heq : Y - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q⁻¹ =
          Y * -((xe - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q) *
            algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q⁻¹) := by
        have hYxv : ∀ v, Y (xe v) = v := fun v => by simpa using LinearMap.congr_fun hYx v
        refine LinearMap.ext fun v => ?_
        simp [Module.algebraMap_end_apply, map_smul, hYxv, smul_smul, inv_mul_cancel₀ hq0,
          sub_eq_add_neg, add_comm]
      rw [heq]
      exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.neg_mem _
        (TwoSidedIdeal.mul_mem_right _ _ _ hq))
    exact ⟨⟨x', ⟨Y, hYmem⟩, Subtype.ext hxY, Subtype.ext hYx⟩, rfl⟩

/-- `units R_93` as a set (`R_93_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_93_units_eq :
    (units R_93 : Set R_93) =
      {x : R_93 | Function.Bijective (R_93Sub.val x : Module.End ℚ (ℕ →₀ ℚ))} :=
  Set.ext fun y => R_93_mem_units_iff (x := y)

/-- **Nilpotent finite-rank operators via the characteristic polynomial**: an operator `F` on a
vector space is nilpotent of finite rank iff `range F` has a finite basis `b` in which the matrix of
`F` restricted to `range F` has characteristic polynomial `X ^ n` (all eigenvalues `0`). -/
theorem isNilpotent_and_fg_range_iff_exists_basis_charpoly {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (F : Module.End K V) :
    IsNilpotent F ∧ (LinearMap.range F).FG ↔
      ∃ (n : ℕ) (b : Module.Basis (Fin n) K (LinearMap.range F)),
        (LinearMap.toMatrix b b (F.restrict fun v (_ : v ∈ LinearMap.range F) =>
          LinearMap.mem_range_self F v)).charpoly = Polynomial.X ^ n := by
  have hmaps : ∀ v ∈ LinearMap.range F, F v ∈ LinearMap.range F :=
    fun v _ => LinearMap.mem_range_self F v
  constructor
  · rintro ⟨hN, hfg⟩
    have : Module.Finite K (LinearMap.range F) := Module.Finite.iff_fg.mpr hfg
    refine ⟨_, Module.finBasis K _, ?_⟩
    rw [LinearMap.charpoly_toMatrix]
    exact (LinearMap.isNilpotent_iff_charpoly _).mp (Module.End.isNilpotent.restrict hmaps hN)
  · rintro ⟨n, b, h⟩
    have : Module.Finite K (LinearMap.range F) := Module.Finite.of_basis b
    refine ⟨?_, Module.Finite.iff_fg.mp inferInstance⟩
    rw [LinearMap.charpoly_toMatrix] at h
    obtain ⟨k, hk⟩ := (LinearMap.isNilpotent_iff_charpoly (F.restrict hmaps)).mpr
      (by rw [h, Module.finrank_eq_card_basis b, Fintype.card_fin])
    refine ⟨k + 1, LinearMap.ext fun v => ?_⟩
    rw [pow_succ, mul_apply_eq_comp, LinearMap.zero_apply]
    have := LinearMap.congr_fun hk ⟨F v, LinearMap.mem_range_self F v⟩
    rw [Module.End.pow_restrict, LinearMap.restrict_apply, LinearMap.zero_apply] at this
    exact congrArg Subtype.val this

/-- An idempotent of `R_93 = ℚ·1 + S` has scalar part `0` or `1`. -/
theorem R_93.toQ_eq_zero_or_one_of_isIdempotentElem {x : R_93} (hx : IsIdempotentElem x) :
    R_93.toQ x = 0 ∨ R_93.toQ x = 1 :=
  (IsIdempotentElem.iff_eq_zero_or_one (G₀ := ℚ)).mp (hx.map R_93.toQ)

/-- The finite-rank part: `toQ x = 0` puts `x` in the socle `S`. -/
theorem R_93.toEnd_mem_R_58S_of_toQ_eq_zero {x : R_93} (hx : R_93.toQ x = 0) :
    R_93.toEnd x ∈ R_58S := by
  have h := R_93.sub_scalarPart_mem x
  have h0 : R_93.scalarPart x = 0 := hx
  rwa [h0, map_zero, sub_zero] at h

/-- **Idempotents**: the projections onto a *finite-dimensional* subspace `p` along a complement,
and their complements `1 - e` (projections along a finite-dimensional subspace). -/
theorem R_93_mem_idempotents_iff (x : R_93) :
    x ∈ idempotents R_93 ↔
      ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), p.FG ∧
        (R_93.toEnd x = p.projection q h ∨ R_93.toEnd x = 1 - p.projection q h) := by
  have hiff : ∀ y : R_93, IsIdempotentElem y ↔ IsIdempotentElem (R_93.toEnd y) := fun y => by
    change y * y = y ↔ R_93.toEnd y * R_93.toEnd y = R_93.toEnd y
    rw [← map_mul, R_93.toEnd_injective.eq_iff]
  have key : ∀ y : R_93, IsIdempotentElem y → R_93.toQ y = 0 →
      ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), p.FG ∧
        R_93.toEnd y = p.projection q h := by
    intro y hy hq
    have hT : IsIdempotentElem (R_93.toEnd y) := (hiff y).mp hy
    refine ⟨_, _, LinearMap.IsIdempotentElem.isCompl hT, ?_,
      LinearMap.IsIdempotentElem.eq_projection hT⟩
    exact mem_R_58S.mp (R_93.toEnd_mem_R_58S_of_toQ_eq_zero hq)
  constructor
  · intro hx
    rcases R_93.toQ_eq_zero_or_one_of_isIdempotentElem hx with h0 | h1
    · obtain ⟨p, q, h, hp, he⟩ := key x hx h0
      exact ⟨p, q, h, hp, Or.inl he⟩
    · obtain ⟨p, q, h, hp, he⟩ := key (1 - x) (IsIdempotentElem.one_sub hx)
        (by rw [map_sub, map_one, h1, sub_self])
      refine ⟨p, q, h, hp, Or.inr ?_⟩
      rw [← he, map_sub, map_one, sub_sub_cancel]
  · rintro ⟨p, q, h, -, he | he⟩
    · exact (hiff x).mpr (he ▸ Submodule.isIdempotentElem_projection h)
    · exact (hiff x).mpr (he ▸ (Submodule.isIdempotentElem_projection h).one_sub)

/-- `idempotents R_93` as a set (`R_93_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_93_idempotents_eq :
    (idempotents R_93 : Set R_93) =
      {x : R_93 | ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), p.FG ∧
        (R_93.toEnd x = p.projection q h ∨ R_93.toEnd x = 1 - p.projection q h)} :=
  Set.ext fun y => R_93_mem_idempotents_iff (x := y)

/-- **Nilpotents** of `ℚ + (finite rank)`: scalar part `0`, and the finite-rank operator `F = x`
restricted to its range has, in some basis of `range F`, characteristic polynomial `X ^ rank F`. -/
theorem R_93_mem_nilpotents_iff (x : R_93) :
    x ∈ nilpotents R_93 ↔ R_93.toQ x = 0 ∧
      ∃ (n : ℕ) (b : Module.Basis (Fin n) ℚ (LinearMap.range (R_93.toEnd x))),
        (LinearMap.toMatrix b b ((R_93.toEnd x).restrict
          fun v (_ : v ∈ LinearMap.range (R_93.toEnd x)) =>
            LinearMap.mem_range_self (R_93.toEnd x) v)).charpoly = Polynomial.X ^ n := by
  rw [← isNilpotent_and_fg_range_iff_exists_basis_charpoly]
  constructor
  · intro hx
    have hq : R_93.toQ x = 0 := (IsNilpotent.map hx R_93.toQ).eq_zero
    exact ⟨hq, IsNilpotent.map hx R_93.toEnd,
      mem_R_58S.mp (R_93.toEnd_mem_R_58S_of_toQ_eq_zero hq)⟩
  · rintro ⟨-, ⟨k, hk⟩, -⟩
    exact ⟨k, R_93.toEnd_injective (by rw [map_pow, hk, map_zero])⟩

/-- `nilpotents R_93` as a set (`R_93_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_93_nilpotents_eq :
    (nilpotents R_93 : Set R_93) =
      {x : R_93 | R_93.toQ x = 0 ∧
        ∃ (n : ℕ) (b : Module.Basis (Fin n) ℚ (LinearMap.range (R_93.toEnd x))),
          (LinearMap.toMatrix b b ((R_93.toEnd x).restrict
            fun v (_ : v ∈ LinearMap.range (R_93.toEnd x)) =>
              LinearMap.mem_range_self (R_93.toEnd x) v)).charpoly = Polynomial.X ^ n} :=
  Set.ext fun y => R_93_mem_nilpotents_iff (x := y)

theorem R_93_not_isSemisimpleRing : ¬ IsSemisimpleRing R_93 :=
  fun h => not_P_39_R_93 (T_593 (T_189.mp h).1)

/-- `x` is invertible modulo the finite-rank operators on both sides as soon as `toQ x ≠ 0`. -/
theorem R_93.toQ_algebraMap_inv_mul_sub_one (x : R_93) :
    R_93.toQ (algebraMap ℚ R_93 (R_93.toQ x)⁻¹ * x - 1) = 0 ∨ R_93.toQ x = 0 := by
  by_cases hx : R_93.toQ x = 0
  · exact Or.inr hx
  left
  rw [map_sub, map_mul, AlgHom.commutes, map_one]
  exact sub_eq_zero.mpr (inv_mul_cancel₀ hx)

/-- **`SUB_8`**: the left socle of `R_93 = ℚ·1 + S` is `S`, the finite-rank operators, i.e. the
kernel of `R_93 ↠ ℚ`.  `S` lies in the socle (a finite-rank operator is a sum of rank-one maps,
each generating a minimal left ideal), and anything outside `S` is invertible modulo `S`, so a
larger socle would contain `1` and make `R_93` semisimple. -/
theorem R_93_mem_socle_iff (x : R_93) : x ∈ Ring.socle R_93 ↔ R_93.toQ x = 0 :=
  mem_socle_iff_of_exists_mul_sub_one
    (fun _ hy => EndFinsupp.mem_socle_of_fg_range R_93.toEnd R_93.toEnd_injective
      R_93.smulRight_mem_range (mem_R_58S.mp (R_93.toQ_eq_zero_iff.mp hy)))
    (fun y hy => ⟨_, (R_93.toQ_algebraMap_inv_mul_sub_one y).resolve_right hy⟩)
    R_93_not_isSemisimpleRing x

/-- `Ring.socle R_93` as a set (`R_93_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_93_socle_eq :
    (Ring.socle R_93 : Set R_93) = {x : R_93 | R_93.toQ x = 0} :=
  Set.ext fun y => R_93_mem_socle_iff (x := y)

/-- **`SUB_7`**: the right socle of `R_93` is also `S = ker (R_93 ↠ ℚ)`. -/
theorem R_93_mem_socle_op_iff (x : R_93ᵐᵒᵖ) : x ∈ Ring.socle R_93ᵐᵒᵖ ↔ R_93.toQ x.unop = 0 := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  refine op_mem_socle_iff_of_exists_mul_sub_one (P := fun y => R_93.toQ y = 0)
    (fun y hy => EndFinsupp.op_mem_socle_of_fg_range R_93.toEnd R_93.toEnd_injective
      R_93.smulRight_mem_range (mem_R_58S.mp (R_93.toQ_eq_zero_iff.mp hy)))
    (fun y hy => ⟨algebraMap ℚ R_93 (R_93.toQ y)⁻¹, ?_⟩) R_93_not_isSemisimpleRing _
  rw [map_sub, map_mul, AlgHom.commutes, map_one]
  exact sub_eq_zero.mpr (mul_inv_cancel₀ hy)

end DartLean
