module

public import DartLean.Slop.Injectivity.FIAccQF
public import DartLean.Slop.ChainConditions.SemiNoetherianRadical
public import DartLean.Slop.RingTheorems.T_78
public import DartLean.Slop.RingTheorems.T_562

@[expose] public section

universe u

namespace DartLean

/-! # `T_101322` — right FI-injective ∧ ACC on left annihilators ∧ right semi-Noetherian ⟺ QF

Strengthened from `⟹` to `⟺`: a QF ring is right Noetherian (so right semi-Noetherian, `T_562`),
right self-injective (so right FI-injective) and left Noetherian (so ACC on left annihilators).

**Citation.**  No published source is known.

Proof of `⟹`.  Write `J = J(R)` and `T` for the left socle.
1. `T` is a finitely generated (`T_101321`) semisimple left module, so it is Artinian and the
   two-sided ideals `T J^k ⊆ T` stabilize: `U = T J^N ⊆ T J^{N+1} = U J`.
2. `U` is a right ideal with `U ⊆ U J`, so `U = 0` by Nakayama for right semi-Noetherian rings
   (`SemiNoetherianRadical.eq_bot_of_le_jacobson_mul`, no finite generation needed: a maximal
   right submodule `M` of `U ≠ 0` has `U / M` simple, so `U J ⊆ M`).
3. `T J^N = 0` gives QF (`FIAccQF.P_19_of_socle_mul_pow`). -/

namespace FISemiNoethQF

open MulOpposite

variable {R : Type u} [Ring R]

/-- **The `T J^k` stabilize**: some `T J^N` lies in `T J^{N+1}`. -/
theorem exists_socle_mul_pow_le (h108 : P_108.right R) (h89 : P_89.left R) :
    ∃ N : ℕ, Ring.socle R * Ring.jacobson R ^ N ≤ Ring.socle R * Ring.jacobson R ^ (N + 1) := by
  have h24 := FIAccQF.P_24_of_base h108 h89
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  have : Module.Finite R (Ring.socle R) :=
    Module.Finite.iff_fg.mpr (FISocleFG.socle_fg h108 h89 h24)
  have hle : ∀ k : ℕ, Ring.socle R * Ring.jacobson R ^ k ≤ Ring.socle R :=
    fun k => Submodule.mul_le.mpr fun t ht y _ => Dieudonne.socle_mul_mem ht y
  let g : ℕ → Ideal R := fun k => Ring.socle R * Ring.jacobson R ^ k
  let f : ℕ →o (Submodule R (Ring.socle R))ᵒᵈ :=
    ⟨fun k => OrderDual.toDual (Submodule.comap (Submodule.subtype (Ring.socle R)) (g k)),
      fun k l hkl => by
        have hgl : g l ≤ g k := Submodule.mul_le.mpr fun t ht y hy =>
          Submodule.mul_mem_mul ht (Ideal.pow_le_pow_right hkl hy)
        exact fun x hx => hgl hx⟩
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes f
  refine ⟨N, fun x hx => ?_⟩
  have h1 : (⟨x, hle N hx⟩ : Ring.socle R) ∈ Submodule.comap (Submodule.subtype (Ring.socle R)) (g N) := hx
  have h2 := hN (N + 1) (Nat.le_succ N)
  change OrderDual.toDual _ = OrderDual.toDual _ at h2
  rw [OrderDual.toDual_inj] at h2
  rw [h2] at h1
  exact h1

/-- **`T J^N = 0` under right semi-Noetherianity.** -/
theorem exists_socle_mul_pow_eq_zero (h108 : P_108.right R) (h89 : P_89.left R)
    (h176 : P_176.right R) : ∃ N : ℕ, ∀ t : R, (∀ j ∈ Ring.jacobson R, j * t = 0) →
      ∀ y ∈ Ring.jacobson R ^ N, t * y = 0 := by
  have h24 := FIAccQF.P_24_of_base h108 h89
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  obtain ⟨N, hN⟩ := exists_socle_mul_pow_le h108 h89
  set U := Ring.socle R * Ring.jacobson R ^ N with hU
  have hUr : ∀ u ∈ U, ∀ r : R, u * r ∈ U := by
    intro u hu r
    refine Submodule.mul_induction_on hu (fun t ht y hy => ?_) (fun a b ha hb => ?_)
    · rw [mul_assoc]
      exact Submodule.mul_mem_mul ht (Ideal.mul_mem_right _ _ hy)
    · rw [add_mul]
      exact add_mem ha hb
  let Uop : Ideal Rᵐᵒᵖ :=
    { carrier := {z | unop z ∈ U}
      add_mem' := fun ha hb => by simpa using add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c z hz => by
        change unop (c * z) ∈ U
        rw [unop_mul]
        exact hUr _ hz _ }
  have hmemU : ∀ x : R, op x ∈ Uop ↔ x ∈ U := fun x => Iff.rfl
  have hle : Uop ≤ Ring.jacobson Rᵐᵒᵖ * Uop := by
    intro z hz
    have hz' : unop z ∈ Ring.socle R * (Ring.jacobson R ^ N * Ring.jacobson R) := by
      rw [← Submodule.pow_succ]; exact hN hz
    rw [← op_unop z]
    refine Submodule.mul_induction_on hz' (fun t ht w hw => ?_) (fun a b ha hb => ?_)
    · refine Submodule.mul_induction_on hw (fun y hy j hj => ?_) (fun a b ha hb => ?_)
      · rw [← mul_assoc, op_mul]
        exact Submodule.mul_mem_mul (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj)
          ((hmemU _).mpr (Submodule.mul_mem_mul ht hy))
      · rw [mul_add, op_add]
        exact add_mem ha hb
    · rw [op_add]
      exact add_mem ha hb
  have hbot : Uop = ⊥ := SemiNoetherianRadical.eq_bot_of_le_jacobson_mul (R := Rᵐᵒᵖ) h176 hle
  refine ⟨N, fun t ht y hy => ?_⟩
  have htT : t ∈ Ring.socle R := by
    rw [socle_eq_rightAnnihilatorIdeal_jacobson R, mem_rightAnnihilatorIdeal]
    exact ht
  have : op (t * y) ∈ Uop := (hmemU _).mpr (Submodule.mul_mem_mul htT hy)
  rw [hbot, Submodule.mem_bot] at this
  exact op_injective (this.trans op_zero.symm)

end FISemiNoethQF

variable {R : Type u} [Ring R]

/-- **T_101322**: right FI-injective ∧ ACC on left annihilators ∧ right semi-Noetherian ⟺
quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T_101322 : P_108.right R ∧ P_89.left R ∧ P_176.right R ↔ P_19 R := by
  constructor
  · rintro ⟨h108, h89, h176⟩
    obtain ⟨N, hN⟩ := FISemiNoethQF.exists_socle_mul_pow_eq_zero h108 h89 h176
    exact FIAccQF.P_19_of_socle_mul_pow h108 h89 hN
  · intro h19
    obtain ⟨h64, h80⟩ := T_78_mirror.mp h19
    obtain ⟨h89, -⟩ := T_116_mirror.mp (T_10 h64)
    exact ⟨T_91 (R := Rᵐᵒᵖ) h80, h89, T_562 (R := Rᵐᵒᵖ) (T_78.mp h19).1⟩

/-- Mirror of `T_101322`: left FI-injective ∧ ACC on right annihilators ∧ left semi-Noetherian ⟺
quasi-Frobenius. -/
theorem T_101322_left : P_108.left R ∧ P_89.right R ∧ P_176.left R ↔ P_19 R := by
  rw [RingProperty.left_iff_right_op R (P := P_108), RingProperty.right_iff_left_op R (P := P_89),
    RingProperty.left_iff_right_op R (P := P_176)]
  exact (T_101322 (R := Rᵐᵒᵖ)).trans (SymmetricRingProperty.symmetric_iff' R P_19).symm

end DartLean
