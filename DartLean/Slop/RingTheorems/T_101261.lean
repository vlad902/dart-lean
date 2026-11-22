module

public import DartLean.Slop.QuasiFrobenius.LocalPerfectINHelpers
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_18.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_101261` — perfect (L) ∧ finitely generated socle (R) ⟹ nonzero socle (L)

**Proof.**  No published source is known.  Let `R` be nontrivial and
left perfect (`J` left T-nilpotent, `R / J` semisimple) with `S = Soc(R_R) = l(J)` finitely
generated.

1. `S ≠ 0`: left T-nilpotence gives `y ≠ 0` with `y J = 0`.
2. `S` is a finitely generated semisimple right module, hence Artinian, so it contains a minimal
   nonzero two-sided ideal `N` (minimal among nonzero right ideals `N ⊆ S` with `R N ⊆ N`).
3. `J N` (additive span of the `j n`) is a two-sided ideal inside `N`, so `J N = 0` or `J N = N`.
   `J N = N` is impossible: from `P m ≠ 0` with `m ∈ N = J N` some `P j m' ≠ 0` with `m' ∈ N`,
   an infinite chain `P = a₀ a₁ ⋯ aₙ` contradicting left T-nilpotence (Nakayama for left
   modules over a left perfect ring).
4. So `J N = 0`, and any `0 ≠ x ∈ N` has `J x = 0`, i.e. `x ∈ r(J) = Soc(_R R)`.

`Nontrivial` is needed (the zero ring is left perfect with finitely generated socle, and its socle
is `⊥`). -/

variable {R : Type u} [Ring R]

/-- **T_101261**: a nontrivial left perfect ring with finitely generated right socle has nonzero
left socle. -/
@[dart_ring_theorem]
theorem T_101261 [Nontrivial R] : P_82.left R ∧ P_99.right R → P_100.left R := by
  rintro ⟨h82, h99⟩
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h82.1
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  set S : Ideal Rᵐᵒᵖ := Ring.socle Rᵐᵒᵖ with hS_def
  have hS : ∀ y : R, op y ∈ S ↔ ∀ j ∈ Ring.jacobson R, y * j = 0 := fun y =>
    P18.op_mem_socle_op_iff R
  have : Module.Finite Rᵐᵒᵖ S := Module.Finite.iff_fg.mpr h99
  have : IsArtinian Rᵐᵒᵖ S := inferInstance
  -- nonzero two-sided ideals, as right ideals `N` with `R N ⊆ N`
  let TS : Ideal Rᵐᵒᵖ → Prop := fun N => N ≠ ⊥ ∧ ∀ y : R, op y ∈ N → ∀ r : R, op (r * y) ∈ N
  have hTS_S : TS S := by
    refine ⟨fun h => ?_, fun y hy r => ?_⟩
    · obtain ⟨y, hy0, hyJ⟩ := LocalPerfectIN.exists_deep h82 (one_ne_zero (α := R))
      have : op (1 * y) ∈ S := (hS _).2 hyJ
      rw [h, Submodule.mem_bot, op_eq_zero_iff] at this
      exact hy0 this
    · rw [hS] at hy ⊢
      intro j hj
      rw [mul_assoc, hy j hj, mul_zero]
  obtain ⟨M, hM, hmin⟩ := IsArtinian.set_has_minimal
    {M : Submodule Rᵐᵒᵖ S | TS (M.map S.subtype)} ⟨⊤, by simpa using hTS_S⟩
  set N : Ideal Rᵐᵒᵖ := M.map S.subtype with hN_def
  have hNS : N ≤ S := Submodule.map_subtype_le _ _
  have hNTS : TS N := hM
  have hminN : ∀ N' : Ideal Rᵐᵒᵖ, N' ≤ N → TS N' → N' = N := by
    intro N' hle hTS
    have hc : Submodule.map S.subtype (Submodule.comap S.subtype N') = N' := by
      rw [Submodule.map_comap_subtype]
      exact inf_eq_right.mpr (hle.trans hNS)
    have hle' : Submodule.comap S.subtype N' ≤ M := by
      rw [← Submodule.comap_map_eq_of_injective (Submodule.injective_subtype S) M]
      exact Submodule.comap_mono hle
    have hnlt := hmin _ (show TS _ by rw [hc]; exact hTS)
    rw [← hc, eq_of_le_of_not_lt hle' hnlt]
  -- `J N`
  let JN : Ideal Rᵐᵒᵖ := Submodule.span Rᵐᵒᵖ
    {x | ∃ j ∈ Ring.jacobson R, ∃ y : R, op y ∈ N ∧ x = op (j * y)}
  have hJN_le : JN ≤ N := Submodule.span_le.2 <| by
    rintro x ⟨j, -, y, hy, rfl⟩
    exact hNTS.2 y hy j
  by_cases hJN : JN = ⊥
  · obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNTS.1
    intro hsoc
    have hmem : x.unop ∈ Ring.socle R := by
      refine rightAnnihilatorIdeal_jacobson_le_socle R (mem_rightAnnihilatorIdeal.mpr ?_)
      intro j hj
      have : op (j * x.unop) ∈ JN := Submodule.subset_span ⟨j, hj, x.unop, by simpa using hxN, rfl⟩
      rw [hJN, Submodule.mem_bot, op_eq_zero_iff] at this
      exact this
    rw [hsoc, Submodule.mem_bot, unop_eq_zero_iff] at hmem
    exact hx0 hmem
  · exfalso
    have hJNTS : TS JN := by
      refine ⟨hJN, fun y hy r => ?_⟩
      have key : ∀ x ∈ JN, ∀ r : R, op (r * x.unop) ∈ JN := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, hj, y', hy', rfl⟩ := hx
          intro r
          exact Submodule.subset_span ⟨r * j, (Ring.jacobson R).mul_mem_left r hj, y', hy',
            by rw [unop_op, mul_assoc]⟩
        | zero => intro r; simp
        | add a b _ _ ha hb =>
          intro r
          rw [unop_add, mul_add, op_add]
          exact JN.add_mem (ha r) (hb r)
        | smul s a _ ha =>
          intro r
          have : op (r * (s • a).unop) = s * op (r * a.unop) := by
            rw [smul_eq_mul, unop_mul, ← mul_assoc, op_mul, op_unop]
          rw [this]
          exact JN.mul_mem_left s (ha r)
      simpa using key (op y) hy r
    have hJNN : JN = N := hminN JN hJN_le hJNTS
    refine LocalPerfectIN.chain h82 (fun P => ∃ m : R, op m ∈ N ∧ P * m ≠ 0) ?_ ?_ (by simp)
    · obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNTS.1
      exact ⟨x.unop, by simpa using hxN, by simpa using hx0⟩
    · rintro P ⟨m, hmN, hPm⟩
      by_contra h
      push Not at h
      have key : ∀ x ∈ JN, P * x.unop = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, hj, y', hy', rfl⟩ := hx
          rw [unop_op, ← mul_assoc]
          exact h j hj y' hy'
        | zero => simp
        | add a b _ _ ha hb => rw [unop_add, mul_add, ha, hb, add_zero]
        | smul s a _ ha => rw [smul_eq_mul, unop_mul, ← mul_assoc, ha, zero_mul]
      exact hPm (by simpa using key (op m) (hJNN ▸ hmN))

/-- The mirror of `T_101261`: a nontrivial right perfect ring with finitely generated left socle
has nonzero right socle. -/
theorem T_101261_right [Nontrivial R] : P_82.right R ∧ P_99.left R → P_100.right R :=
  fun ⟨h82, h99⟩ => (RingProperty.right_iff_left_op R).mpr
    (T_101261 ⟨(RingProperty.right_iff_left_op R).mp h82, (RingProperty.left_iff_right_op R).mp h99⟩)

end DartLean
