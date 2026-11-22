module

public import DartLean.Slop.Rings.R_196.FreeProductCoords
public import DartLean.Slop.Socle.SocleSimpleCells
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

/-! # `R_196`: ring-property facts

Proofs of `P_m` facts about `R_196` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `R_196` is not FPF, on either side, for every member

Put `uₖ = y₁ₖ⁻¹ ∈ D` and `Iₖ = R·(0, [uₖ]) = 0 ⋉ F[uₖ]` (left
ideals of `R = R_196`), `P = R/I₁ ⊕ R/I₂` (two-generated).

* `P` is faithful: `r ∈ I₁ ∩ I₂` means `r = (0, [f₁u₁]) = (0, [f₂u₂])`, and the identity
  (`y₁₁x₁₁ + y₁₂x₂₁ = 1`, `FPC.Y00_x00_add_Y01_x10`) puts `f₁u₁` in `W`.
* `P` is not a generator: a map `R/Iₖ → R` sends `1` to some `x` with `(0, [uₖ]) x = 0`, i.e.
  `[uₖ x₀] = 0`, i.e. `x₀ ∈ y₁ₖ W ∩ F = 0` (`FPC.eq_zero_of_Y00_mul_eq_toW`,
  `FPC.eq_zero_of_Y01_mul_eq_toW`). So every map `Pⁿ → R` lands in `0 ⋉ M`.

The right side follows from the opposite member. -/



universe u

open R_196 _root_.TrivSqZeroExt FreeField R196

namespace R_196

variable {prm : R_196.Param.{u}}

/-- If `[u φ(c)] = 0` forces `c = 0`, every map `R/R·(0,[u]) → R` lands in `0 ⋉ M`. -/
theorem fst_apply_eq_zero_of_quot {u : prm.D} (hu : ∀ c : A8, mk (u * φ prm c) = 0 → c = 0)
    {I : Submodule (T prm) (T prm)} (hI : inr (mk u) ∈ I) (G : (T prm ⧸ I) →ₗ[T prm] T prm)
    (q : T prm ⧸ I) : (G q).fst = 0 := by
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  set x := G (Submodule.Quotient.mk 1) with hx
  have h1 : G (Submodule.Quotient.mk t) = t * x := by
    rw [hx, ← smul_eq_mul, ← G.map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have h2 : inr (mk u) * x = 0 := by
    rw [hx, ← smul_eq_mul, ← G.map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      (Submodule.Quotient.mk_eq_zero _).mpr hI, map_zero]
  rw [inr_mul_eq, op_smul_mk] at h2
  have h3 := hu _ (inr_injective (h2.trans (inr_zero _).symm))
  rw [h1, fst_mul, h3, mul_zero]

end R_196

/-- **`PROP_000079` fails on the left for `RING_000196`**, every member: `R/I₁ ⊕ R/I₂` is
finitely generated and faithful but not a generator. -/
@[dart_ring_property]
theorem not_P_79_left_R_196 (prm : R_196.Param.{u}) : ¬ P_79.left (R_196 prm) := by
  intro h
  have h' : P_79.toPred (T prm) := h
  have hY0 : prm.j (Ymat 0 0) ≠ 0 := (map_ne_zero_iff _ prm.injective).mpr FPC.Y00_ne_zero
  have hY1 : prm.j (Ymat 0 1) ≠ 0 := (map_ne_zero_iff _ prm.injective).mpr FPC.Y01_ne_zero
  set u₁ := (prm.j (Ymat 0 0))⁻¹
  set u₂ := (prm.j (Ymat 0 1))⁻¹
  set I₁ : Submodule (T prm) (T prm) := Submodule.span (T prm) {inr (mk u₁)}
  set I₂ : Submodule (T prm) (T prm) := Submodule.span (T prm) {inr (mk u₂)}
  have hu₁ : ∀ c : A8, mk (u₁ * φ prm c) = 0 → c = 0 := fun c hc => by
    obtain ⟨w, hw⟩ := mk_eq_zero.mp hc
    refine FPC.eq_zero_of_Y00_mul_eq_toW (w := w) (prm.injective ?_)
    rw [map_mul, hw, ← mul_assoc, mul_inv_cancel₀ hY0, one_mul, φ_apply]
  have hu₂ : ∀ c : A8, mk (u₂ * φ prm c) = 0 → c = 0 := fun c hc => by
    obtain ⟨w, hw⟩ := mk_eq_zero.mp hc
    refine FPC.eq_zero_of_Y01_mul_eq_toW (w := w) (prm.injective ?_)
    rw [map_mul, hw, ← mul_assoc, mul_inv_cancel₀ hY1, one_mul, φ_apply]
  -- `I₁ ∩ I₂ = 0`.
  have hS : ∀ r : T prm, r ∈ I₁ → r ∈ I₂ → r = 0 := by
    intro r h1 h2
    obtain ⟨s₁, rfl⟩ := Submodule.mem_span_singleton.mp h1
    obtain ⟨s₂, hs⟩ := Submodule.mem_span_singleton.mp h2
    rw [smul_eq_mul, mul_inr_eq, smul_mk] at hs ⊢
    rw [smul_eq_mul, mul_inr_eq, smul_mk] at hs
    have hd := (inr_injective hs : mk (φ prm s₂.fst * u₂) = mk (φ prm s₁.fst * u₁))
    obtain ⟨w, hw⟩ := mk_eq_zero.mp (by rw [mk_sub', hd, sub_self] :
      mk (φ prm s₁.fst * u₁ - φ prm s₂.fst * u₂) = 0)
    set d := φ prm s₁.fst * u₁
    have e0 : d * prm.j (Ymat 0 0) = prm.j (toW s₁.fst) := by
      rw [mul_assoc, inv_mul_cancel₀ hY0, mul_one, φ_apply]
    have e1 : d * prm.j (Ymat 0 1) = prm.j (toW s₂.fst + w * Ymat 0 1) := by
      have : d = φ prm s₂.fst * u₂ + prm.j w := by rw [hw]; abel
      rw [this, add_mul, mul_assoc, inv_mul_cancel₀ hY1, mul_one, φ_apply, map_add, map_mul]
    have hdW : d = prm.j (toW s₁.fst * toW (gen 0) + (toW s₂.fst + w * Ymat 0 1) * toW (gen 2)) := by
      calc d = d * prm.j (Ymat 0 0 * toW (gen 0) + Ymat 0 1 * toW (gen 2)) := by
            rw [FPC.Y00_x00_add_Y01_x10, map_one, mul_one]
        _ = _ := by
          rw [map_add, map_mul, map_mul, mul_add, ← mul_assoc, ← mul_assoc, e0, e1]
          simp only [map_add, map_mul]
    rw [hdW, mk_eq_zero.mpr ⟨_, rfl⟩, inr_zero]
  let P := (T prm ⧸ I₁) × (T prm ⧸ I₂)
  have hfin : Module.Finite (T prm) P := inferInstance
  have hfaith : FaithfulSMul (T prm) P := by
    refine ⟨fun {r₁ r₂} hr => ?_⟩
    have e := hr (Submodule.Quotient.mk 1, Submodule.Quotient.mk 1)
    have e' : (r₁ - r₂) • ((Submodule.Quotient.mk 1, Submodule.Quotient.mk 1) : P) = 0 := by
      rw [sub_smul, e, sub_self]
    simp only [Prod.smul_mk, Prod.mk_eq_zero] at e'
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero] at e'
    exact sub_eq_zero.mp (hS _ e'.1 e'.2)
  obtain ⟨n, F, hF⟩ := h' P hfin hfaith
  obtain ⟨v, hv⟩ := hF 1
  have hzero : ∀ v : Fin n → P, (F v).fst = 0 := by
    intro v
    rw [← Finset.univ_sum_single v, map_sum, fst_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hvi : Pi.single i (v i) = LinearMap.single (T prm) (fun _ => P) i
        (LinearMap.inl (T prm) _ _ (v i).1) +
        LinearMap.single (T prm) (fun _ => P) i (LinearMap.inr (T prm) _ _ (v i).2) := by
      rw [← map_add, LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
      rfl
    rw [hvi, map_add, fst_add]
    have a1 := fst_apply_eq_zero_of_quot hu₁ (I := I₁) (Submodule.subset_span rfl)
      (F ∘ₗ LinearMap.single (T prm) (fun _ => P) i ∘ₗ LinearMap.inl (T prm) _ _) (v i).1
    have a2 := fst_apply_eq_zero_of_quot hu₂ (I := I₂) (Submodule.subset_span rfl)
      (F ∘ₗ LinearMap.single (T prm) (fun _ => P) i ∘ₗ LinearMap.inr (T prm) _ _) (v i).2
    simp only [LinearMap.comp_apply] at a1 a2
    rw [a1, a2, add_zero]
  have := hzero v
  rw [hv, fst_one] at this
  exact one_ne_zero this

/-- **`PROP_000079` fails on the right for `RING_000196`**, via the opposite member. -/
@[dart_ring_property]
theorem not_P_79_right_R_196 (prm : R_196.Param.{u}) : ¬ P_79.right (R_196 prm) := fun h =>
  not_P_79_left_R_196 prm.op ((right_iff_left_op prm P_79).mp h)

end

section

/-! ### `R_196` lacks an essential socle, on both sides, for every member

`W y₁₁ ∩ F = 0` (`FPC.eq_zero_of_mul_Y00_eq_toW`), so
`m₀ = [y₁₁⁻¹] ∈ D/W` has zero annihilator in `F = A8`, and the left ideal `R·(0, m₀) = 0 ⋉ F m₀` is
isomorphic to `F` as a left module. `F` is a domain that is not a division ring, so this left
ideal contains no simple left ideal, hence meets the (semisimple) socle trivially. The right side
follows from the opposite member. -/



universe u

open R_196 _root_.TrivSqZeroExt FreeField R196

namespace R_196

variable {prm : R_196.Param.{u}}

/-- An element of `D/W` with zero annihilator in `A8`: `R·(0, m)` contains no simple left ideal,
so it meets the socle trivially. -/
theorem socle_inf_span_eq_bot {m₀ : M prm} (hann : ∀ f : A8, f • m₀ = 0 → f = 0) :
    Ring.socle (T prm) ⊓ Ideal.span {inr m₀} = ⊥ := by
  set N := Ring.socle (T prm) ⊓ Ideal.span {inr m₀}
  have : IsSemisimpleModule (T prm) N :=
    IsSemisimpleModule.of_injective (Submodule.inclusion (inf_le_left : N ≤ _))
      (Submodule.inclusion_injective _)
  rcases IsSemisimpleModule.eq_bot_or_exists_simple_le N with h | ⟨m, hmN, hm⟩
  · exact h
  exfalso
  rw [isSimpleModule_iff_isAtom] at hm
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm.1
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp (hmN hx).2
  rw [mul_inr_eq] at hx hx0
  have hf : s.fst ≠ 0 := fun h0 => hx0 (by rw [h0, zero_smul_M, inr_zero])
  have hr : inl (gen 0) * inr (s.fst • m₀) ∈ m := m.smul_mem _ hx
  rw [mul_inr_eq, fst_inl, smul_smul] at hr
  have hr0 : inr ((gen 0 * s.fst) • m₀) ≠ (0 : T prm) := fun h0 =>
    mul_ne_zero (gen_ne_zero 0) hf (hann _ (inr_injective (h0.trans (inr_zero _).symm)))
  have hspan : Ideal.span {inr ((gen 0 * s.fst) • m₀)} = m := by
    rcases hm.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hr) with h | h
    · exact absurd (Ideal.span_singleton_eq_bot.mp h) hr0
    · exact h
  rw [← hspan] at hx
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hx
  rw [mul_inr_eq, smul_smul] at ht
  have h1 : (t.fst * (gen 0 * s.fst) - s.fst) • m₀ = 0 := by
    rw [sub_smul, inr_injective ht, sub_self]
  have h2 := hann _ h1
  rw [← mul_assoc, ← sub_one_mul, mul_eq_zero, sub_eq_zero] at h2
  exact mul_gen_ne_one 0 _ (h2.resolve_right hf)

end R_196

/-- **`PROP_000101` fails on the left for `RING_000196`**, every member: `R·(0, [y₁₁⁻¹])` is a
nonzero left ideal meeting the socle trivially. -/
@[dart_ring_property]
theorem not_P_101_left_R_196 (prm : R_196.Param.{u}) : ¬ P_101.left (R_196 prm) := by
  have hY : prm.j (Ymat 0 0) ≠ 0 := (map_ne_zero_iff _ prm.injective).mpr FPC.Y00_ne_zero
  set m₀ : M prm := mk (prm.j (Ymat 0 0))⁻¹
  have hann : ∀ f : A8, f • m₀ = 0 → f = 0 := by
    intro f hf
    rw [smul_mk] at hf
    obtain ⟨w, hw⟩ := mk_eq_zero.mp hf
    refine FPC.eq_zero_of_mul_Y00_eq_toW (w := w) (prm.injective ?_)
    rw [map_mul, hw, mul_assoc, inv_mul_cancel₀ hY, mul_one, φ_apply]
  have hne : Ideal.span {(inr m₀ : T prm)} ≠ ⊥ := by
    intro h
    have h0 := Ideal.span_singleton_eq_bot.mp h
    have : (1 : A8) = 0 := hann 1 (by rw [one_smul]; exact inr_injective (h0.trans (inr_zero _).symm))
    exact one_ne_zero this
  exact not_P_101_of_inf_eq_bot (R := T prm) hne (socle_inf_span_eq_bot hann)

/-- **`PROP_000101` fails on the right for `RING_000196`**, via the opposite member. -/
@[dart_ring_property]
theorem not_P_101_right_R_196 (prm : R_196.Param.{u}) : ¬ P_101.right (R_196 prm) := fun h =>
  not_P_101_left_R_196 prm.op ((right_iff_left_op prm P_101).mp h)

end

end DartLean
