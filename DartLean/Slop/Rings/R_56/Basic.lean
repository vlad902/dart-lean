module

public import DartLean.Slop.Rings.R_56.LeftSocle
public import TauCeti.RingTheory.Semisimple.DoubleCentralizer

@[expose] public section

/-! # Basic facts about `S = D ⊗_F F(x)` and the bimodule `D` for `RING_000056`

* `S` is a domain (it embeds in the division ring `D` via `γ`), and not a division ring
  (`t = 1 ⊗ x - a ⊗ 1` is a nonzero non-unit);
* `D` is a simple right `S`-module (already `D ⊗ 1 ⊆ S` acts by right multiplication), and a
  faithful left `S`-module;
* the element `a` is not central in `D`.

These feed the generic trivial-extension API of `DartLean/Slop/Idealization/TrivialExtension.lean`
(Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 8.15 / Example 8.16, pp. 211–212).
-/

namespace DartLean

universe u

namespace R_56

open TensorProduct MulOpposite

variable (prm : R_56.Param.{u})

/-- `S` is a domain: it embeds in `D` via `γ`. -/
instance isDomain_S : IsDomain (S prm) :=
  (γ_injective prm).isDomain (γ prm).toRingHom

/-- `S` is not a division ring: `t` is a nonzero element without a left inverse. -/
theorem not_isSimpleModule_S : ¬ IsSimpleModule (S prm) (S prm) := by
  intro h
  have hspan : Submodule.span (S prm) {t prm} = ⊤ :=
    (h.eq_bot_or_eq_top _).resolve_left fun h0 =>
      t_ne_zero prm (Submodule.span_singleton_eq_bot.mp h0)
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := 1))
  exact not_left_inv_t prm u hu

theorem op_tmul_one_smul (d w : prm.D) :
    op (d ⊗ₜ (1 : RatFunc prm.F) : S prm) • w = w * d := by
  simp

/-- `D` is a simple right `S`-module. -/
theorem isSimpleModule_op_D : IsSimpleModule (S prm)ᵐᵒᵖ prm.D where
  eq_bot_or_eq_top N := by
    by_contra! hN
    obtain ⟨w, hwN, hw0⟩ := N.ne_bot_iff.mp hN.1
    refine hN.2 (eq_top_iff.mpr fun v _ => ?_)
    have := N.smul_mem (op ((w⁻¹ * v) ⊗ₜ (1 : RatFunc prm.F) : S prm)) hwN
    rwa [op_tmul_one_smul, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul] at this

instance faithfulSMul_S : FaithfulSMul (S prm) prm.D :=
  TauCeti.faithfulSMul_of_isSimpleRing

/-- `a` is not central in `D` (the center is `F` and `a` is transcendental over `F`). -/
theorem exists_not_commute_a : ∃ d : prm.D, d * prm.a ≠ prm.a * d := by
  by_contra! h
  have hc : prm.a ∈ Subalgebra.center prm.F prm.D := by
    rw [Subalgebra.mem_center_iff]
    exact h
  obtain ⟨k, hk⟩ := (Algebra.IsCentral.mem_center_iff prm.F).mp hc
  exact prm.transcendental (hk ▸ isAlgebraic_algebraMap k)

end R_56

end DartLean
