module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Chain conditions on a trivial extension, read off the square-zero module

For a ring `R` and an `R`-bimodule `M` (so that `TrivSqZeroExt R M` is a ring), every `R`-submodule `N ⊆ M` is an ideal `0 ⋉ N` of
`TrivSqZeroExt R M`, and `N ↦ 0 ⋉ N` is an order embedding.  Hence *any* strictly ascending
chain of submodules of `M` refutes Noetherianity of the ring.

The intended application is `T(ℤ, ℤ(2^∞))` and `T(ℤ₂, ℚ₂/ℤ₂)` (DART's `RING_000063` and
`RING_000122`): the Prüfer group has the strictly ascending chain of `pᵏ`-torsion submodules,
which is packaged here as `strictMono_torsionBy_pow`.

Nothing here is DART-specific.
-/

@[expose] public section

universe u v

namespace DartLean

namespace TrivNoeth

variable {R : Type v} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
  [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

/-- The ideal `0 ⋉ N` of `TrivSqZeroExt R M` attached to an `R`-submodule `N ⊆ M`. -/
def subIdeal (N : Submodule R M) : Ideal (TrivSqZeroExt R M) where
  carrier := {x | x.fst = 0 ∧ x.snd ∈ N}
  zero_mem' := ⟨TrivSqZeroExt.fst_zero, by rw [TrivSqZeroExt.snd_zero]; exact N.zero_mem⟩
  add_mem' hx hy := ⟨by rw [TrivSqZeroExt.fst_add, hx.1, hy.1, add_zero],
    by rw [TrivSqZeroExt.snd_add]; exact N.add_mem hx.2 hy.2⟩
  smul_mem' c x hx := by
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, TrivSqZeroExt.fst_mul, hx.1, mul_zero]
    · rw [smul_eq_mul, TrivSqZeroExt.snd_mul, hx.1, MulOpposite.op_zero, zero_smul, add_zero]
      exact N.smul_mem _ hx.2

@[simp] theorem inr_mem_subIdeal {N : Submodule R M} {m : M} :
    (TrivSqZeroExt.inr m : TrivSqZeroExt R M) ∈ subIdeal N ↔ m ∈ N := by
  constructor
  · rintro ⟨-, h⟩
    rwa [TrivSqZeroExt.snd_inr] at h
  · intro h
    exact ⟨TrivSqZeroExt.fst_inr _ _, by rwa [TrivSqZeroExt.snd_inr]⟩

theorem subIdeal_mono : Monotone (subIdeal (R := R) (M := M)) :=
  fun _ _ h _ hx => ⟨hx.1, h hx.2⟩

theorem le_of_subIdeal_le {N N' : Submodule R M} (h : subIdeal N ≤ subIdeal N') : N ≤ N' :=
  fun _ hm => inr_mem_subIdeal.mp (h (inr_mem_subIdeal.mpr hm))

theorem subIdeal_strictMono : StrictMono (subIdeal (R := R) (M := M)) := fun _ _ h =>
  lt_of_le_of_ne (subIdeal_mono h.le)
    fun he => h.ne (le_antisymm h.le (le_of_subIdeal_le he.ge))

/-- **A strictly ascending chain of submodules of `M` kills Noetherianity of
`TrivSqZeroExt R M`.** -/
theorem not_isNoetherianRing_of_strictMono {f : ℕ → Submodule R M} (hf : StrictMono f) :
    ¬ IsNoetherianRing (TrivSqZeroExt R M) := by
  intro h
  rw [isNoetherianRing_iff] at h
  exact not_strictMono_of_wellFoundedGT (fun n => subIdeal (f n)) (subIdeal_strictMono.comp hf)

section CommRing

variable {R : Type v} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- The `aᵏ`-torsion submodules form a strictly ascending chain as soon as, for every `k`, some
element is killed by `aᵏ⁺¹` but not by `aᵏ`. -/
theorem strictMono_torsionBy_pow {a : R} (w : ℕ → M)
    (h0 : ∀ k, a ^ (k + 1) • w k = 0) (h1 : ∀ k, a ^ k • w k ≠ 0) :
    StrictMono (fun k => Submodule.torsionBy R M (a ^ k)) := by
  refine strictMono_nat_of_lt_succ fun k => lt_of_le_of_ne ?_ ?_
  · intro x hx
    rw [Submodule.mem_torsionBy_iff] at hx ⊢
    rw [pow_succ, mul_comm, mul_smul, hx, smul_zero]
  · intro he
    refine h1 k ?_
    have : w k ∈ Submodule.torsionBy R M (a ^ k) := by
      rw [he, Submodule.mem_torsionBy_iff]
      exact h0 k
    rw [Submodule.mem_torsionBy_iff] at this
    exact this

end CommRing

end TrivNoeth

end DartLean
