module

public import DartLean.Slop.Rings.R_122.Def
public import DartLean.Slop.Rings.R_122.P_78
public import DartLean.Slop.Distributive.PreValuationDistributive
public import DartLean.Slop.Idealization.NilKernelTransfer
public import DartLean.Slop.Rings.R_84.P_generated
public import DartLean.Slop.RingTheorems.T_84
public import DartLean.Slop.RingTheorems.T_90
public import DartLean.Slop.RingProperties.P_98.Def

@[expose] public section

/-! # `R_122`: ring-property facts

Proofs of `P_m` facts about `R_122` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `RING_000122` (`T(ℤ_[2], ℚ_[2]/ℤ_[2])`) is **commutative** (`PROP_000001`, recorded
`true`). -/
@[dart_ring_property]
theorem P_1_R_122 : P_1 R_122 := by
  dsimp [P_1, R_122]
  infer_instance

end

section

/-- **`PROP_000081` (Kasch) for `RING_000122`, on the left.** DaRT's reason (`LOG_000084`):
pseudo-Frobenius iff Kasch and self-injective. `R_122` is commutative, so this is also DaRT's
right-sided entry. -/
@[dart_ring_property]
theorem P_81_left_R_122 : P_81.left R_122 := (T_84.mp R_122.P_78_left_R_122).1

end

section

/-- **`PROP_000095` (principally injective) for `RING_000122`, on the left.** DaRT's reason
(`LOG_000090`): self-injective implies principally injective; `R_122` is self-injective
(`R_122.P_80_left`). `R_122` is commutative, so this is also DaRT's right-sided entry. -/
@[dart_ring_property]
theorem P_95_left_R_122 : P_95.left R_122 := T_90_mirror R_122.P_80_left

end

section

/-- **`R_122 = T(ℤ₂, ℚ₂/ℤ₂)` has a simple socle** (`PROP_000098`): every nonzero ideal contains
`(0, 1/2)` (`R_122.soc_mem_of_ne_bot`), so `(0, 1/2)` spans the unique minimal ideal, which is the
whole socle.  DART records `true`. -/
@[dart_ring_property]
theorem P_98_left_R_122 : P_98.left R_122 := by
  change IsSimpleModule (TrivSqZeroExt ℤ_[2] Zpinf) (Ring.socle (TrivSqZeroExt ℤ_[2] Zpinf))
  rw [isSimpleModule_iff_isAtom]
  have hne : Ideal.span {R_122.soc} ≠ (⊥ : Ideal (TrivSqZeroExt ℤ_[2] Zpinf)) := fun h =>
    R_122.soc_ne_zero (Ideal.span_singleton_eq_bot.mp h)
  have hA : IsAtom (Ideal.span {R_122.soc} : Ideal (TrivSqZeroExt ℤ_[2] Zpinf)) := ⟨hne, fun J hJ => by
    by_contra h
    exact hJ.not_ge ((Ideal.span_singleton_le_iff_mem _).mpr (R_122.soc_mem_of_ne_bot h))⟩
  have hsoc : Ring.socle (TrivSqZeroExt ℤ_[2] Zpinf) = Ideal.span {R_122.soc} := by
    rw [socle_eq_sSup_atoms]
    refine le_antisymm (sSup_le fun A hA' => ?_) (le_sSup hA)
    have hle : Ideal.span {R_122.soc} ≤ A :=
      (Ideal.span_singleton_le_iff_mem _).mpr (R_122.soc_mem_of_ne_bot hA'.1)
    rcases hA'.le_iff.mp hle with h | h
    · exact absurd h hne
    · exact h.ge
  rw [hsoc]; exact hA

end

section

/-- **`PROP_000103` (finitely cogenerated) for `RING_000122`, on the left** (proved as
`R_122.P_103_left`). `R_122` is commutative, so this is also DaRT's right-sided entry. -/
@[dart_ring_property]
theorem P_103_left_R_122 : P_103.left R_122 := R_122.P_103_left

end

section

namespace R_122

/-- `R_122 = T(ℤ_[2], ℚ_[2]/ℤ_[2])` is a chain ring. -/
theorem preValuationRing : PreValuationRing R_122 :=
  preValuationRing_trivSqZeroExt (D := ℤ_[2]) (M := Zpinf) (fun _ hd => DartLean.Zpinf.exists_smul_eq hd) DartLean.Zpinf.cyclic_comparable

end R_122

/-- **`RING_000122` is (left) distributive** (`PROP_000104`): a commutative chain ring has a
distributive ideal lattice. -/
@[dart_ring_property]
theorem P_104_left_R_122 : P_104.left R_122 :=
  have := R_122.preValuationRing
  P_104_left_of_preValuationRing R_122

end

section

/-- **`RING_000122` is universally Japanese** (`PROP_000139`): a finite-type `R_122`-domain kills
the nil ideal `0 ⋉ M`, so it is a finite-type `ℤ_[2]`-domain, and `ℤ_[2] = R_84` is universally
Japanese ("UJmin", `NilKernel.P_139_trivSqZeroExt`). -/
@[dart_ring_property]
theorem P_139_R_122 : P_139 R_122 :=
  NilKernel.P_139_trivSqZeroExt (D := ℤ_[2]) (M := Zpinf) P_139_R_84

end

end DartLean
