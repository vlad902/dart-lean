module

public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.Rings.R_100.Def
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.Rings.R_100.Regular
public import DartLean.Slop.RingProperties.P_6.Def

@[expose] public section

/-! # `R_100`: ring-property facts

Proofs of `P_m` facts about `R_100` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`RING_000100` is semiprimitive** (`PROP_000006`): the maximal ideals are the `P_i R_100`
(`R_100.exists_eq_Q_of_isMaximal`), and a nonzero element lies in only finitely many of them
(`R_100.finite_maximal_mem`) while there are infinitely many (`R_100.infinite_maximal`). -/
@[dart_ring_property]
theorem P_6_R_100 (prm : R_100.Param) : P_6 (R_100 prm) := by
  change Ring.jacobson (R_100 prm) = ⊥
  rw [eq_bot_iff]
  intro a ha
  by_contra hne
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf] at ha
  have hne' : a ≠ 0 := hne
  exact (R_100.infinite_maximal prm)
    ((R_100.finite_maximal_mem prm a hne').subset fun m hm => ⟨hm, ha m hm⟩)

end

section

/-- **`RING_000100` is a UFD** (DaRT: *"localization of a UFD is a UFD"*): `ℚ[x_0, x_1, …]` is a
UFD (`MvPolynomial.uniqueFactorizationMonoid`, any set of variables), and a localization of a UFD is
one (`instUniqueFactorizationMonoidLocalization`). -/
@[dart_ring_property]
theorem P_114_R_100 (prm : R_100.Param) : P_114 (R_100 prm) :=
  ⟨⟨⟨mul_comm⟩⟩, inferInstance,
    inferInstanceAs (UniqueFactorizationMonoid (Localization (S_100 prm)))⟩

end

section

/-- **`RING_000100` is a regular ring**: Noetherian (`R_100.isNoetherianRing`), and every
localization at a prime is a localization of some `K[x_j ∣ j ∈ I_i]` (`I_i` finite) at a prime,
hence regular local (`R_100.isRegularLocalRing_localization`). -/
@[dart_ring_property]
theorem P_116_R_100 (prm : R_100.Param) : P_116 (R_100 prm) :=
  ⟨⟨⟨mul_comm⟩⟩, R_100.isRegularRing prm⟩

end

end DartLean
