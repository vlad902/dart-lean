module

public import DartLean.Slop.Idealization.NilKernelTransfer
public import DartLean.Slop.Rings.R_145.Def
public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.Rings.R_144.Properties
public import DartLean.Slop.RingTheorems.T_294
public import DartLean.Slop.RingTheorems.T_100336

@[expose] public section

/-! # `R_145`: ring-property facts

Proofs of `P_m` facts about `R_145` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

variable {prm : R_145.Param}

/-- **`RING_000145` is strongly connected** (`PROP_000037`): the idempotents of the trivial
extension `R_144 ⋉ Q/S_ℳ` are exactly `0` and `1`. -/
@[dart_ring_property]
theorem P_37_R_145 (prm : R_145.Param) : P_37 (R_145 prm) := by
  intro e he
  have h : e ∈ idempotents (TrivSqZeroExt (R_144 prm) (Mod145 prm)) := he
  rw [idempotents_trivSqZeroExt (R := R_144 prm) (M := Mod145 prm)] at h
  simpa using h

/-- **`RING_000145` is universally Japanese** (`PROP_000139`).  "UJmin": a finite-type
`R_145`-domain kills the nil ideal `0 ⋉ Q/S_ℳ`, so it is a finite-type `R_144`-domain
(`NilKernel.P_139_trivSqZeroExt`); and `R_144` is a Prüfer (Bézout, `T_294`) N-2 domain
(`P_138_R_144`), hence universally Japanese by `T_100336`. -/
@[dart_ring_property]
theorem P_139_R_145 (prm : R_145.Param) : P_139 (R_145 prm) := by
  have h112 : P_112 (R_144 prm) := ((T_294 (R := R_144 prm)).mp ⟨Or.inl (P_68_left_R_144 prm),
      P_1_R_144 prm⟩).1
  exact NilKernel.P_139_trivSqZeroExt (D := R_144 prm) (M := Mod145 prm)
    ((T_100336 (R := R_144 prm)).mp ⟨P_138_R_144 prm, h112⟩).1

end

end DartLean
