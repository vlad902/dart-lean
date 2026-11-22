module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.RingProperties.P_74.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000018`: *"ring is simple ===> ring is primitive on the left and right"*.

`P_3` is `IsSimpleRing` (a `SymmetricRingProperty`); `P_74` is "primitive", which is *not* symmetric
in general, so it is a plain `RingProperty` and we state the left-handed version `P_74.left`, per
this repo's convention.

Proof.  A simple ring is nontrivial, so it has a maximal *left* ideal `m` (Zorn).  Then `R ⧸ m` is
a simple left `R`-module (`isSimpleModule_iff_isCoatom`, since `Ideal.IsMaximal` *is* `IsCoatom`).
Its annihilator `A := Module.annihilator R (R ⧸ m)` is a two-sided ideal of `R`, and `A ≤ m`
because `a • (1 : R ⧸ m) = 0` says exactly `a ∈ m`; in particular `A ≠ ⊤`.  Simplicity of `R` then
forces `A = ⊥`, i.e. `R ⧸ m` is faithful (`Module.annihilator_eq_bot`).  So `R ⧸ m` is a faithful
simple left module and `R` is left primitive. -/
@[dart_ring_theorem]
theorem T_18 : P_3 R → P_74.left R ∧ P_74.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_3, P_74]
  intro h
  have : IsSimpleRing R := h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  -- The annihilator of `R ⧸ m` is contained in `m`.
  have hle : Module.annihilator R (R ⧸ m) ≤ m := by
    intro a ha
    have h1 : a • (Submodule.Quotient.mk (p := m) (1 : R)) = 0 :=
      Module.mem_annihilator.mp ha _
    rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero] at h1
  refine ⟨R ⧸ m, inferInstance, inferInstance, isSimpleModule_iff_isCoatom.mpr hm.out, ?_⟩
  rw [← Module.annihilator_eq_bot]
  -- `Module.annihilator` is two-sided, so simplicity of `R` gives `⊥` or `⊤`; `⊤` is excluded
  -- since the annihilator sits inside the proper ideal `m`.
  rcases (IsSimpleOrder.eq_bot_or_eq_top
      (Ideal.toTwoSided (Module.annihilator R (R ⧸ m)))) with hb | ht
  · have := congrArg TwoSidedIdeal.asIdeal hb
    rwa [Ideal.asIdeal_toTwoSided, TwoSidedIdeal.bot_asIdeal] at this
  · exfalso
    have htop : Module.annihilator R (R ⧸ m) = ⊤ := by
      have := congrArg TwoSidedIdeal.asIdeal ht
      rwa [Ideal.asIdeal_toTwoSided, TwoSidedIdeal.top_asIdeal] at this
    exact hm.ne_top (top_le_iff.mp (htop ▸ hle))

end DartLean
