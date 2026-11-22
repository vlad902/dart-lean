module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_18.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000025`: "ring is semisimple ===> ring is Frobenius".

`P_18` unfolds to `(IsNoetherianRing R ∧ Module.Injective R R) ∧
Nonempty (↥(soc R) ≃ₗ[R] R ⧸ J(R))`, and for a semisimple ring:

* Noetherian is automatic (a semisimple module that is finitely generated — here `R` over
  itself — has finite length, cf. `IsSemisimpleModule.finite_tfae`);
* self-injectivity follows from Baer's criterion, since every left ideal `I` is a direct
  summand, so any `g : I →ₗ[R] R` extends as `g ∘ (projection onto I)`;
* `soc R = ⊤` (`IsSemisimpleModule.sSup_simples_eq_top`) and `J(R) = ⊥`
  (`IsSemisimpleRing.jacobson_eq_bot`), so both sides of the socle isomorphism are just `R`. -/
@[dart_ring_theorem]
theorem T_25 : P_5 R → P_18 R := by
  dsimp [P_5, P_18, P_19, P_64, P_80]
  intro hss
  have : IsSemisimpleRing R := hss
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · -- Baer's criterion: every left ideal is a direct summand of `R`.
    refine Module.Baer.injective (fun I g ↦ ?_)
    obtain ⟨N, hN⟩ := exists_isCompl I
    refine ⟨g ∘ₗ I.projectionOnto N hN, fun x hx ↦ ?_⟩
    simp [Submodule.projectionOnto_apply_of_mem_left hN hx]
  · have hsoc : Ring.socle R = ⊤ := TauCeti.socle_eq_top
    have hjac : Ring.jacobson R = ⊥ := IsSemisimpleRing.jacobson_eq_bot R
    exact ⟨(LinearEquiv.ofEq _ _ hsoc).trans
      (Submodule.topEquiv.trans (Submodule.quotEquivOfEqBot _ hjac).symm)⟩

end DartLean
