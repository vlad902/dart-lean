module

public import DartLean.Slop.ChainConditions.GoldieDimension

/-! # Uniform dimension is invariant under isomorphism

`hasIndepChain_orderIso`, `hasIndepChain_orderIso_iff` and `udimIn_orderIso` transport
independent chains and `udimIn` along an order isomorphism of submodule lattices, giving
`udim_ringEquiv`: `udim R R = udim S S` for `R ≃+* S`.
-/

@[expose] public section

universe u v

namespace DartLean

section
variable {R : Type*} [Ring R] {S : Type*} [Ring S]
  {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module S N]

theorem hasIndepChain_orderIso (E : Submodule R M ≃o Submodule S N) :
    ∀ (n : ℕ) (A : Submodule R M), HasIndepChain n A → HasIndepChain n (E A)
  | 0, _, _ => trivial
  | n + 1, A, ⟨V, W, hV0, hVA, hWA, hd, hW⟩ =>
    ⟨E V, E W, fun h => hV0 (E.injective (h.trans E.map_bot.symm)), E.monotone hVA,
      E.monotone hWA, by rw [disjoint_iff] at hd ⊢; rw [← map_inf, hd, map_bot], hasIndepChain_orderIso E n W hW⟩

theorem hasIndepChain_orderIso_iff (E : Submodule R M ≃o Submodule S N) (n : ℕ)
    (A : Submodule R M) : HasIndepChain n (E A) ↔ HasIndepChain n A :=
  ⟨fun h => by simpa using hasIndepChain_orderIso E.symm n _ h, hasIndepChain_orderIso E n A⟩

theorem udimIn_orderIso (E : Submodule R M ≃o Submodule S N) (A : Submodule R M) :
    udimIn (E A) = udimIn A := by
  simp only [udimIn, hasIndepChain_orderIso_iff]

/-- `udim` of the regular module is a ring-isomorphism invariant. -/
theorem udim_ringEquiv {R : Type*} [Ring R] {S : Type*} [Ring S] (φ : R ≃+* S) :
    udim R R = udim S S := by
  have : RingHomInvPair (φ : R →+* S) (φ.symm : S →+* R) := RingHomInvPair.of_ringEquiv φ
  have : RingHomInvPair (φ.symm : S →+* R) (φ : R →+* S) := RingHomInvPair.of_ringEquiv φ.symm
  set E : Submodule R R ≃o Submodule S S :=
    Submodule.orderIsoMapComap φ.toSemilinearEquiv with hE
  have := udimIn_orderIso E ⊤
  have h2 : E ⊤ = ⊤ := E.map_top
  rw [h2] at this
  exact this.symm

end

end DartLean
