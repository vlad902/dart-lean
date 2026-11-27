module

public import DartLean.Slop.FPF.FPFDeltaStar

@[expose] public section

universe u

namespace DartLean

/-! # Theorem Δ\* with a left ideal as target (Faticoni 1988, Cor. 2.10)

T. G. Faticoni, *Localization in finite dimensional FPF rings*, Pacific J. Math. 134 (1988)
79–99, Cor. 2.10: "Let `L` be a submodule of `E`.  Assume that for each of the projection maps
`π_ij`, the module `π_ij(L)` is mixed.  Then each finitely generated submodule of `E` embeds in
`L`.  Proof: use the proof of (2.6) verbatim."  Left-handed here, for a left ideal `L` of `R`.

`FPFDeltaStar.base` / `FPFDeltaStar.main` are proved for a left ideal `L` as target under the
mixed-projection hypothesis `FPFDeltaStar.MixedFor ι L` (whenever `ρ(ι 1)` is not singular, some
`ρ(ι ℓ)`, `ℓ ∈ L`, is not singular).  This file specialises them to `X = R`:

* **`exists_injective_of_mixedFor`** — Cor. 2.10 for `X = R`: over a left FPF ring of finite
  left uniform dimension, `R` embeds in every left ideal `L` with `MixedFor ι L`.
-/

namespace FPFDeltaStarIdeal

open Module FPFDeltaStar

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]

/-- **Faticoni 1988, Cor. 2.10 for `X = R`** (left-handed).  Over a left FPF ring of finite left
uniform dimension, with `E` injective containing `R` essentially via `ι`, `R` embeds in every
left ideal `L` with mixed projections (`MixedFor ι L`). -/
theorem exists_injective_of_mixedFor (hfpf : P_79.{u}.left R) (h85 : P_85.left R)
    (hE : Module.Injective R E) {ι : R →ₗ[R] E} (hι : Function.Injective ι)
    (hess : IsEssential (LinearMap.range ι)) {L : Submodule R R} (hmix : MixedFor ι L) :
    ∃ γ : R →ₗ[R] L, Function.Injective γ := by
  obtain ⟨t, N, _, _, hNpm, hNfin, hNfaith⟩ := hasUniformFaithfulData_of_P_85 h85
  obtain ⟨A, hXA, -, -, hAinj⟩ := exists_isCompl_isEssentialIn_of_injective hE (LinearMap.range ι)
  obtain ⟨γ, hγ, -⟩ := main hfpf N hNpm hNfin hNfaith hι hess hmix ((udim R R).toNat + 1) A ⊥ hAinj
    (fun hc => not_hasIndepChain_range (M := R) h85 hι (hc.of_isEssentialIn hXA))
    disjoint_bot_right R inferInstance ι hXA.le
  refine ⟨γ, ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun x hx => hι (by rw [hγ x hx, map_zero])

end FPFDeltaStarIdeal

end DartLean
