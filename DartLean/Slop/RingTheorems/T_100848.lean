module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_143.Def
public import TauCeti.RingTheory.AdicCompletion.Noetherian

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # `T_100848` — a complete local coherent ring with nonzero socle is Noetherian

**Proof** (`T100848.isNoetherianRing_of_coherent_of_socle_ne_bot`).  Let `(R, 𝔪)` be commutative
local and `𝔪`-adically complete and separated (`P_143`), coherent (`P_87`) with nonzero socle
(`P_100`).
1. A simple ideal `p` and `0 ≠ m ∈ p` give `ann(m) = ker(r ↦ r • m : R → p)`, a maximal ideal
   (`ker_toSpanSingleton_isMaximal`), so `ann(m) = 𝔪`.
2. The principal ideal `(m)` is finitely presented (coherence), and `R → (m)`, `r ↦ r m`, is onto
   with kernel `ann(m) = 𝔪`; so `𝔪` is finitely generated (`Module.FinitePresentation.fg_ker`).
3. A complete local ring with finitely generated maximal ideal is Noetherian (Stacks
   [05GH](https://stacks.math.columbia.edu/tag/05GH); TauCeti
   `Ideal.isNoetherianRing_of_isAdicComplete`).

Coherence is used only for the single principal ideal `(m)`.

**Citation.**  None for the combination; Stacks 05GH covers step 3 only. -/

namespace T100848

/-- **T_100848 core.**  A local ring that is `𝔪`-adically complete (and separated), in which every
finitely generated ideal is finitely presented and whose socle is nonzero, is Noetherian. -/
theorem isNoetherianRing_of_coherent_of_socle_ne_bot {R : Type u} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    (hcoh : ∀ I : Ideal R, I.FG → Module.FinitePresentation R I) (hs : Ring.socle R ≠ ⊥) :
    IsNoetherianRing R := by
  rw [Ring.socle_def] at hs
  obtain ⟨p, hp, hpne⟩ : ∃ p ∈ {p : Ideal R | IsSimpleModule R p}, p ≠ ⊥ := by
    by_contra h
    push Not at h
    exact hs (sSup_eq_bot.mpr h)
  have : IsSimpleModule R p := hp
  obtain ⟨m, hmp, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpne
  have hm' : (⟨m, hmp⟩ : p) ≠ 0 := fun h => hm0 (congrArg Subtype.val h)
  have hker : LinearMap.ker (LinearMap.toSpanSingleton R p ⟨m, hmp⟩) = maximalIdeal R :=
    eq_maximalIdeal (IsSimpleModule.ker_toSpanSingleton_isMaximal R hm')
  set I : Ideal R := Ideal.span {m}
  have : Module.FinitePresentation R I := hcoh I ⟨{m}, by simp [I]⟩
  set f : R →ₗ[R] I := LinearMap.toSpanSingleton R I ⟨m, Ideal.mem_span_singleton_self m⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨a, Subtype.ext (by simp [f])⟩
  have hfker : LinearMap.ker f = maximalIdeal R := by
    rw [← hker]
    ext r
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, f]
    constructor
    · intro h
      exact Subtype.ext (by simpa using congrArg Subtype.val h)
    · intro h
      exact Subtype.ext (by simpa using congrArg Subtype.val h)
  have hfg : (maximalIdeal R).FG := hfker ▸ Module.FinitePresentation.fg_ker f hf
  have : IsNoetherianRing (R ⧸ maximalIdeal R) := by
    let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
    infer_instance
  exact Ideal.isNoetherianRing_of_isAdicComplete (maximalIdeal R) hfg

end T100848

/-- **`T_100848`**: *ring is complete local AND ring is coherent on the left AND ring is nonzero
socle on the left ===> ring is Noetherian on the left.*  `P_143` includes commutativity, so all
sides agree. -/
@[dart_ring_theorem]
theorem T_100848 {R : Type u} [Ring R] (h : P_143 R ∧ P_87.left R ∧ P_100.left R) :
    P_64.left R := by
  obtain ⟨⟨hc, hloc, hcomp⟩, hcoh, hs⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact T100848.isNoetherianRing_of_coherent_of_socle_ne_bot hcoh hs

/-- Mirror of `T_100848`: complete local ∧ coherent (right) ∧ nonzero socle (right) ⟹
Noetherian (right). -/
theorem T_100848_right {R : Type u} [Ring R] (h : P_143 R ∧ P_87.right R ∧ P_100.right R) :
    P_64.right R :=
  T_100848 (R := Rᵐᵒᵖ) ⟨(P_143.symmetric_iff' R).mp h.1, h.2.1, h.2.2⟩

end DartLean
