module

public import DartLean.Slop.RingTheorems.T_101252.ValuationN2DVR
public import DartLean.RingProperties.P_112.Def
public import DartLean.Slop.RingProperties.P_138.Def
public import DartLean.Slop.RingProperties.P_142.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101252` — Prüfer domain ∧ N-2 ∧ J-0 ⟹ J-1

**Proof.**  Uncited: a search of DaRT's publications and of S. Lyu, *The Japanese and universally
Japanese properties for valuation rings and Prüfer domains*, J. Algebra (2025), arXiv:2502.12357
(which characterizes N-2 Prüfer domains but says nothing about J-1) found no source.  The half of
Lyu's Lemma 18 that is needed is reproved here.  Let `D` be a Prüfer N-2 domain with
`D(f) ⊆ Reg` for some `f ≠ 0` (J-0); `D_P` is a valuation ring for every prime `P`.

1. *A nonzero regular prime is maximal* (`PruferJ1.eq_of_isRegularLocalRing`): if `0 ≠ P ⊊ 𝔪`
   with `D_P` a DVR, then in `L = K(√π)`, `π` a uniformizer of `D_P`, the `√π`-coordinates of
   the integral closure of `D_𝔪` form a non-finitely-generated module, against N-2.
2. Let `Q ∈ Reg` with `f ∈ Q`.  Then `D_Q` is a DVR; pick `t ∈ D` a uniformizer of `D_Q`.
   * Near `Q`, `V(f) ⊆ V(t)`: `t^n s₀ = f r` for some `s₀ ∉ Q`.
   * Near `Q`, `c²t ∈ D_P ⟹ c ∈ D_P` for `c ∈ K` (`PruferJ1.exists_sq_mul_bound`): in
     `L = K(√t)` the `√t`-coordinates of the integral closure of `D` form a finitely generated
     `D`-module (N-2) whose generators lie in `D_Q` (parity of the `D_Q`-valuation in the norm);
     `σ ∉ Q` clears their denominators.
3. Let `P ∌ s₀σ` be singular.  Then `f ∈ P` (J-0), so `t ∈ P`; in the valuation ring `D_P`,
   `t = x²w` forces `x` to be a unit (step 2), so `D_P` is a DVR, which is impossible, or some
   nonzero prime `P' ⊊ P` avoids `t` (`PruferJ1.isDVR_or_exists_prime`).  `P'` is not regular
   (step 1, as `P' ⊊ P` is not maximal), so `f ∈ P'`, hence `t ∈ P'`: contradiction.  So
   `D(s₀σ)` is an open neighbourhood of `Q` inside `Reg`.

**Statement vs. entry.**  Same as the entry.  Every hypothesis is used: Prüfer for the valuation
rings `D_P`, N-2 in steps 1 and 2, J-0 for `f`. -/

variable {R : Type u} [Ring R]

/-- **T_101252** (matching `T_101252/LOG.yaml`, side codes `0:112 ∧ 0:138 ∧ 0:142 ⟹ 0:141`):
*Prüfer domain ∧ N-2 ∧ J-0 ⟹ J-1.* -/
@[dart_ring_theorem]
theorem T_101252 : P_112 R ∧ P_138 R ∧ P_142 R → P_141 R := by
  rintro ⟨⟨hc, hdom, hpr⟩, ⟨hc', hdom', hJ⟩, ⟨hc'', h0⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, PruferJ1.isOpen_regularLocus hpr (IsN2.of_isJapanese hJ) h0⟩

end DartLean
