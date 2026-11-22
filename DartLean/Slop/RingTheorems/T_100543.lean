module

public import DartLean.Slop.FPF.SemiperfectFPFSimpleInjective

@[expose] public section

universe u

namespace DartLean

/-! # `T_100543` — a semiperfect ring that is FPF on both sides is simple-injective

**Citation** (`T_100543/CITE.yaml`): V. Camillo, *How injective is a semiperfect F.P.F. ring?*,
Comm. Algebra 17 (1989) 1951–1954, condition 1 of the Theorem, together with S. S. Page,
*Semiperfect FPF rings*, Proc. AMS 89 (1983) 395–401, Theorem 2.1.  The assembly (in particular
the same-type step, which avoids Camillo's restriction to basic rings) is our own.

**Proof** (`SPFPF.P_107_left_of_P_25_of_P_79_left_right`, left simple-injectivity; the right
half is the same statement for `Rᵐᵒᵖ`).
* *Reduction to min-injectivity* (`SPFPF.P_107_left_of_minInjective`, semiperfect + left FPF).
  For `f : I → R` with simple image `V`, extend `ι ∘ f` to `τ : R → E(R)`; Page's theorem gives
  `f(x) c = x b` with `x ↦ x c` injective, and extending `v c ↦ v` on the simple left ideal `V c`
  to `y ↦ y a` gives `f(x) = x b a`.
* *Min-injectivity* (`SPFPF.minInjective`).  With local idempotents `εᵢ` (`R εᵢ` uniform,
  Faith–Page 2.1A), a map from a simple left ideal splits into maps `K' → R εⱼ` with
  `K' ≤ R εᵢ`.
  - `R εᵢ ≇ R εⱼ`: Camillo's condition 1 (`SPFPF.exists_mul_of_not_iso`), from Page's
    splitting and the locality of `εᵢ R εᵢ`.
  - `R εᵢ ≅ R εⱼ` (`SPFPF.exists_mul_of_le_span`): for `S = soc(R e)`, choose representatives
    `T` of the types, `e₀ = ∑_T εₕ`, and `k = e' k` generating `S` with `e' ∈ T`.  Right FPF
    on `R / (k R + (1 - e₀) R)` gives a two-sided ideal `Y ≠ 0` with `e₀ Y ⊆ k R`; its faithful
    alternative would split `R e'` off `R (e₀ - e')` (`SPFPF.false_of_trace`).  Fullness of `e₀`
    and condition 1 give `S ⊆ Y`, so `σ(k) = e₀ σ(k) ∈ k R`.
-/

variable {R : Type u} [Ring R]

/-- **T_100543, left half** (side codes `0 ∧ 1 ⟹ 2`). -/
theorem T_100543_left : P_25 R ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) → P_107.left R :=
  fun ⟨h25, hl, hr⟩ => SPFPF.P_107_left_of_P_25_of_P_79_left_right h25 hl hr

/-- **T_100543, right half** (side codes `0 ∧ 1 ⟹ 3`). -/
theorem T_100543_right : P_25 R ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) → P_107.right R :=
  fun ⟨h25, hl, hr⟩ => SPFPF.P_107_left_of_P_25_of_P_79_left_right (R := Rᵐᵒᵖ)
    (P_25.symmetric h25) hr (P_79.well_defined (RingEquiv.opOp R) hl)

/-- **T_100543** (side codes `0 ∧ 1 ⟹ 1`): *semiperfect ∧ FPF (both sides) ⟹ simple-injective
(both sides)*. -/
@[dart_ring_theorem]
theorem T_100543 :
    P_25 R ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) → P_107.left R ∧ P_107.right R :=
  fun h => ⟨T_100543_left h, T_100543_right h⟩

end DartLean
