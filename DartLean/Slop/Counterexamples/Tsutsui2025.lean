module

public import DartLean.Slop.Rings.R_101715.Properties
public import DartLean.RingProperties.P_4.Def
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

/-! # Tsutsui 2025 Thms 6–8 are false

H. Tsutsui, *On one-sided ideal structure of rings in which every proper ideal is prime*,
JP J. Algebra Number Theory Appl. **64**(1) (2025) 1–10, doi:10.17654/0972555525001.
Definitions (pp. 8–9, rings with identity):

* "A prime ring R is called right bounded if every essential right ideal contains a nonzero
  two-sided ideal." — `IsRightBounded` (`DartLean/Slop/Injectivity/BoundedRing.lean`);
* "A ring R is called strongly prime if every nonzero two-sided ideal of R contains a finitely
  generated left ideal whose right annihilator is zero." — `IsStronglyPrimeT` below;
* fully prime (every proper ideal is prime) — `P_17`.

Statements (p. 9; Thms 7–8 are repeated as Props 4–5 of the author's RIMS 2025 workshop report):

* **Thm 6.** "A fully prime right bounded ring R is semiprimitive and every right ideal I of R is
  idempotent."
* **Thm 7.** "A right Goldie fully prime right bounded ring R is simple Artinian."
* **Thm 8.** "Let R be a fully prime right bounded ring. Then R is simple if and only if R is
  strongly prime."

**Counterexample**: `X = R_101715ᵐᵒᵖ` (`DartLean/Slop/Rings/R_101715/`, the opposite of the
absorbing Weyl tower `ℚ + Σₙ A₁(Dₙ)yₙ`) is a fully prime, right Goldie, right bounded domain that
is not simple (hence not simple Artinian); being a domain it is strongly prime; and the right
ideal of `X` corresponding to the left ideal `R_101715 · g` (`g = layerR 0 1`, a nonzero element
of the maximal ideal `P₀`) is not idempotent: every product of two of its elements lies in
`P₀ · g`, and `g = p g` forces `p = 1 ∉ P₀`. So Thm 6 (second claim), Thm 7, and the
"strongly prime ⟹ simple" direction of Thm 8 all fail.

**The defect** is the claim (p. 8) "By Propositions 3.5.25 and 3.5.38 in Rowen [8], a prime right
bounded ring satisfies the right AR-property" (L. Rowen, *Ring Theory* I). Rowen's argument
applies boundedness in the factor rings `R/Ann M`, so it needs `R` *fully* right bounded
(every prime image right bounded). The factor rings `X/Pⱼ ≅ (Rⱼ)ᵐᵒᵖ` of `X` with `j ≥ 1` are not
right bounded, and the right AR-property fails for `X` — Thm 6's proof
`I = I ∩ I ⊆ RI ∩ I = IRI = I²` uses it, and the non-idempotent right ideal above witnesses its
failure; Thms 7–8 are derived from Thm 6.

Conventions: `P.right R = P.toPred Rᵐᵒᵖ` (right ideals of `R` are left ideals of `Rᵐᵒᵖ`,
i.e. `Ideal Rᵐᵒᵖ`), `IsRightBounded R = IsLeftBounded Rᵐᵒᵖ`, `P_3` simple, `P_4` simple Artinian,
`P_17` fully prime, `P_86` (left) Goldie, so `P_86.right` is right Goldie. -/

namespace DartLean

universe u

/-- H. Tsutsui's **strongly prime** (JP J. Algebra Number Theory Appl. 64 (2025), p. 9): every
nonzero two-sided ideal `T` contains a finitely generated left ideal `L` whose right annihilator
`{x | L x = 0}` is zero. Left ideals are Mathlib's `Ideal R`. (Suffix `T` for Tsutsui, to avoid
clashing with other notions of "strongly prime".) -/
def IsStronglyPrimeT (R : Type u) [Ring R] : Prop :=
  ∀ T : TwoSidedIdeal R, T ≠ ⊥ →
    ∃ L : Ideal R, L.FG ∧ L ≤ T.asIdeal ∧ ∀ x : R, (∀ a ∈ L, a * x = 0) → x = 0

/-- A nonzero two-sided ideal has a nonzero element. -/
theorem exists_ne_zero_of_twoSidedIdeal_ne_bot {R : Type u} [Ring R] {T : TwoSidedIdeal R}
    (hT : T ≠ ⊥) : ∃ a ∈ T, a ≠ 0 := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  exact hT (TwoSidedIdeal.ext fun x => ⟨fun hx => (TwoSidedIdeal.mem_bot _).2 (h x hx),
    fun hx => ((TwoSidedIdeal.mem_bot _).1 hx) ▸ T.zero_mem⟩)

/-- A ring without zero divisors is strongly prime (in Tsutsui's sense). -/
theorem IsStronglyPrimeT.of_noZeroDivisors {R : Type u} [Ring R] [NoZeroDivisors R] :
    IsStronglyPrimeT R := by
  intro T hT
  obtain ⟨a, haT, ha0⟩ := exists_ne_zero_of_twoSidedIdeal_ne_bot hT
  refine ⟨Ideal.span {a}, Submodule.fg_span_singleton a,
    (Ideal.span_singleton_le_iff_mem _).2 (TwoSidedIdeal.mem_asIdeal.2 haT), fun x hx => ?_⟩
  exact (mul_eq_zero.mp (hx a (Ideal.mem_span_singleton_self a))).resolve_left ha0

/-- A simple ring is strongly prime (in Tsutsui's sense). -/
theorem IsStronglyPrimeT.of_isSimpleRing {R : Type u} [Ring R] [IsSimpleRing R] :
    IsStronglyPrimeT R := by
  intro T hT
  rcases IsSimpleOrder.eq_bot_or_eq_top T with h | rfl
  · exact absurd h hT
  refine ⟨⊤, ⟨{1}, by simp⟩, fun x _ => by simp,
    fun x hx => by simpa using hx 1 Submodule.mem_top⟩

namespace R_101715

open Tower

/-- The element `g = 1 · y₀ ∈ P₀` of `R_101715`. -/
noncomputable def g : R_101715 := layerR weylStep 0 1

theorem g_mem_P : g ∈ P weylStep 0 := layerR_mem_P _ le_rfl 1

theorem g_ne_zero : g ≠ 0 := layerR_ne_zero _ one_ne_zero

/-- The principal left ideal `R_101715 · g` is not idempotent: `g ∉ (Rg)(Rg)`. -/
theorem g_notMem_span_mul_span :
    g ∉ Ideal.span {g} * Ideal.span ({g} : Set R_101715) := by
  -- every product lies in the left ideal `P₀ · g`
  let Q : Ideal R_101715 :=
    Submodule.map (LinearMap.toSpanSingleton R_101715 R_101715 g) (P weylStep 0).asIdeal
  have hle : Ideal.span {g} * Ideal.span ({g} : Set R_101715) ≤ Q := by
    rw [Ideal.mul_le]
    intro r hr s hs
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    refine ⟨a * g * b, ?_, ?_⟩
    · exact TwoSidedIdeal.mem_asIdeal.2
        ((P weylStep 0).mul_mem_right _ _ ((P weylStep 0).mul_mem_left _ _ g_mem_P))
    · simp [mul_assoc]
  intro hg
  obtain ⟨p, hp, hpg⟩ := hle hg
  simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hpg
  have : (p - 1) * g = 0 := by rw [sub_mul, hpg, one_mul, sub_self]
  have hp1 : p = 1 := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right g_ne_zero)
  exact one_notMem_P weylStep 0 (hp1 ▸ TwoSidedIdeal.mem_asIdeal.1 hp)

end R_101715

/-! ### Properties of `X = R_101715ᵐᵒᵖ` -/

/-- `R_101715ᵐᵒᵖ` is fully prime. -/
theorem P_17_R_101715_op : P_17 R_101715ᵐᵒᵖ :=
  (SymmetricRingProperty.symmetric_iff' _ _).1 P_17_R_101715

/-- `R_101715ᵐᵒᵖ` is not simple. -/
theorem not_P_3_R_101715_op : ¬ P_3 R_101715ᵐᵒᵖ := fun h =>
  not_P_3_R_101715 ((SymmetricRingProperty.symmetric_iff' _ _).2 h)

/-- `R_101715ᵐᵒᵖ` is not simple Artinian. -/
theorem not_P_4_R_101715_op : ¬ P_4 R_101715ᵐᵒᵖ := fun h => not_P_3_R_101715_op h.1

/-- `R_101715ᵐᵒᵖ` is strongly prime in Tsutsui's sense (it is a domain). -/
theorem isStronglyPrimeT_R_101715_op : IsStronglyPrimeT R_101715ᵐᵒᵖ :=
  IsStronglyPrimeT.of_noZeroDivisors

/-- `R_101715ᵐᵒᵖ` has a non-idempotent right ideal (a left ideal of `R_101715ᵐᵒᵖᵐᵒᵖ`). -/
theorem exists_right_ideal_mul_self_ne_R_101715_op :
    ∃ I : Ideal R_101715ᵐᵒᵖᵐᵒᵖ, I * I ≠ I := by
  let e := RingEquiv.opOp R_101715
  refine ⟨(Ideal.span {R_101715.g}).map e, fun h => R_101715.g_notMem_span_mul_span ?_⟩
  have hg : e R_101715.g ∈ (Ideal.span {R_101715.g}).map e :=
    Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  have hle : (Ideal.span {R_101715.g}).map e * (Ideal.span {R_101715.g}).map e ≤
      (Ideal.span {R_101715.g} * Ideal.span {R_101715.g}).map e := by
    rw [Ideal.mul_le]
    intro r hr s hs
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_of_equiv e r).1 hr
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_of_equiv e s).1 hs
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul ha hb)
  rw [← h] at hg
  obtain ⟨x, hx, hxe⟩ := (Ideal.mem_map_of_equiv e _).1 (hle hg)
  rwa [e.injective hxe] at hx

/-! ### The refutations -/

/-- **Tsutsui, Thm 6 is false** (JP J. Algebra Number Theory Appl. 64 (2025), Thm 6, p. 9):
"A fully prime right bounded ring R is semiprimitive and every right ideal I of R is idempotent."
We refute the second conclusion. A right ideal of `R` is a left ideal of `Rᵐᵒᵖ`, i.e.
`I : Ideal Rᵐᵒᵖ`, and "idempotent" is `I * I = I` (Mathlib's product of left ideals, the
additive span of the products, whose underlying set agrees with `I²` computed in `R`).
Counterexample: `R_101715ᵐᵒᵖ`. -/
theorem not_tsutsui_thm6 :
    ¬ ∀ (R : Type) [Ring R], P_17 R → IsRightBounded R → ∀ I : Ideal Rᵐᵒᵖ, I * I = I := by
  intro h
  obtain ⟨I, hI⟩ := exists_right_ideal_mul_self_ne_R_101715_op
  exact hI (h R_101715ᵐᵒᵖ P_17_R_101715_op isRightBounded_R_101715_op I)

/-- **Tsutsui, Thm 7 is false** (JP J. Algebra Number Theory Appl. 64 (2025), Thm 7, p. 9;
= Prop 4 of the RIMS 2025 report): "A right Goldie fully prime right bounded ring R is simple
Artinian." Right Goldie is `P_86.right` (`P_86` is left Goldie, `.right` evaluates it on `Rᵐᵒᵖ`);
simple Artinian is `P_4`. Counterexample: `R_101715ᵐᵒᵖ`. -/
theorem not_tsutsui_thm7 :
    ¬ ∀ (R : Type) [Ring R], P_86.right R → P_17 R → IsRightBounded R → P_4 R := fun h =>
  not_P_4_R_101715_op
    (h R_101715ᵐᵒᵖ P_86_right_R_101715_op P_17_R_101715_op isRightBounded_R_101715_op)

/-- **Tsutsui, Thm 8 is false** (JP J. Algebra Number Theory Appl. 64 (2025), Thm 8, p. 9;
= Prop 5 of the RIMS 2025 report): "Let R be a fully prime right bounded ring. Then R is simple
if and only if R is strongly prime." Simple is `P_3`, strongly prime is `IsStronglyPrimeT`.
The direction simple ⟹ strongly prime is true (`IsStronglyPrimeT.of_isSimpleRing`); the converse
fails for `R_101715ᵐᵒᵖ`. -/
theorem not_tsutsui_thm8 :
    ¬ ∀ (R : Type) [Ring R], P_17 R → IsRightBounded R → (P_3 R ↔ IsStronglyPrimeT R) :=
  fun h => not_P_3_R_101715_op
    ((h R_101715ᵐᵒᵖ P_17_R_101715_op isRightBounded_R_101715_op).2 isStronglyPrimeT_R_101715_op)

end DartLean
