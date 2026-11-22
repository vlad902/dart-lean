module

public import DartLean.RingProperties.P_65.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.RingProperties.P_69.Def
public import DartLean.Slop.RingProperties.P_74.Def
public import Mathlib.RingTheory.Noetherian.Orzech

import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # `T_101169` — principal left ideal ring ∧ left primitive ⟹ right primitive

This is a **strengthening** of the rule as it was proposed
(`2:65 ∧ 3:69 ∧ 2:74 ⟹ 3:74`, principal left ideal *domain* ∧ right Ore ∧ left primitive):
neither the domain hypothesis nor the right Ore condition is needed.

**Proof.**  Let `M` be a faithful simple left `R`-module and `0 ≠ m ∈ M`; then
`𝔪 = ann(m)` is a maximal left ideal and the only `r` with `rR ⊆ 𝔪` is `r = 0`.  As `R` is a
principal left ideal ring, `𝔪 = Ra`.

1. *Dedekind finiteness modulo ideals.*  `R` is left Noetherian, so for every two-sided ideal
   `I` (written as a left ideal closed under right multiplication), `xy ≡ 1 (mod I)` implies
   `yx ≡ 1 (mod I)`: the left-linear map `R/I → R/I`, `z ↦ zy`, is surjective
   (`z = (zx)y` mod `I`), hence injective (Orzech), and it kills `yx - 1`.
2. `aR ≠ R`: `at = 1` would give `ta = 1` by (1) with `I = 0`, i.e. `𝔪 = R`.  Choose a maximal
   right ideal `𝔐 ⊇ aR`; `R/𝔐` is a simple right module.
3. *`R/𝔐` is faithful.*  Let `I` be the largest two-sided ideal inside `𝔐`, and suppose
   `0 ≠ r ∈ I`.  Some `rt ∉ 𝔪`, and `rt ∈ I`, so `𝔪 + I = R`: `1 = sa + i`.  By (1)
   `as ≡ 1 (mod I)`, so `1 ∈ aR + I ⊆ 𝔐`, a contradiction.  So `I = 0`, i.e. `R/𝔐` is faithful.

Neither the domain property nor the right Ore condition is used.  Literature search: Cohn,
*Free Ideal Rings and Localization in General Rings* (2006), Exercise 1.3.2 treats the two-sided
PID case via unbounded atoms; Goodearl–Warfield (2004, Ch. 3) record that it is unknown whether
right primitive Noetherian rings are left primitive.  No source stating this one-sided principal
case was found, so the rule is uncited (this project's own proof).
-/

namespace DartLean

universe u

namespace T101169

open MulOpposite

variable {R : Type u} [Ring R]

/-- In a left Noetherian ring, `x y ≡ 1` modulo a two-sided ideal `I` (a left ideal closed under
right multiplication) implies `y x ≡ 1`. -/
theorem mul_sub_one_mem [IsNoetherianRing R] (I : Submodule R R)
    (hI : ∀ z w : R, z ∈ I → z * w ∈ I) {x y : R} (h : x * y - 1 ∈ I) : y * x - 1 ∈ I := by
  let f : (R ⧸ I) →ₗ[R] (R ⧸ I) :=
    I.mapQ I (LinearMap.toSpanSingleton R R y) fun z hz => by
      simpa [LinearMap.toSpanSingleton_apply] using hI z y hz
  have hf : ∀ z : R, f (Submodule.Quotient.mk z) = Submodule.Quotient.mk (z * y) := by
    intro z; simp [f, LinearMap.toSpanSingleton_apply]
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective I w
    refine ⟨Submodule.Quotient.mk (z * x), ?_⟩
    rw [hf, Submodule.Quotient.eq]
    have : z * x * y - z = z * (x * y - 1) := by noncomm_ring
    rw [this]
    exact I.smul_mem z h
  have hinj := IsNoetherian.injective_of_surjective_endomorphism f hsurj
  have h0 : f (Submodule.Quotient.mk (y * x - 1)) = f 0 := by
    rw [hf, map_zero, Submodule.Quotient.mk_eq_zero]
    have : (y * x - 1) * y = y * (x * y - 1) := by noncomm_ring
    rw [this]
    exact I.smul_mem y h
  exact (Submodule.Quotient.mk_eq_zero I).1 (hinj h0)

/-- **Core of T_101169.** A principal left ideal ring that is left primitive is right primitive. -/
theorem P_74_right_of_P_66_left [IsPrincipalIdealRing R] (h74 : P_74.left R) : P_74.right R := by
  obtain ⟨M, _, _, hsimple, hfaith⟩ := h74
  have : Nontrivial M := IsSimpleModule.nontrivial R M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hsurj := IsSimpleModule.toSpanSingleton_surjective R hm
  set 𝔪 : Submodule R R := LinearMap.ker (LinearMap.toSpanSingleton R M m) with h𝔪
  have hcoatom : IsCoatom 𝔪 := LinearMap.isCoatom_ker_of_surjective hsurj
  -- `𝔪` contains no nonzero `rR`
  have hK : ∀ r : R, (∀ s : R, r * s ∈ 𝔪) → r = 0 := by
    intro r hr
    refine eq_of_smul_eq_smul (α := M) fun x => ?_
    obtain ⟨s, rfl⟩ := hsurj x
    have := hr s
    simp only [h𝔪, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at this ⊢
    rw [zero_smul, ← mul_smul, this]
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal 𝔪).principal
  have hmem𝔪 : ∀ x : R, x ∈ 𝔪 ↔ ∃ s : R, s * a = x := by
    intro x; rw [ha, Submodule.mem_span_singleton]; rfl
  -- `a` has no right inverse
  have hna : ∀ t : R, a * t ≠ 1 := by
    intro t ht
    have h1 := mul_sub_one_mem ⊥ (fun z w hz => by simp_all) (x := a) (y := t)
      (by simp [ht])
    have : t * a = 1 := by simpa [sub_eq_zero] using h1
    exact hcoatom.1 (eq_top_iff.2 fun z _ => (hmem𝔪 z).2 ⟨z * t, by rw [mul_assoc, this, mul_one]⟩)
  -- a maximal left ideal of `Rᵐᵒᵖ` (= right ideal of `R`) containing `aR`
  set A : Ideal Rᵐᵒᵖ := Ideal.span {op a} with hA
  have hAne : A ≠ ⊤ := by
    intro h
    have h1 : (1 : Rᵐᵒᵖ) ∈ A := h ▸ Submodule.mem_top
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h1
    exact hna (unop t) (by simpa using congrArg unop ht)
  obtain ⟨𝔐, h𝔐, hA𝔐⟩ := Ideal.exists_le_maximal A hAne
  have haM : ∀ s : R, op (a * s) ∈ 𝔐 := fun s => by
    rw [op_mul]; exact 𝔐.smul_mem (op s) (hA𝔐 (Submodule.mem_span_singleton_self _))
  -- `U` = the right ideal `𝔐` of `R`; `I` = the largest two-sided ideal inside it
  let I : Submodule R R :=
    { carrier := {y | ∀ s t : R, op (s * y * t) ∈ 𝔐}
      add_mem' := fun {y y'} hy hy' s t => by
        rw [mul_add, add_mul, op_add]; exact 𝔐.add_mem (hy s t) (hy' s t)
      zero_mem' := fun s t => by simp
      smul_mem' := fun c y hy s t => by
        rw [smul_eq_mul, ← mul_assoc]; exact hy (s * c) t }
  have hIr : ∀ z w : R, z ∈ I → z * w ∈ I := fun z w hz s t => by
    rw [← mul_assoc, mul_assoc (s * z)]; exact hz s (w * t)
  have hIM : ∀ z ∈ I, op z ∈ 𝔐 := fun z hz => by simpa using hz 1 1
  refine ⟨Rᵐᵒᵖ ⧸ 𝔐, inferInstance, inferInstance,
    isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 h𝔐), ⟨fun {x₁ x₂} hx => ?_⟩⟩
  rw [← sub_eq_zero]
  set x := x₁ - x₂
  have hx0 : ∀ y : Rᵐᵒᵖ ⧸ 𝔐, x • y = 0 := fun y => by rw [sub_smul, hx y, sub_self]
  -- `r := unop x` lies in `I`
  set r := unop x with hr
  have hrI : r ∈ I := by
    intro s t
    have := hx0 (Submodule.Quotient.mk (op s))
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at this
    have h2 := 𝔐.smul_mem (op t) this
    have e : op (s * r * t) = op t • (x * op s) := by
      rw [hr, smul_eq_mul, op_mul, op_mul, op_unop]
    rw [e]; exact h2
  by_contra hx1
  have hr0 : r ≠ 0 := fun h => hx1 (by simpa [hr] using congrArg op h)
  obtain ⟨t, ht⟩ : ∃ t, r * t ∉ 𝔪 := by
    by_contra h; push Not at h; exact hr0 (hK r h)
  -- `𝔪 + R(rt) = R`
  have hsup : 𝔪 ⊔ Submodule.span R {r * t} = ⊤ :=
    hcoatom.2 _ (lt_of_le_of_ne le_sup_left fun h =>
      ht (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  have h1 : (1 : R) ∈ 𝔪 ⊔ Submodule.span R {r * t} := hsup ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
  obtain ⟨s, rfl⟩ := (hmem𝔪 y).1 hy
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hzI : u • (r * t) ∈ I := I.smul_mem u (hIr r t hrI)
  have hsa : s * a - 1 ∈ I := by
    have : s * a - 1 = -(u • (r * t)) := by rw [← hyz]; abel
    rw [this]; exact I.neg_mem hzI
  have has := mul_sub_one_mem I hIr hsa
  apply h𝔐.ne_top
  rw [Ideal.eq_top_iff_one]
  have : (1 : Rᵐᵒᵖ) = op (a * s) - op (a * s - 1) := by simp
  rw [this]
  exact 𝔐.sub_mem (haM s) (hIM _ has)

end T101169

variable {R : Type u} [Ring R]

/-- **T_101169** (matching `T_101169/LOG.yaml`, side codes `2:66 ∧ 2:74 ⟹ 3:74`): *a principal
left ideal ring that is left primitive is right primitive.*  Strengthens the proposed
`2:65 ∧ 3:69 ∧ 2:74 ⟹ 3:74` (no domain, no right Ore hypothesis). -/
@[dart_ring_theorem]
theorem T_101169 : P_66.left R ∧ P_74.left R → P_74.right R := by
  rintro ⟨h66, h74⟩
  have : IsPrincipalIdealRing R := h66
  exact T101169.P_74_right_of_P_66_left h74

/-- The mirror of `T_101169` (`3:66 ∧ 3:74 ⟹ 2:74`): a principal right ideal ring that is right
primitive is left primitive. -/
theorem T_101169_mirror : P_66.right R ∧ P_74.right R → P_74.left R := by
  rintro ⟨h66, h74⟩
  have : IsPrincipalIdealRing Rᵐᵒᵖ := h66
  have h := T101169.P_74_right_of_P_66_left (R := Rᵐᵒᵖ) h74
  exact P_74.well_defined (RingEquiv.opOp R).symm h

/-- The rule as originally proposed (`2:65 ∧ 3:69 ∧ 2:74 ⟹ 3:74`), a corollary of `T_101169`. -/
theorem T_101169_of_P_65 : P_65.left R ∧ P_69.right R ∧ P_74.left R → P_74.right R :=
  fun ⟨h65, _, h74⟩ => T_101169 ⟨h65.2, h74⟩

end DartLean
