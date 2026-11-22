module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.Slop.RingTheorems.T_201

@[expose] public section

universe u

namespace DartLean

/-! # `T_100286` — a dual ring that is linearly compact is self-injective

**Citation** (`T_100286/CITE.yaml`): W. Xue, *Rings with Morita Duality*, LNM 1523, Springer
(1992), Theorem 5.4 (5) ⟹ (4) (with Propositions 5.1–5.3): a ring that is linearly compact and
dual (double annihilator conditions) on both sides is self-injective on both sides.

**Generalization.**  `T_100286` proves *Ikeda–Nakayama (left) ∧ dual (right) ∧ linearly compact
(right) ⟹ self-injective (left)*: linear compactness is only needed on the side opposite to the
injectivity (Xue, Prop. 5.2), and left duality only enters through the left Ikeda–Nakayama
condition (`T_201`: dual on both sides ⟹ IN on both sides).  `T_100286_dual` is the form with
duality on both sides, and the entry's both-sided form is `T_100286_both`.  Using IN instead of
left duality goes beyond Xue's statement.

Proof.  (F-injectivity) A hom `g : Ra → R` is right multiplication: `g a ∈ r(l(a)) = aR`.  On a
sum `L₁ + L₂` of finitely generated left ideals, two solutions `x₁, x₂` differ by an element of
`r(L₁ ∩ L₂) = r(L₁) + r(L₂)` (IN), which corrects them to a common solution.  (Gluing) The sets
`{x | i x = g i}` are cosets of the right ideals `r(i)`, finitely solvable by F-injectivity, so
linear compactness of `R_R` gives a common solution; Baer's criterion finishes. -/

open MulOpposite

namespace DualLC

variable {A : Type u} [Ring A]

/-- **F-injectivity** of a ring with left IN and right duality: every hom from a left ideal to
`A` is right multiplication on each finitely generated subideal. -/
theorem exists_mul_of_finset (h106 : P_106.left A) (h91 : P_91.right A) (I : Ideal A)
    (g : I →ₗ[A] A) (s : Finset A) (hs : ↑s ⊆ (I : Set A)) :
    ∃ x : A, ∀ y ∈ Submodule.span A (s : Set A), ∀ hy : y ∈ I, g ⟨y, hy⟩ = y * x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun y hy hyI => ?_⟩
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hy
    subst hy
    rw [show (⟨0, hyI⟩ : I) = 0 from rfl, map_zero, zero_mul]
  | insert a s ha ih =>
    have haI : a ∈ I := hs (Finset.mem_insert_self a s)
    obtain ⟨x₁, hx₁⟩ := ih (fun z hz => hs (Finset.mem_insert_of_mem hz))
    -- principal case: `g a ∈ aA`, by right duality
    obtain ⟨x₂, hx₂⟩ : ∃ x₂ : A, g ⟨a, haI⟩ = a * x₂ := by
      have hB := h91 (Submodule.span Aᵐᵒᵖ {op a})
      have hmem : op (g ⟨a, haI⟩) ∈ Submodule.span Aᵐᵒᵖ {op a} := by
        rw [← SetLike.mem_coe, ← hB]
        intro y hy
        have hy0 : unop y * a = 0 := by
          have := hy (op a) (Submodule.mem_span_singleton_self _)
          simpa using congrArg unop this
        have : g (unop y • ⟨a, haI⟩) = 0 := by
          rw [show (unop y • ⟨a, haI⟩ : I) = 0 from Subtype.ext (by simpa using hy0), map_zero]
        rw [map_smul, smul_eq_mul] at this
        apply unop_injective
        simpa using this
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
      exact ⟨unop r, by simpa using (congrArg unop hr).symm⟩
    have hx₂' : ∀ y ∈ Submodule.span A {a}, ∀ hy : y ∈ I, g ⟨y, hy⟩ = y * x₂ := by
      intro y hy hyI
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [show (⟨c • a, hyI⟩ : I) = c • ⟨a, haI⟩ from rfl, map_smul, hx₂, smul_eq_mul,
        smul_eq_mul, mul_assoc]
    -- glue with Ikeda–Nakayama
    obtain ⟨b, c, hb, hc, hbc⟩ := (h106 (Submodule.span A (s : Set A)) (Submodule.span A {a})
      (x₁ - x₂)).mp fun y hy => by
        have hyI : y ∈ I := (Submodule.span_le.mpr hs) (by
          rw [Finset.coe_insert, Submodule.span_insert]; exact Submodule.mem_sup_right hy.1)
        rw [mul_sub, ← hx₁ y hy.1 hyI, ← hx₂' y hy.2 hyI, sub_self]
    refine ⟨x₁ - b, fun y hy hyI => ?_⟩
    rw [Finset.coe_insert, Submodule.span_insert] at hy
    obtain ⟨y₂, hy₂, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hy
    have hy₁I : y₁ ∈ I := (Submodule.span_le.mpr fun z hz => hs (Finset.mem_insert_of_mem hz)) hy₁
    have hy₂I : y₂ ∈ I := (Submodule.span_le.mpr (by simpa using haI)) hy₂
    have e1 : y₁ * (x₁ - b) = y₁ * x₁ := by rw [mul_sub, hb y₁ hy₁, sub_zero]
    have e2 : y₂ * (x₁ - b) = y₂ * x₂ := by
      have : x₁ - b = x₂ + c := by
        rw [sub_eq_iff_eq_add] at hbc ⊢; rw [hbc]; abel
      rw [this, mul_add, hc y₂ hy₂, add_zero]
    rw [show (⟨y₂ + y₁, hyI⟩ : I) = ⟨y₂, hy₂I⟩ + ⟨y₁, hy₁I⟩ from rfl, map_add,
      hx₁ y₁ hy₁ hy₁I, hx₂' y₂ hy₂ hy₂I, add_mul, e1, e2]

/-- **Core of T_100286**: left IN, right duality and right linear compactness give left
self-injectivity. -/
theorem P_80_left_of_P_106_left_of_P_91_right_of_P_170_right (h106 : P_106.left A)
    (h91 : P_91.right A) (hlc : P_170.right A) : P_80.left A := by
  classical
  change Module.Injective A A
  refine Module.Baer.injective fun I g => ?_
  choose c hc using fun i : I =>
    exists_mul_of_finset h106 h91 I g {(i : A)} (by simp)
  have hc' : ∀ i : I, g i = (i : A) * c i := fun i => by
    have hi : (i : A) ∈ Submodule.span A (({(i : A)} : Finset A) : Set A) := by
      rw [Finset.coe_singleton]; exact Submodule.mem_span_singleton_self _
    exact hc i (i : A) hi i.property
  let T : I → Ideal Aᵐᵒᵖ := fun i =>
    LinearMap.ker (LinearMap.toSpanSingleton Aᵐᵒᵖ Aᵐᵒᵖ (op (i : A)))
  have hmemT : ∀ i x, x ∈ T i ↔ (i : A) * unop x = 0 := fun i x => by
    simp only [T, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    constructor
    · intro h; simpa using congrArg unop h
    · intro h; apply unop_injective; simpa using h
  obtain ⟨m, hm⟩ := hlc I T (fun i => op (c i)) fun s => by
    obtain ⟨x, hx⟩ := exists_mul_of_finset h106 h91 I g (s.image Subtype.val) (by
      intro z hz
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact w.property)
    refine ⟨op x, fun i hi => ?_⟩
    rw [hmemT, unop_sub, unop_op, unop_op, mul_sub, ← hc',
      ← hx i (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))) i.property, sub_self]
  refine ⟨LinearMap.toSpanSingleton A A (unop m), fun x hx => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, hc' ⟨x, hx⟩]
  have := (hmemT ⟨x, hx⟩ _).1 (hm ⟨x, hx⟩)
  rw [unop_sub, unop_op, mul_sub, sub_eq_zero] at this
  exact this

end DualLC

variable {R : Type u} [Ring R]

/-- **Generalized T_100286** (the row in `T_100286/LOG.yaml`): left Ikeda–Nakayama, right dual and
right linearly compact ⟹ left self-injective. -/
@[dart_ring_theorem]
theorem T_100286 : P_106.left R ∧ P_91.right R ∧ P_170.right R → P_80.left R :=
  fun ⟨h106, hr, hlc⟩ => DualLC.P_80_left_of_P_106_left_of_P_91_right_of_P_170_right h106 hr hlc

/-- Dual on both sides and right linearly compact ⟹ left self-injective (via `T_201`). -/
theorem T_100286_dual : P_91.left R ∧ P_91.right R ∧ P_170.right R → P_80.left R :=
  fun ⟨hl, hr, hlc⟩ => T_100286 ⟨T_201.core hl hr, hr, hlc⟩

/-- The mirror of `T_100286_dual`: dual on both sides and left linearly compact ⟹ right
self-injective. -/
theorem T_100286_mirror : P_91.left R ∧ P_91.right R ∧ P_170.left R → P_80.right R :=
  fun ⟨hl, hr, hlc⟩ => T_100286_dual (R := Rᵐᵒᵖ) ⟨hr, RingProperty.right_op_of_left R hl,
    RingProperty.right_op_of_left R hlc⟩

/-- **T_100286** as stated (Xue, Thm 5.4 (5) ⟹ (4)). -/
theorem T_100286_both :
    (P_170.left R ∧ P_170.right R) ∧ (P_91.left R ∧ P_91.right R) → P_80.left R ∧ P_80.right R :=
  fun ⟨⟨hlcl, hlcr⟩, hl, hr⟩ => ⟨T_100286_dual ⟨hl, hr, hlcr⟩, T_100286_mirror ⟨hl, hr, hlcl⟩⟩

end DartLean
