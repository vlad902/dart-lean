module

public import DartLean.Slop.RingTheorems.T_75
public import DartLean.Slop.Distributive.NoetherianSerial
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_176.Def

@[expose] public section

universe u

namespace DartLean

/-! # Left serial ∧ right ACCP ⟹ right semi-Noetherian (T_100827 engine)

* `SerialRightACCP.exists_maximal_of_not_le_jacobson_smul`: over a ring `A` with `A ⧸ J(A)`
  semisimple, a left ideal `N` with `N ≠ J(A) N` has a maximal subideal (`N ⧸ J N` is a nonzero
  semisimple module).
* `SerialRightACCP.eq_zero_of_forall_eq_mul_jacobson`: the chain ACCP vanishing argument with "non-unit" replaced
  by "radical" and no locality: under right ACCP, a set `S` in which every nonzero `a` is `b c`
  with `b ∈ S`, `c ∈ J(R)` is `⊆ {0}`.
* `SerialRightACCP.eq_bot_of_le_jacobson_smul`: in a left serial ring with right ACCP, no nonzero
  right ideal `I` has `I = I J`.
-/

namespace SerialRightACCP

open MulOpposite NoethSerial

/-- **A left ideal not equal to `J N` has a maximal subideal** when `A ⧸ J(A)` is semisimple. -/
theorem exists_maximal_of_not_le_jacobson_smul {A : Type*} [Ring A]
    [IsSemisimpleRing (A ⧸ Ring.jacobson A)] (N : Ideal A) (h : ¬ N ≤ Ring.jacobson A • N) :
    ∃ M : Ideal A, M ≤ N ∧ M ≠ N ∧ ∀ M' : Ideal A, M ≤ M' → M' ≤ N → M' = M ∨ M' = N := by
  let L : Submodule A N := Ring.jacobson A • ⊤
  have hL : L ≠ ⊤ := by
    intro hL
    apply h
    have := congrArg (Submodule.map N.subtype) hL
    rw [Submodule.map_smul'', Submodule.map_subtype_top] at this
    exact this.ge
  have : Nontrivial (N ⧸ L) := Submodule.Quotient.nontrivial_iff.mpr hL
  have hT : Module.IsTorsionBySet A (N ⧸ L) (Ring.jacobson A) := by
    rintro x ⟨a, ha⟩
    induction x using Submodule.Quotient.induction_on with
    | H n =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
  let _ := hT.module
  have : IsSemisimpleModule A (N ⧸ L) := hT.isSemisimpleModule_iff.mp inferInstance
  obtain ⟨C, hC, -⟩ := (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule A (N ⧸ L))).resolve_left
    bot_ne_top
  have : IsSimpleModule A ((N ⧸ L) ⧸ C) := isSimpleModule_iff_isCoatom.mpr hC
  let g : N →ₗ[A] (N ⧸ L) ⧸ C := C.mkQ ∘ₗ L.mkQ
  have hg : Function.Surjective g := (Submodule.mkQ_surjective C).comp (Submodule.mkQ_surjective L)
  have hco : IsCoatom (LinearMap.ker g) := LinearMap.isCoatom_ker_of_surjective hg
  refine ⟨Submodule.map N.subtype (LinearMap.ker g), Submodule.map_subtype_le _ _, ?_, ?_⟩
  · intro heq
    apply hco.1
    apply Submodule.map_injective_of_injective N.injective_subtype
    rw [heq, Submodule.map_subtype_top]
  · intro M' h1 h2
    have hle : LinearMap.ker g ≤ Submodule.comap N.subtype M' :=
      Submodule.map_le_iff_le_comap.mp h1
    have hback : Submodule.map N.subtype (Submodule.comap N.subtype M') = M' := by
      rw [Submodule.map_comap_subtype]; exact inf_eq_right.mpr h2
    rcases hle.eq_or_lt with heq | hlt
    · left; rw [heq, hback]
    · right; rw [← hback, hco.2 _ hlt, Submodule.map_subtype_top]

variable {R : Type u} [Ring R]

/-- **(K), radical form**: under right ACCP, a set `S` in which every nonzero element is `b c`
with `b ∈ S` and `c ∈ J(R)` contains no nonzero element.  (Take `a R` maximal; then `b = a r`,
`b = b (c r)` and `1 - c r` is a unit.) -/
theorem eq_zero_of_forall_eq_mul_jacobson (hacc : P_88.right R) {S : Set R}
    (hS : ∀ a ∈ S, a ≠ 0 → ∃ b ∈ S, ∃ c ∈ Ring.jacobson R, a = b * c) {a : R} (ha : a ∈ S) :
    a = 0 := by
  by_contra ha0
  have : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := hacc
  obtain ⟨M, ⟨a', ha'S, ha'0, hM⟩, hmax⟩ :=
    (wellFounded_gt (α := {I : Ideal Rᵐᵒᵖ // I.IsPrincipal})).has_min
      {P | ∃ a ∈ S, a ≠ 0 ∧ P.val = Ideal.span {op a}}
      ⟨⟨Ideal.span {op a}, ⟨op a, rfl⟩⟩, a, ha, ha0, rfl⟩
  obtain ⟨b, hbS, c, hc, hab⟩ := hS a' ha'S ha'0
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact ha'0 (by rw [hab, zero_mul])
  let N : {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := ⟨Ideal.span {op b}, ⟨op b, rfl⟩⟩
  have hle : M ≤ N := by
    change M.val ≤ Ideal.span {op b}
    rw [hM, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨op c, by rw [hab, op_mul]⟩
  have hNM : N ≤ M := by
    by_contra h
    exact hmax N ⟨b, hbS, hb0, rfl⟩ (lt_of_le_not_ge hle h)
  have hbM : op b ∈ Ideal.span {op a'} := hM ▸ hNM (Ideal.mem_span_singleton_self (op b))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hbM
  have hbr : b = a' * r.unop := by simpa using congrArg unop hr.symm
  have hcr : c * r.unop ∈ Ring.jacobson R := Ideal.mul_mem_right _ _ hc
  have hu : IsUnit (1 - c * r.unop) := by
    have h := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hcr (-1)
    simpa [sub_eq_add_neg] using h
  have hb : b * (1 - c * r.unop) = 0 := by
    have : b = b * (c * r.unop) := by
      conv_lhs => rw [hbr, hab]
      rw [mul_assoc]
    rw [mul_sub, mul_one, ← this, sub_self]
  exact hb0 ((hu.mul_left_eq_zero).mp hb)

section Serial

variable {κ : Type*} [Fintype κ] {e : κ → R}

/-- The elements `b c` with `b ∈ I eₗ` (for some `l`), `c ∈ eₗ J eₖ`. -/
def V (I : Ideal Rᵐᵒᵖ) (e : κ → R) (k : κ) : Set R :=
  {y | ∃ b c : R, ∃ l : κ, op b ∈ I ∧ c ∈ Ring.jacobson R ∧ c * e k = c ∧ e l * c = c ∧
    b * e l = b ∧ y = b * c}

omit [Fintype κ] in
theorem zero_mem_V (I : Ideal Rᵐᵒᵖ) (k : κ) : (0 : R) ∈ V I e k :=
  ⟨0, 0, k, by simp, zero_mem _, by simp, by simp, by simp, by simp⟩

/-- `V I e k` is closed under addition because `R eₖ` is uniserial. -/
theorem add_mem_V (he : CompleteOrthogonalIdempotents e) (hcu : ∀ k, CU (e k))
    (I : Ideal Rᵐᵒᵖ) (k : κ) {y₁ y₂ : R} (h₁ : y₁ ∈ V I e k) (h₂ : y₂ ∈ V I e k) :
    y₁ + y₂ ∈ V I e k := by
  obtain ⟨b₁, c₁, l₁, hb₁, hc₁, hc₁k, hc₁l, hb₁l, rfl⟩ := h₁
  obtain ⟨b₂, c₂, l₂, hb₂, hc₂, hc₂k, hc₂l, hb₂l, rfl⟩ := h₂
  rcases hcu k c₁ c₂ hc₁k hc₂k with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine ⟨b₁ * r * e l₂ + b₂, c₂, l₂, ?_, hc₂, hc₂k, hc₂l, ?_, ?_⟩
    · rw [show op (b₁ * r * e l₂ + b₂) = op (r * e l₂) * op b₁ + op b₂ by simp [mul_assoc]]
      exact I.add_mem (I.mul_mem_left _ hb₁) hb₂
    · rw [add_mul, hb₂l, mul_assoc (b₁ * r), (he.idem l₂).eq]
    · rw [add_mul, mul_assoc (b₁ * r), hc₂l, mul_assoc, ← hr]
  · refine ⟨b₂ * r * e l₁ + b₁, c₁, l₁, ?_, hc₁, hc₁k, hc₁l, ?_, ?_⟩
    · rw [show op (b₂ * r * e l₁ + b₁) = op (r * e l₁) * op b₂ + op b₁ by simp [mul_assoc]]
      exact I.add_mem (I.mul_mem_left _ hb₂) hb₁
    · rw [add_mul, hb₁l, mul_assoc (b₂ * r), (he.idem l₁).eq]
    · rw [add_mul, mul_assoc (b₂ * r), hc₁l, mul_assoc, ← hr, add_comm]

theorem sum_mem_V (he : CompleteOrthogonalIdempotents e) (hcu : ∀ k, CU (e k))
    (I : Ideal Rᵐᵒᵖ) (k : κ) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, f i ∈ V I e k) : ∑ i ∈ s, f i ∈ V I e k :=
  Finset.sum_induction f (· ∈ V I e k) (fun _ _ h₁ h₂ => add_mem_V he hcu I k h₁ h₂)
    (zero_mem_V I k) hf

/-- Every `x ∈ J(Rᵐᵒᵖ) • I` (i.e. `x ∈ I J` in `R`) satisfies `x eₖ ∈ V I e k`. -/
theorem mul_mem_V_of_mem_smul (he : CompleteOrthogonalIdempotents e) (hcu : ∀ k, CU (e k))
    (I : Ideal Rᵐᵒᵖ) (k : κ) {x : Rᵐᵒᵖ} (hx : x ∈ Ring.jacobson Rᵐᵒᵖ • I) :
    x.unop * e k ∈ V I e k := by
  refine Submodule.smul_induction_on (p := fun x => x.unop * e k ∈ V I e k) hx ?_ ?_
  · intro m hm n hn
    have hmJ : m.unop ∈ Ring.jacobson R := by
      have := (TauCeti.Ring.mem_jacobson_mulOpposite_iff (X := m)).mp hm
      simpa using this
    have hsum : (m • n).unop * e k = ∑ l, (n.unop * e l) * (e l * m.unop * e k) := by
      have h1 : (m • n).unop = n.unop * m.unop := by simp [smul_eq_mul]
      calc (m • n).unop * e k = n.unop * (∑ l, e l) * (m.unop * e k) := by
              rw [he.complete, mul_one, h1, mul_assoc]
        _ = _ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [show n.unop * e l * (e l * m.unop * e k) = n.unop * (e l * e l) * (m.unop * e k) by
            simp only [mul_assoc], (he.idem l).eq]
    rw [hsum]
    refine sum_mem_V he hcu I k _ _ fun l _ => ?_
    refine ⟨n.unop * e l, e l * m.unop * e k, l, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [show op (n.unop * e l) = op (e l) * n by simp]
      exact I.mul_mem_left _ hn
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hmJ)
    · rw [mul_assoc, (he.idem k).eq]
    · rw [← mul_assoc, ← mul_assoc, (he.idem l).eq]
    · rw [mul_assoc, (he.idem l).eq]
  · intro x y hx hy
    rw [unop_add, add_mul]
    exact add_mem_V he hcu I k hx hy

end Serial

/-- **In a left serial ring with right ACCP, no nonzero right ideal `I` has `I = I J`.**  With
`1 = ∑ eₖ` and every `R eₖ` uniserial, every nonzero `a ∈ I eₖ` is `b c` with `b ∈ I eₗ` and
`c ∈ J` (`mul_mem_V_of_mem_smul`); radical (K) kills all of them. -/
theorem eq_bot_of_le_jacobson_smul (h77 : P_77.left R) (h88 : P_88.right R) (I : Ideal Rᵐᵒᵖ)
    (hI : I ≤ Ring.jacobson Rᵐᵒᵖ • I) : I = ⊥ := by
  obtain ⟨κ, _, e, he, hcu⟩ := exists_family_left h77
  let S : Set R := {a | op a ∈ I ∧ ∃ k, a * e k = a}
  have hS : ∀ a ∈ S, a ≠ 0 → ∃ b ∈ S, ∃ c ∈ Ring.jacobson R, a = b * c := by
    rintro a ⟨haI, k, hak⟩ -
    obtain ⟨b, c, l, hbI, hcJ, -, -, hbl, hy⟩ := mul_mem_V_of_mem_smul he hcu I k (hI haI)
    exact ⟨b, ⟨hbI, l, hbl⟩, c, hcJ, by simpa [hak] using hy⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx1 : x.unop = ∑ k, x.unop * e k := by rw [← Finset.mul_sum, he.complete, mul_one]
  have : x.unop = 0 := by
    rw [hx1]
    refine Finset.sum_eq_zero fun k _ => eq_zero_of_forall_eq_mul_jacobson h88 hS ⟨?_, k, ?_⟩
    · rw [show op (x.unop * e k) = op (e k) * x by simp]
      exact I.mul_mem_left _ hx
    · rw [mul_assoc, (he.idem k).eq]
  simpa using congrArg op this

/-- **T_100827 core**: left serial ∧ right ACCP ⟹ right semi-Noetherian. -/
theorem P_176_right_of_P_77_left_of_P_88_right (h77 : P_77.left R) (h88 : P_88.right R) :
    P_176.right R := by
  have h25 : P_25 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_25).mp (T_75_of_left h77)
  have : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h25.1
  intro N hN
  by_cases h : N ≤ Ring.jacobson Rᵐᵒᵖ • N
  · exact absurd (eq_bot_of_le_jacobson_smul h77 h88 N h) hN
  · exact exists_maximal_of_not_le_jacobson_smul N h

end SerialRightACCP

end DartLean
