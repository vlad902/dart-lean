module

public import DartLean.Slop.QuasiFrobenius.CogeneratorSemilocal
public import DartLean.Slop.Completion.LinearCompactSemiperfect
public import DartLean.Slop.RingProperties.P_170.Def

/-! # A linearly compact cogenerator is a cogenerator on both sides (Onodera)

Lam, *Lectures on Modules and Rings*, Theorem (19.69), `⟸` half, left-handed: if `_R R` is a
linearly compact cogenerator then `R_R` is a cogenerator too.

* `exists_mul_eq_of_P_102_left` — the finite step of Lam (19.66') with `U = M = R`: if `_R R` is
  a cogenerator, every right-linear `g : N → R` on a right ideal `N` agrees with a left
  multiplication on each finite subset of `N` (otherwise the vector `(g fᵢ)ᵢ` lies outside the
  image `V` of `x ↦ (x fᵢ)ᵢ`, and a map `Rⁿ ⧸ V → R` separating it gives `Σ fᵢ aᵢ = 0` but
  `Σ g(fᵢ) aᵢ ≠ 0`).
* `P_80_right_of_P_102_left_of_P_170_left` — left cogenerator `∧` left linearly compact `⟹`
  right self-injective (glue the finite solutions with linear compactness; Baer).
* `P_102_right_of_P_102_left_of_P_170_left` — Onodera: add Faith–Walker (semilocal left
  cogenerator `⟹` left self-injective), Nicholson–Yousif (left simple-injective, left Kasch,
  semilocal `⟹` right Kasch) and Kato (right self-injective + right Kasch `⟹` right cogenerator).
-/

@[expose] public section

universe u

namespace DartLean

namespace LinearCompactCogenerator

open MulOpposite

variable {R : Type u} [Ring R]

/-- **Finite step of Lam (19.66'), `U = M = R`**: over a left cogenerator ring, a right-linear map
`g` on a right ideal `I` (an ideal of `Rᵐᵒᵖ`) is a left multiplication on every finite subset. -/
theorem exists_mul_eq_of_P_102_left (hcog : P_102.{u}.left R) (I : Ideal Rᵐᵒᵖ)
    (g : I →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (s : Finset I) :
    ∃ x : R, ∀ i ∈ s, x * unop (i : Rᵐᵒᵖ) = unop (g i) := by
  classical
  let L : R →ₗ[R] (s → R) :=
    LinearMap.pi (fun i => LinearMap.toSpanSingleton R R (unop ((i : I) : Rᵐᵒᵖ)))
  let v : s → R := fun i => unop (g i)
  by_contra hne
  have hv : v ∉ LinearMap.range L := by
    rintro ⟨x, hx⟩
    exact hne ⟨x, fun i hi => congrFun hx ⟨i, hi⟩⟩
  have hmk : (LinearMap.range L).mkQ v ≠ 0 := by
    rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨φ, hφ⟩ := hcog _ _ hmk
  let h : (s → R) →ₗ[R] R := φ ∘ₗ (LinearMap.range L).mkQ
  have hL : h (L 1) = 0 := by
    simp only [h, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self L 1), map_zero]
  let a : s → R := fun i => h (fun j => if i = j then 1 else 0)
  have hsum : ∀ y : s → R, h y = ∑ i, y i * a i := fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ h y]; rfl
  have h0 : ∑ i : s, unop ((i : I) : Rᵐᵒᵖ) * a i = 0 := by
    rw [← hL, hsum]
    simp [L, LinearMap.toSpanSingleton_apply]
  have hz : (∑ i : s, op (a i) • (i : I)) = 0 := by
    apply Subtype.ext
    apply unop_injective
    simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, Submodule.coe_zero, Finset.unop_sum,
      unop_mul, unop_op, unop_zero]
    exact h0
  have hgv : h v = 0 := by
    rw [hsum]
    have := congrArg unop (congrArg g hz)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, Finset.unop_sum, unop_mul, unop_op,
      unop_zero] at this
    exact this
  exact hφ hgv

/-- **Lam (19.66'), `U = M = R`**: a left cogenerator ring whose `_R R` is linearly compact is
right self-injective. -/
theorem P_80_right_of_P_102_left_of_P_170_left (hcog : P_102.{u}.left R) (hlc : P_170.left R) :
    P_80.right R := by
  classical
  change Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ
  refine Module.Baer.injective fun I g => ?_
  choose c hc using fun i : I => exists_mul_eq_of_P_102_left hcog I g {i}
  let T : I → Ideal R := fun i => LinearMap.ker (LinearMap.toSpanSingleton R R (unop (i : Rᵐᵒᵖ)))
  have hmemT : ∀ i x, x ∈ T i ↔ x * unop (i : Rᵐᵒᵖ) = 0 := fun i x => by
    simp [T, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hc' : ∀ i : I, c i * unop (i : Rᵐᵒᵖ) = unop (g i) := fun i => hc i i (Finset.mem_singleton_self i)
  obtain ⟨m, hm⟩ := hlc I T c fun s => by
    obtain ⟨x, hx⟩ := exists_mul_eq_of_P_102_left hcog I g s
    exact ⟨x, fun i hi => by rw [hmemT, sub_mul, hx i hi, hc', sub_self]⟩
  have key : ∀ i : I, m * unop (i : Rᵐᵒᵖ) = unop (g i) := fun i => by
    have := (hmemT i _).1 (hm i)
    rw [sub_mul, sub_eq_zero, hc'] at this
    exact this
  refine ⟨LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op m), fun x hx => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
  apply unop_injective
  rw [unop_mul, unop_op]
  exact key ⟨x, hx⟩

/-- **Onodera (Lam, LMR (19.69) `⟸`), left-handed**: if `_R R` is a linearly compact cogenerator,
then `R_R` is a cogenerator as well. -/
theorem P_102_right_of_P_102_left_of_P_170_left (hcog : P_102.{u}.left R) (hlc : P_170.left R) :
    P_102.{u}.right R := by
  have h24 : P_24 R := p24_of_isLinearlyCompact hlc
  have h80l : P_80.left R := CogenSemilocal.injective_of_p102_of_p24 hcog h24
  have h81r : P_81.right R :=
    MinInjKasch.P_81_right_of_P_107_left (P_107_left_of_P_80_left h80l) (p81_left_of_p102 hcog) h24
  exact p102_left_of_injective_of_p81 (R := Rᵐᵒᵖ)
    (P_80_right_of_P_102_left_of_P_170_left hcog hlc) h81r

end LinearCompactCogenerator

end DartLean
