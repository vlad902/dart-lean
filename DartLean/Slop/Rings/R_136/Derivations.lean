module

public import DartLean.Slop.Rings.R_136.Noetherian
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

open Filter Topology

namespace DartLean

namespace R_136

attribute [local instance 2000] Ring.toIntAlgebra

/-! # The partial derivatives `∂/∂zᵢ` as derivations of `O_n`

`pdFun i F z = DF(z)(eᵢ)`; for `F` analytic at `0` this is again analytic at `0`
(`AnalyticAt.fderiv`), it only depends on the germ of `F` (`Filter.EventuallyEq.fderiv`), and the
sum and product rules hold near `0` because `F` is differentiable on a neighbourhood of `0`.
`partialDeriv i : Derivation ℤ O_n O_n` kills the constants and satisfies
`∂ᵢ (coord j) = δᵢⱼ` — exactly the input of Matsumura's Theorem 100
(`DartLean.hasWeakJacobianCondition_of_derivations`). -/

variable {n : ℕ}

/-- `z ↦ DF(z)(eᵢ)`. -/
noncomputable def pdFun (i : Fin n) (F : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  fun z ↦ fderiv ℂ F z (Pi.single i 1)

theorem analyticAt_pdFun (i : Fin n) {F : (Fin n → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) :
    AnalyticAt ℂ (pdFun i F) 0 :=
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Fin n → ℂ)).analyticAt _).comp hF.fderiv

/-- The germ of `∂F/∂zᵢ`, computed on a chosen representative. -/
noncomputable def pdGerm (i : Fin n) (x : holomorphicGerms n) : holomorphicGerms n :=
  mk (pdFun i (rep x)) (analyticAt_pdFun i (analyticAt_rep x))

theorem pdGerm_mk (i : Fin n) {F : (Fin n → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) :
    pdGerm i (mk F hF) = mk (pdFun i F) (analyticAt_pdFun i hF) := by
  rw [pdGerm, mk_eq_mk_iff]
  filter_upwards [(rep_mk_eventuallyEq hF).fderiv (𝕜 := ℂ)] with z hz
  simp only [pdFun, hz]

/-- Near `0`, an analytic `F` is differentiable. -/
theorem eventually_differentiableAt {F : (Fin n → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) :
    ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), DifferentiableAt ℂ F z :=
  hF.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt

theorem pdGerm_add (i : Fin n) (x y : holomorphicGerms n) :
    pdGerm i (x + y) = pdGerm i x + pdGerm i y := by
  obtain ⟨F, hF, rfl⟩ := exists_rep x
  obtain ⟨G, hG, rfl⟩ := exists_rep y
  rw [mk_add, pdGerm_mk, pdGerm_mk, pdGerm_mk, mk_add, mk_eq_mk_iff]
  filter_upwards [eventually_differentiableAt hF, eventually_differentiableAt hG] with z hFz hGz
  simp only [pdFun, Pi.add_apply]
  rw [show (F + G) = fun w ↦ F w + G w from rfl, fderiv_fun_add hFz hGz]
  rfl

theorem pdGerm_mul (i : Fin n) (x y : holomorphicGerms n) :
    pdGerm i (x * y) = x * pdGerm i y + y * pdGerm i x := by
  obtain ⟨F, hF, rfl⟩ := exists_rep x
  obtain ⟨G, hG, rfl⟩ := exists_rep y
  rw [mk_mul, pdGerm_mk, pdGerm_mk, pdGerm_mk, mk_mul, mk_mul, mk_add, mk_eq_mk_iff]
  filter_upwards [eventually_differentiableAt hF, eventually_differentiableAt hG] with z hFz hGz
  simp only [pdFun, Pi.add_apply, Pi.mul_apply]
  rw [show (F * G) = fun w ↦ F w * G w from rfl, fderiv_fun_mul hFz hGz]
  simp

/-- **The partial derivative `∂/∂zᵢ` as a derivation of `O_n`.** -/
noncomputable def partialDeriv (i : Fin n) : Derivation ℤ (holomorphicGerms n) (holomorphicGerms n) :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      { toFun := pdGerm i
        map_zero' := by
          rw [zero_eq_mk, pdGerm_mk, ← zero_eq_mk, mk_eq_zero_iff]
          exact Eventually.of_forall fun z ↦ by simp [pdFun]
        map_add' := pdGerm_add i })
    (fun a b ↦ pdGerm_mul i a b)

theorem partialDeriv_apply (i : Fin n) (x : holomorphicGerms n) :
    partialDeriv i x = pdGerm i x := rfl

theorem partialDeriv_const (i : Fin n) (c : ℂ) : partialDeriv i (const n c) = 0 := by
  rw [partialDeriv_apply, const_apply, pdGerm_mk, mk_eq_zero_iff]
  exact Eventually.of_forall fun z ↦ by simp [pdFun]

theorem partialDeriv_coord (i j : Fin n) :
    partialDeriv i (coord j) = if i = j then 1 else 0 := by
  rw [partialDeriv_apply, coord, pdGerm_mk]
  have hd : ∀ z : Fin n → ℂ, fderiv ℂ (fun z : Fin n → ℂ ↦ z j) z =
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j := fun z ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).fderiv
  split_ifs with h
  · subst h
    rw [one_eq_mk, mk_eq_mk_iff]
    exact Eventually.of_forall fun z ↦ by simp [pdFun, hd]
  · rw [mk_eq_zero_iff]
    exact Eventually.of_forall fun z ↦ by simp [pdFun, hd, Ne.symm h]

end R_136

end DartLean
