module

public import DartLean.Slop.Idealization.NilKernelTransfer
public import DartLean.Slop.Rings.R_167.Properties
public import DartLean.Slop.Rings.R_169.Structure
public import Mathlib.Analysis.Normed.Field.Lemmas

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

open R_169

/-! # `RING_000169` is not J-0 (`PROP_000142`)

A non-nilpotent `f ∈ R_169` has `F f ≠ 0` (`ker F = ℚγ` is nil).  Let `N` exceed the indices of
the variables of `F f` and let `q = ker(κ_S ∘ F)`, where `κ_S` kills `xᵢ, yᵢ` for `i ≥ N`; then
`f ∉ q`, and `q` contains the strictly increasing chain of primes `ker(κ_{Sₖ} ∘ F)`
(`Sₖ = {xᵢ, yᵢ : N ≤ i < N + k}`, strict by `b_{N+k}`), so `R_q` is not Noetherian
(`not_isNoetherianRing_atPrime_of_strictMono`), hence not regular.  This replaces DART's route
through `R_q ≅ D_{q'}`. -/

open Classical in
/-- `κ_s : D → D` kills the variables in `s`. -/
noncomputable def killSet (s : Set VarD169) : D_169 →+* D_169 :=
  (aeval fun v => if v ∈ s then 0 else X v : D_169 →ₐ[ℚ] D_169).toRingHom

open Classical in
theorem killSet_X (s : Set VarD169) (v : VarD169) :
    killSet s (X v) = if v ∈ s then 0 else X v := by
  simp [killSet]

theorem killSet_comp {s t : Set VarD169} (h : s ⊆ t) :
    (killSet t).comp (killSet s) = killSet t := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [killSet]
  · simp only [RingHom.comp_apply, killSet_X]
    by_cases hi : i ∈ s
    · simp [hi, h hi]
    · simp [hi, killSet_X]

theorem killSet_eq_self {s : Set VarD169} {f : D_169} (h : ∀ i ∈ f.vars, i ∉ s) :
    killSet s f = f := by
  have := MvPolynomial.hom_congr_vars (f₁ := killSet s) (f₂ := RingHom.id _) (p₁ := f) (p₂ := f)
    (by ext r; simp [killSet]) (fun i hi _ => by simp [killSet_X, h i hi]) rfl
  simpa using this

/-- The prime `ker(κ_s ∘ F)` of `R_169`. -/
noncomputable def Pr (s : Set VarD169) : Ideal R_169 := RingHom.ker ((killSet s).comp F)

instance (s : Set VarD169) : (Pr s).IsPrime := RingHom.ker_isPrime _

theorem Pr_mono {s t : Set VarD169} (h : s ⊆ t) : Pr s ≤ Pr t := fun f hf => by
  simp only [Pr, RingHom.mem_ker, RingHom.comp_apply] at hf ⊢
  rw [← killSet_comp h, RingHom.comp_apply, hf, map_zero]

theorem b_mem_Pr {s : Set VarD169} {i : ℕ} (hi : VarD169.x i ∈ s) : π_169 (X (.b i)) ∈ Pr s := by
  simp [Pr, RingHom.mem_ker, killSet_X, hi]

theorem b_notMem_Pr {s : Set VarD169} {i : ℕ} (hi : VarD169.x i ∉ s) :
    π_169 (X (.b i)) ∉ Pr s := by
  simp [Pr, RingHom.mem_ker, killSet_X, hi]

/-- The index of a variable of `D` (`u ↦ 0`). -/
def idx : VarD169 → ℕ
  | .x i => i
  | .y i => i
  | .u => 0

/-- **Every `f` with `F f ≠ 0` avoids a singular prime.** -/
theorem exists_singular_avoiding {f : R_169} (hf : F f ≠ 0) :
    ∃ q : PrimeSpectrum R_169, f ∉ q.asIdeal ∧ q ∉ regularLocus R_169 := by
  set N : ℕ := (F f).vars.sup idx + 1 with hN
  have hvars : ∀ v ∈ (F f).vars, idx v < N := fun v hv => by
    have := Finset.le_sup (f := idx) hv
    omega
  let S : Set VarD169 := {v | v ≠ .u ∧ N ≤ idx v}
  let Sk : ℕ → Set VarD169 := fun k => {v | v ≠ .u ∧ N ≤ idx v ∧ idx v < N + k}
  let q : PrimeSpectrum R_169 := ⟨Pr S, inferInstance⟩
  refine ⟨q, ?_, fun hreg => ?_⟩
  · change f ∉ RingHom.ker _
    rw [RingHom.mem_ker, RingHom.comp_apply, killSet_eq_self fun v hv hvS => by
      have := hvars v hv; have := hvS.2; omega]
    exact hf
  · have hreg' : IsRegularLocalRing (Localization.AtPrime q.asIdeal) := hreg
    refine not_isNoetherianRing_atPrime_of_strictMono q.asIdeal (fun k => Pr (Sk k))
      (fun _ => inferInstance) (fun k => Pr_mono fun v hv => ⟨hv.1, hv.2.1⟩)
      (strictMono_nat_of_lt_succ fun k => ?_) hreg'.toIsNoetherian
    refine lt_of_le_of_ne (Pr_mono fun v hv => ⟨hv.1, hv.2.1, by have := hv.2.2; omega⟩) fun h => ?_
    have h1 : π_169 (X (.b (N + k))) ∈ Pr (Sk (k + 1)) :=
      b_mem_Pr ⟨by simp, by simp [idx], by simp [idx]⟩
    rw [← h] at h1
    exact b_notMem_Pr (by simp [Sk, idx]) h1

end R_169

/-- **`RING_000169` is not J-0** (`PROP_000142`): every basic open `D(f) ≠ ∅` contains a prime
`q` with `R_q` not Noetherian (`R_169.exists_singular_avoiding`). -/
@[dart_ring_property]
theorem not_P_142_R_169 : ¬ P_142 R_169 :=
  NilKernel.not_P_142_of_forall_not_isNilpotent R_169 fun _ hf =>
    R_169.exists_singular_avoiding (R_169.F_ne_zero_of_not_isNilpotent hf)

end DartLean
