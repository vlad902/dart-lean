module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import DartLean.Slop.Rings.R_210.AtomicClosureLift
public import DartLean.Slop.Rings.R_210.Def
public import Mathlib.Data.Sym.Sym2.Init

@[expose] public section

namespace DartLean

universe u

/-! # Strictly increasing chains of primes in `RING_000210`

The common engine of `¬ catenary` (`P_131`) and `¬ J-0` (`P_142`) for `A = 𝒜^∞(T) = R_210`.

Let `κ` be a field, `B = κ[B₀, B₁, …]`, `𝔪₀ = (B₀, B₁, …)` and `E = B_{𝔪₀}`.  Given a stage `𝒜ⁿ(T)`, a hom
`χ : 𝒜ⁿ(T) → κ` and a nonzero non-unit `r ∈ 𝒜ⁿ(T)`, extend `𝒜ⁿ(T) → κ → E` to `𝒜ⁿ⁺¹(T)` by
`X_{r^{k+2}} ↦ 1 + B_k` (a unit of `E`) and `X_s ↦ 1` otherwise, then to `A` by `X_s ↦ 1`
(`Roitman.closureLift`); call it `g : A → E`.  With `τₖ : B → B` killing `B₀, …, B_{k-1}` and
`ε : E → κ` evaluation at `0`,

```
Qₖ = ker (τₖ ∘ g) ⊊ Qₖ₊₁ ⊊ ⋯ ⊊ P = ker (ε ∘ g),
```

witnessed by `xₖ = X_{r^{k+2}} − 1 ↦ Bₖ`.  And `P` avoids every `f ∈ 𝒜ⁿ(T)` with `χ f ≠ 0`. -/

namespace R_210

open MvPolynomial

section Poly

variable (κ : Type u) [Field κ]

/-- Evaluation at `0` on `κ[B₀, B₁, …]`. -/
noncomputable def ev0 : MvPolynomial ℕ κ →+* κ := eval fun _ ↦ 0

/-- `𝔪₀ = (B₀, B₁, …)`. -/
noncomputable abbrev P0 : Ideal (MvPolynomial ℕ κ) := RingHom.ker (ev0 κ)

instance P0_isPrime : (P0 κ).IsPrime := RingHom.ker_isPrime (ev0 κ)

/-- `E = κ[B₀, B₁, …]_{𝔪₀}`. -/
noncomputable abbrev Eloc : Type u := Localization.AtPrime (P0 κ)

instance : IsDomain (Eloc κ) :=
  IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors (P0 κ))

theorem algebraMap_injective :
    Function.Injective (algebraMap (MvPolynomial ℕ κ) (Eloc κ)) :=
  IsLocalization.injective (Eloc κ) (Ideal.primeCompl_le_nonZeroDivisors (P0 κ))

/-- `τₖ` kills `B₀, …, B_{k-1}`. -/
noncomputable def trunc (k : ℕ) : MvPolynomial ℕ κ →+* MvPolynomial ℕ κ :=
  eval₂Hom C fun i ↦ if i < k then 0 else X i

@[simp] theorem trunc_C (k : ℕ) (c : κ) : trunc κ k (C c) = C c := by simp [trunc]

@[simp] theorem trunc_X (k i : ℕ) : trunc κ k (X i) = if i < k then 0 else X i := by
  simp [trunc]

theorem ev0_comp_trunc (k : ℕ) : (ev0 κ).comp (trunc κ k) = ev0 κ := by
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
  · simp [ev0]
  · simp only [RingHom.comp_apply, trunc_X]
    split_ifs <;> simp [ev0]

theorem trunc_succ_comp (k : ℕ) : (trunc κ (k + 1)).comp (trunc κ k) = trunc κ (k + 1) := by
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
  · simp
  · simp only [RingHom.comp_apply, trunc_X]
    by_cases h : i < k
    · simp [h, show i < k + 1 by omega]
    · simp [h]

theorem P0_eq_comap (k : ℕ) : P0 κ = (P0 κ).comap (trunc κ k) := by
  ext p
  simp only [Ideal.mem_comap, RingHom.mem_ker]
  rw [← RingHom.comp_apply, ev0_comp_trunc]

/-- `τₖ` on the localization `E`. -/
noncomputable def truncE (k : ℕ) : Eloc κ →+* Eloc κ :=
  Localization.localRingHom (P0 κ) (P0 κ) (trunc κ k) (P0_eq_comap κ k)

theorem truncE_algebraMap (k : ℕ) (p : MvPolynomial ℕ κ) :
    truncE κ k (algebraMap _ _ p) = algebraMap _ _ (trunc κ k p) :=
  Localization.localRingHom_to_map _ _ _ _ p

theorem truncE_succ_comp (k : ℕ) : (truncE κ (k + 1)).comp (truncE κ k) = truncE κ (k + 1) := by
  refine IsLocalization.ringHom_ext (P0 κ).primeCompl (RingHom.ext fun p ↦ ?_)
  simp only [RingHom.comp_apply, truncE_algebraMap]
  rw [← RingHom.comp_apply (trunc κ (k + 1)), trunc_succ_comp]

theorem isUnit_ev0_of_primeCompl (y : (P0 κ).primeCompl) : IsUnit (ev0 κ y) := by
  refine isUnit_iff_ne_zero.mpr fun h ↦ y.property ?_
  simpa [RingHom.mem_ker] using h

/-- `ε : E → κ`, evaluation at `0`. -/
noncomputable def epsE : Eloc κ →+* κ :=
  IsLocalization.lift (M := (P0 κ).primeCompl) (isUnit_ev0_of_primeCompl κ)

theorem epsE_algebraMap (p : MvPolynomial ℕ κ) : epsE κ (algebraMap _ _ p) = ev0 κ p :=
  IsLocalization.lift_eq _ _

theorem epsE_comp_truncE (k : ℕ) : (epsE κ).comp (truncE κ k) = epsE κ := by
  refine IsLocalization.ringHom_ext (P0 κ).primeCompl (RingHom.ext fun p ↦ ?_)
  simp only [RingHom.comp_apply, truncE_algebraMap, epsE_algebraMap]
  rw [← RingHom.comp_apply (ev0 κ), ev0_comp_trunc]

theorem isUnit_one_add_X (k : ℕ) :
    IsUnit (algebraMap (MvPolynomial ℕ κ) (Eloc κ) (1 + (X k : MvPolynomial ℕ κ))) :=
  IsLocalization.map_units (Eloc κ) (⟨1 + X k, by simp [RingHom.mem_ker, ev0]⟩ :
    (P0 κ).primeCompl)

end Poly

section Closure

variable {prm : R_210.Param.{u}} {n : ℕ} {κ : Type u} [Field κ]
  (χ : Roitman.Stage (R_210.T prm) n →+* κ) (r : Roitman.Stage (R_210.T prm) n)

/-- `𝒜ⁿ(T) → κ → E`. -/
noncomputable def phiE : Roitman.Stage (R_210.T prm) n →+* Eloc κ :=
  (algebraMap (MvPolynomial ℕ κ) (Eloc κ)).comp (C.comp χ)

/-- The unit choices at stage `n + 1`: `X_{r^{k+2}} ↦ 1 + B_k`, other `X_s ↦ 1`. -/
noncomputable def wE (s : Roitman.Red (Roitman.Stage (R_210.T prm) n)) : (Eloc κ)ˣ := by
  classical
  exact if h : ∃ k : ℕ, (s : Roitman.Stage (R_210.T prm) n) = r ^ (k + 2) then
    (isUnit_one_add_X κ h.choose).unit else 1

/-- The hom `𝒜ⁿ⁺¹(T) → E`. -/
noncomputable def psiE : Roitman.Stage (R_210.T prm) (n + 1) →+* Eloc κ :=
  Roitman.stepLift (R := Roitman.Stage (R_210.T prm) n)
    (S := Roitman.Red (Roitman.Stage (R_210.T prm) n)) (phiE χ) (wE r)

/-- **The hom `g : A → E`.** -/
noncomputable def gE : R_210 prm →+* Eloc κ :=
  Roitman.closureLift (R_210.T prm) (n + 1) (psiE χ r)

theorem gE_ofStage (f : Roitman.Stage (R_210.T prm) n) :
    gE χ r (Roitman.ofStage (R_210.T prm) n f)
      = algebraMap (MvPolynomial ℕ κ) (Eloc κ) (C (χ f)) := by
  have h1 : Roitman.ofStage (R_210.T prm) n f = Roitman.ofStage (R_210.T prm) (n + 1)
      (Roitman.stageMap (R_210.T prm) n (n + 1) (Nat.le_succ n) f) :=
    (Roitman.ofStage_stageMap _ n (n + 1) _ f).symm
  have h2 : Roitman.stageMap (R_210.T prm) n (n + 1) (Nat.le_succ n)
      = Roitman.stageHom (R_210.T prm) n := by
    rw [Roitman.stageMap_succ _ n n le_rfl (Nat.le_succ n), Roitman.stageMap_self]
    rfl
  rw [h1, gE, Roitman.closureLift_ofStage, h2]
  exact Roitman.stepLift_stepHom (R := Roitman.Stage (R_210.T prm) n)
    (S := Roitman.Red (Roitman.Stage (R_210.T prm) n)) _ _ f

variable {r}

theorem pow_mem_red (hr0 : r ≠ 0) (hru : ¬ IsUnit r) (k : ℕ) :
    r ^ (k + 2) ∈ Roitman.Red (Roitman.Stage (R_210.T prm) n) :=
  ⟨pow_ne_zero _ hr0, r, r ^ (k + 1), hru,
    fun h ↦ hru (isUnit_of_mul_isUnit_left (by rw [← pow_succ']; exact h)), by ring⟩

/-- `X_s`, as an element of `𝒜ⁿ⁺¹(T)`. -/
noncomputable def xEltS (s : Roitman.Red (Roitman.Stage (R_210.T prm) n)) :
    Roitman.Stage (R_210.T prm) (n + 1) :=
  Roitman.xElt (Roitman.Stage (R_210.T prm) n) (Roitman.Red (Roitman.Stage (R_210.T prm) n)) s

theorem psiE_xEltS (s : Roitman.Red (Roitman.Stage (R_210.T prm) n)) :
    psiE χ r (xEltS s) = ((wE (κ := κ) r s : (Eloc κ)ˣ) : Eloc κ) :=
  Roitman.stepLift_xElt (R := Roitman.Stage (R_210.T prm) n)
    (S := Roitman.Red (Roitman.Stage (R_210.T prm) n)) (phiE χ) (wE r) s

/-- `xₖ = X_{r^{k+2}} − 1`. -/
noncomputable def xk (hr0 : r ≠ 0) (hru : ¬ IsUnit r) (k : ℕ) : R_210 prm :=
  Roitman.ofStage (R_210.T prm) (n + 1)
    (xEltS ⟨_, pow_mem_red hr0 hru k⟩ - 1)

theorem gE_xk (hr0 : r ≠ 0) (hru : ¬ IsUnit r) (k : ℕ) :
    gE χ r (xk hr0 hru k) = algebraMap _ _ (X k : MvPolynomial ℕ κ) := by
  rw [xk, gE, Roitman.closureLift_ofStage, map_sub, map_one]
  rw [psiE_xEltS]
  rw [wE]
  split_ifs with h
  · have hk : h.choose = k := by
      have := h.choose_spec
      have := (pow_injective_of_not_isUnit hru hr0) this.symm
      omega
    simp only [IsUnit.unit_spec, hk, map_add, map_one]
    ring
  · exact absurd ⟨k, rfl⟩ h

variable (r) in
/-- `Qₖ = ker (τₖ ∘ g)`. -/
noncomputable def Q (k : ℕ) : Ideal (R_210 prm) := RingHom.ker ((truncE κ k).comp (gE χ r))

variable (r) in
/-- `P = ker (ε ∘ g)`. -/
noncomputable def P : Ideal (R_210 prm) := RingHom.ker ((epsE κ).comp (gE χ r))

variable (r) in
instance Q_isPrime (k : ℕ) : (Q χ r k).IsPrime := RingHom.ker_isPrime _

variable (r) in
instance P_isPrime : (P χ r).IsPrime := RingHom.ker_isPrime _

variable (r) in
theorem Q_le_succ (k : ℕ) : Q χ r k ≤ Q χ r (k + 1) := fun a ha ↦ by
  simp only [Q, RingHom.mem_ker, RingHom.comp_apply] at ha ⊢
  rw [← truncE_succ_comp, RingHom.comp_apply, ha, map_zero]

variable (r) in
theorem Q_le_P (k : ℕ) : Q χ r k ≤ P χ r := fun a ha ↦ by
  simp only [Q, P, RingHom.mem_ker, RingHom.comp_apply] at ha ⊢
  rw [← epsE_comp_truncE κ k, RingHom.comp_apply, ha, map_zero]

theorem xk_notMem_Q (hr0 : r ≠ 0) (hru : ¬ IsUnit r) (k : ℕ) : xk hr0 hru k ∉ Q χ r k := by
  simp only [Q, RingHom.mem_ker, RingHom.comp_apply, gE_xk, truncE_algebraMap, trunc_X,
    lt_irrefl, ite_false]
  rw [map_eq_zero_iff _ (algebraMap_injective κ)]
  exact X_ne_zero k

theorem xk_mem_Q_succ (hr0 : r ≠ 0) (hru : ¬ IsUnit r) (k : ℕ) :
    xk hr0 hru k ∈ Q χ r (k + 1) := by
  simp [Q, RingHom.mem_ker, gE_xk, truncE_algebraMap]

theorem xk_mem_P (hr0 : r ≠ 0) (hru : ¬ IsUnit r) (k : ℕ) : xk hr0 hru k ∈ P χ r := by
  simp [P, RingHom.mem_ker, gE_xk, epsE_algebraMap, ev0]

theorem Q_lt_succ (hr0 : r ≠ 0) (hru : ¬ IsUnit r) (k : ℕ) : Q χ r k < Q χ r (k + 1) :=
  lt_of_le_of_ne (Q_le_succ χ r k) fun h ↦
    xk_notMem_Q χ hr0 hru k (h ▸ xk_mem_Q_succ χ hr0 hru k)

theorem Q_lt_P (hr0 : r ≠ 0) (hru : ¬ IsUnit r) (k : ℕ) : Q χ r k < P χ r :=
  lt_of_le_of_ne (Q_le_P χ r k) fun h ↦ xk_notMem_Q χ hr0 hru k (h ▸ xk_mem_P χ hr0 hru k)

variable (r) in
theorem ofStage_notMem_P {f : Roitman.Stage (R_210.T prm) n} (hf : χ f ≠ 0) :
    Roitman.ofStage (R_210.T prm) n f ∉ P χ r := by
  rw [P, RingHom.mem_ker, RingHom.comp_apply, gE_ofStage, epsE_algebraMap]
  simpa [ev0] using hf

end Closure

end R_210

end DartLean
