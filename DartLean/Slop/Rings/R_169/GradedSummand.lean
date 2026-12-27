module

public import DartLean.Slop.Rings.R_169.Structure
public import DartLean.Slop.Rings.R_169.MatrixTwoACCP
public import DartLean.Slop.Polynomial.MvPolynomialTwoAcc

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-! # Kerr's ring modulo `ℚγ` is a graded direct summand of a polynomial ring

Let `E = ℚ[s, t, zᵢ, wᵢ]`, `ℤ`-graded by `deg s = deg t = 1`, `deg zᵢ = deg wᵢ = -1`.  The map
`G : T → E`, `aᵢ ↦ t zᵢ`, `bᵢ ↦ s zᵢ`, `cᵢ ↦ s wᵢ`, `dᵢ ↦ t wᵢ` factors through Kerr's
`f : T → D` (after inverting `s`: `xᵢ ↦ s zᵢ`, `yᵢ ↦ s wᵢ`, `u ↦ t/s`), so it kills `I ⊆ ker f`
and descends to `Φ : R_169 → E`.  Composing with `ψ : E → D` (`s ↦ 1`, `t ↦ u`, `zᵢ ↦ xᵢ`,
`wᵢ ↦ yᵢ`) gives back `F`, so `ker Φ ⊆ ker F = ℚγ`.  The image of `Φ` is the whole degree-`0`
part `E₀`, and the degree-`0` projection `E → E₀` is `E₀`-linear.

With the ACC on `2`-generated submodules of `E²` (`MvPolyTwoAcc.submodule_chain_stabilizes`) this
gives the same ACC for `R_169²` (`R_169.twoAcc`), hence left ACCP of `M₂(R_169) = R_204`.
-/

/-- The variables `s, t, zᵢ, wᵢ` of `E`. -/
inductive VarE169 where
  | s
  | t
  | z (i : ℕ)
  | w (i : ℕ)
  deriving DecidableEq

/-- `E = ℚ[s, t, zᵢ, wᵢ]`. -/
abbrev E_169 : Type := MvPolynomial VarE169 ℚ

/-- Positive part of the grading: `s, t ↦ 1`. -/
def wPos : VarE169 → ℕ
  | .s => 1
  | .t => 1
  | .z _ => 0
  | .w _ => 0

/-- Negative part of the grading: `zᵢ, wᵢ ↦ 1`. -/
def wNeg : VarE169 → ℕ
  | .s => 0
  | .t => 0
  | .z _ => 1
  | .w _ => 1

/-- The grading `deg s = deg t = 1`, `deg zᵢ = deg wᵢ = -1`. -/
def wE : VarE169 → ℤ := fun v => (wPos v : ℤ) - wNeg v

theorem weight_wE (d : VarE169 →₀ ℕ) :
    Finsupp.weight wE d = (Finsupp.weight wPos d : ℤ) - Finsupp.weight wNeg d := by
  simp only [Finsupp.weight_apply, Finsupp.sum, wE, smul_sub, Finset.sum_sub_distrib,
    Nat.cast_sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul]

theorem exists_of_weight_ne_zero {w : VarE169 → ℕ} {d : VarE169 →₀ ℕ}
    (h : Finsupp.weight w d ≠ 0) : ∃ v, d v ≠ 0 ∧ w v ≠ 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum] at h
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨v, Finsupp.mem_support_iff.1 hv, fun h0 => hne (by simp [h0])⟩

theorem degree_eq_weight_add (d : VarE169 →₀ ℕ) :
    d.degree = Finsupp.weight wPos d + Finsupp.weight wNeg d := by
  rw [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
    Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp [wPos, wNeg]

/-! ### The maps `G`, `ψ`, `Θ` -/

/-- `G` on variables. -/
noncomputable def subG : VarT169 → E_169
  | .a i => X .t * X (.z i)
  | .b i => X .s * X (.z i)
  | .c i => X .s * X (.w i)
  | .d i => X .t * X (.w i)

/-- `G : T → E`. -/
noncomputable def G : T169sub →ₐ[ℚ] E_169 := aeval subG

/-- `ψ : E → D`, `s ↦ 1`, `t ↦ u`, `zᵢ ↦ xᵢ`, `wᵢ ↦ yᵢ`. -/
noncomputable def ψ : E_169 →ₐ[ℚ] D_169 := aeval fun
  | .s => 1
  | .t => X .u
  | .z i => X (.x i)
  | .w i => X (.y i)

theorem ψ_comp_G : ψ.comp G = f_169 := by
  ext v
  cases v <;> simp [G, ψ, subG, f_169, sub_169]

/-- The localisation `E[1/s]`. -/
abbrev Es : Type := Localization.Away (X VarE169.s : E_169)

/-- `Θ : D → E[1/s]`, `xᵢ ↦ s zᵢ`, `yᵢ ↦ s wᵢ`, `u ↦ t/s`. -/
noncomputable def Θ : D_169 →ₐ[ℚ] Es := aeval fun
  | .x i => algebraMap E_169 Es (X .s * X (.z i))
  | .y i => algebraMap E_169 Es (X .s * X (.w i))
  | .u => algebraMap E_169 Es (X .t) * IsLocalization.Away.invSelf (X VarE169.s : E_169)

theorem Θ_comp_f : Θ.comp f_169 = (IsScalarTower.toAlgHom ℚ E_169 Es).comp G := by
  have hinv : IsLocalization.Away.invSelf (X VarE169.s : E_169) *
      algebraMap E_169 Es (X .s) = 1 := by
    rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _
  ext v
  cases v with
  | a i =>
    simp [Θ, G, subG, f_169, sub_169, map_mul]
    linear_combination (algebraMap E_169 Es (X .t) * algebraMap E_169 Es (X (.z i))) * hinv
  | b i => simp [Θ, G, subG, f_169, sub_169, map_mul]
  | c i => simp [Θ, G, subG, f_169, sub_169, map_mul]
  | d i =>
    simp [Θ, G, subG, f_169, sub_169, map_mul]
    linear_combination (algebraMap E_169 Es (X .t) * algebraMap E_169 Es (X (.w i))) * hinv

theorem algebraMap_Es_injective : Function.Injective (algebraMap E_169 Es) :=
  IsLocalization.injective (M := Submonoid.powers (X VarE169.s : E_169)) Es
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero VarE169.s))

theorem I_169_le_ker_G : I_169 ≤ RingHom.ker (G : T169sub →+* E_169) := by
  intro p hp
  have hf : f_169 p = 0 := I_169_le_Pker_169 hp
  rw [RingHom.mem_ker]
  apply algebraMap_Es_injective
  have := congr($Θ_comp_f p)
  simp only [AlgHom.comp_apply, hf, map_zero, IsScalarTower.coe_toAlgHom'] at this
  rw [map_zero]; exact this.symm

/-- `Φ : R_169 → E`, induced by `G`. -/
noncomputable def Φ : R_169 →+* E_169 :=
  Ideal.Quotient.lift I_169 (G : T169sub →+* E_169) fun _ hp => I_169_le_ker_G hp

@[simp] theorem Φ_π (q : T169sub) : Φ (π_169 q) = G q := rfl

theorem ψ_Φ (r : R_169) : ψ (Φ r) = F r := by
  obtain ⟨q, rfl⟩ := π_169_surjective r
  rw [Φ_π, F_π, ← ψ_comp_G]; rfl

theorem mem_span_γ_of_Φ_eq_zero {r : R_169} (h : Φ r = 0) :
    r ∈ Ideal.span ({γ_R169} : Set R_169) := by
  rw [← F_eq_zero_iff, ← ψ_Φ, h, map_zero]

/-! ### The image of `Φ` is the degree-`0` part -/

theorem isWeightedHomogeneous_G (q : T169sub) : IsWeightedHomogeneous wE (G q) 0 := by
  induction q using MvPolynomial.induction_on with
  | C k => simpa [G] using isWeightedHomogeneous_C wE k
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p v hp =>
    rw [map_mul]
    have hv : IsWeightedHomogeneous wE (G (X v)) 0 := by
      have h1 := isWeightedHomogeneous_X ℚ wE
      cases v <;> simp only [G, subG, aeval_X] <;> exact (h1 _).mul (h1 _)
    simpa using hp.mul hv

theorem monomial_mem_range (n : ℕ) :
    ∀ d : VarE169 →₀ ℕ, d.degree = n → Finsupp.weight wE d = 0 →
      monomial d (1 : ℚ) ∈ (G.range : Set E_169) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d hdeg hw
  rw [weight_wE, sub_eq_zero, Nat.cast_inj] at hw
  by_cases hpos : Finsupp.weight wPos d = 0
  · have : d = 0 := by
      rw [← Finsupp.degree_eq_zero_iff, degree_eq_weight_add, hpos, ← hw, hpos]; rfl
    subst this
    exact ⟨1, by simp⟩
  obtain ⟨A, hA, hAw⟩ := exists_of_weight_ne_zero hpos
  obtain ⟨B, hB, hBw⟩ := exists_of_weight_ne_zero (hw ▸ hpos)
  have hAB : A ≠ B := by rintro rfl; cases A <;> simp [wPos, wNeg] at hAw hBw
  set d₁ := d - Finsupp.single A 1 - Finsupp.single B 1 with hd₁
  have hd : d = d₁ + Finsupp.single A 1 + Finsupp.single B 1 := by
    ext v
    simp only [hd₁, FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    by_cases hvA : v = A
    · subst v
      have hApos : 1 ≤ d A := Nat.one_le_iff_ne_zero.mpr hA
      simp [hAB, hApos]
    · by_cases hvB : v = B
      · subst v
        have hBpos : 1 ≤ d B := Nat.one_le_iff_ne_zero.mpr hB
        simp [hvA, hBpos]
      · simp [hvA, hvB]
  have hwA : Finsupp.weight wE (Finsupp.single A 1) = 1 := by
    rw [Finsupp.weight_single]; cases A <;> simp [wE, wPos, wNeg] at hAw ⊢
  have hwB : Finsupp.weight wE (Finsupp.single B 1) = -1 := by
    rw [Finsupp.weight_single]; cases B <;> simp [wE, wPos, wNeg] at hBw ⊢
  have hw₁ : Finsupp.weight wE d₁ = 0 := by
    have h := congrArg (Finsupp.weight wE) hd
    rw [map_add, map_add, hwA, hwB, weight_wE, hw, sub_self] at h
    linarith
  have hdeg₁ : d₁.degree < n := by
    have h := congrArg Finsupp.degree hd
    rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single] at h
    omega
  obtain ⟨r₁, hr₁⟩ := ih _ hdeg₁ d₁ rfl hw₁
  have hXY : X A * X B ∈ (G.range : Set E_169) := by
    cases A <;> cases B <;> simp only [wPos, wNeg, ne_eq, not_true_eq_false] at hAw hBw
    · rename_i i; exact ⟨X (.b i), by simp [G, subG]⟩
    · rename_i i; exact ⟨X (.c i), by simp [G, subG]⟩
    · rename_i i; exact ⟨X (.a i), by simp [G, subG]⟩
    · rename_i i; exact ⟨X (.d i), by simp [G, subG]⟩
  obtain ⟨r₂, hr₂⟩ := hXY
  refine ⟨r₁ * r₂, ?_⟩
  rw [map_mul, hr₁, hr₂, hd, show d₁ + Finsupp.single A 1 + Finsupp.single B 1 =
    Finsupp.single A 1 + (Finsupp.single B 1 + d₁) by abel, monomial_single_add,
    monomial_single_add, pow_one, pow_one]
  ring

theorem mem_range_of_isWeightedHomogeneous {p : E_169} (hp : IsWeightedHomogeneous wE p 0) :
    ∃ r : R_169, Φ r = p := by
  have : p ∈ G.range := by
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun d hd => ?_
    have hw := hp (mem_support_iff.1 hd)
    rw [← mul_one (p.coeff d), ← smul_eq_mul, ← smul_monomial]
    exact Subalgebra.smul_mem _ (monomial_mem_range _ d rfl hw) _
  obtain ⟨q, rfl⟩ := this
  exact ⟨π_169 q, rfl⟩

/-! ### The degree-`0` projection -/

/-- The degree-`0` projection `E → E₀`. -/
noncomputable def proj0 : E_169 →+ E_169 :=
  (weightedHomogeneousComponent wE (0 : ℤ)).toAddMonoidHom

theorem proj0_mul {q p : E_169} (hq : IsWeightedHomogeneous wE q 0) :
    proj0 (q * p) = q * proj0 p := by
  ext d
  simp only [proj0, LinearMap.toAddMonoidHom_coe, coeff_weightedHomogeneousComponent, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hq0 : q.coeff x.1 = 0
    · simp [hq0]
    have h1 := hq hq0
    have h2 : Finsupp.weight wE x.2 = 0 := by
      rw [Finset.mem_antidiagonal] at hx
      have := congrArg (Finsupp.weight wE) hx
      rw [map_add, h1, hd, zero_add] at this
      exact this
    simp [h2]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hq0 : q.coeff x.1 = 0
    · simp [hq0]
    have h1 := hq hq0
    have h2 : Finsupp.weight wE x.2 ≠ 0 := by
      rw [Finset.mem_antidiagonal] at hx
      intro h2
      apply hd
      rw [← hx, map_add, h1, h2, add_zero]
    simp [h2]

theorem proj0_one : proj0 1 = 1 := by
  simp [proj0, (isWeightedHomogeneous_one ℚ wE).weightedHomogeneousComponent_same]

/-! ### ACC on `2`-generated submodules of `R_169²` -/

/-- **`R_169²` has ACC on `2`-generated submodules.** -/
theorem twoAcc : R_169.TwoAcc R_169 := by
  let W : Submodule R_169 (Fin 2 → R_169) :=
    Submodule.pi Set.univ fun _ => Ideal.span ({γ_R169} : Set R_169)
  have : IsSimpleModule R_169 (Ideal.span ({γ_R169} : Set R_169)) :=
    isSimpleModule_iff_isAtom.mpr isAtom_span_γ
  let ι : W →ₗ[R_169] (Fin 2 → Ideal.span ({γ_R169} : Set R_169)) :=
    { toFun := fun x i => ⟨x.val i, x.property i (Set.mem_univ _)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : IsNoetherian R_169 W := isNoetherian_of_injective ι fun x y h => by
    ext i; exact congrArg Subtype.val (congrFun h i)
  refine R_169.twoAcc_of_retract Φ proj0 (fun e => ?_) (fun c e => ?_) proj0_one
    (fun v w h => MvPolyTwoAcc.submodule_chain_stabilizes v w h) W
    (fun x hx i _ => mem_span_γ_of_Φ_eq_zero (hx i))
  · obtain ⟨r, hr⟩ : ∃ r, Φ r = proj0 e := mem_range_of_isWeightedHomogeneous
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    exact ⟨r, hr.symm⟩
  · obtain ⟨q, rfl⟩ := π_169_surjective c
    exact proj0_mul (isWeightedHomogeneous_G q)

end R_169

end DartLean
