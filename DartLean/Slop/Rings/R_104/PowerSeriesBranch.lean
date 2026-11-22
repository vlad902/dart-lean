module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public meta import Lean.Meta.Tactic.NormCast
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-!
# The power-series branch `ℚ⟦t^m, t^{m+1}⟧`

For `m > 0` the substitution `X ↦ t^m`, `Y ↦ t^{m+1}` is a `ℚ`-algebra map
`φ_m : ℚ⟦X,Y⟧ → ℚ⟦t⟧` (`R_104.phi`).  Its image is the complete plane branch
`ℚ⟦t^m, t^{m+1}⟧`.  We record its coefficients (`coeff_phi`), the facts used by the ultraproduct
argument of `PiBranchNotJapaneseQ`:

* `coeff_phi_eq_zero`: no monomials in degrees `1, …, m-1`;
* `exists_preimage`: every `t^{m²}·r` (`r ∈ ℚ⟦t⟧`) lies in the image, i.e. the conductor of
  `ℚ⟦t⟧` into the branch contains `t^{m²}ℚ⟦t⟧`.
-/

namespace R_104

open PowerSeries

/-- The substitution family `(t^m, t^{m+1})`. -/
noncomputable def sv (m : ℕ) : Fin 2 → PowerSeries ℚ := ![X ^ m, X ^ (m + 1)]

theorem hasSubst_sv {m : ℕ} (hm : 0 < m) : MvPowerSeries.HasSubst (sv m) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  fin_cases s
  · change PowerSeries.constantCoeff (X ^ m) = 0
    simp [hm.ne']
  · change PowerSeries.constantCoeff (X ^ (m + 1)) = 0
    simp

/-- The substitution `X ↦ t^m`, `Y ↦ t^{m+1}`. -/
noncomputable def phi (m : ℕ) (hm : 0 < m) : MvPowerSeries (Fin 2) ℚ →ₐ[ℚ] PowerSeries ℚ :=
  MvPowerSeries.substAlgHom (hasSubst_sv hm)

theorem prod_sv (m : ℕ) (d : Fin 2 →₀ ℕ) :
    (d.prod fun s e => sv m s ^ e) = (X : PowerSeries ℚ) ^ (m * d 0 + (m + 1) * d 1) := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [sv, Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul, ← pow_add]

/-- Coefficients of `phi m f`. -/
theorem coeff_phi {m : ℕ} (hm : 0 < m) (f : MvPowerSeries (Fin 2) ℚ) (N : ℕ) :
    coeff N (phi m hm f) = finsum fun d : Fin 2 →₀ ℕ =>
      if m * d 0 + (m + 1) * d 1 = N then MvPowerSeries.coeff d f else 0 := by
  have := MvPowerSeries.coeff_subst (hasSubst_sv hm) f (Finsupp.single () N)
  have e1 : coeff N (phi m hm f) = MvPowerSeries.coeff (Finsupp.single () N)
      (MvPowerSeries.subst (sv m) f) := by
    have e0 : phi m hm f = MvPowerSeries.subst (sv m) f :=
      congrFun (MvPowerSeries.coe_substAlgHom (hasSubst_sv hm)) f
    rw [e0]; rfl
  rw [e1, this]
  refine finsum_congr fun d => ?_
  rw [prod_sv]
  have e2 : MvPowerSeries.coeff (Finsupp.single () N) ((X : PowerSeries ℚ) ^ (m * d 0 + (m + 1) * d 1))
     = coeff N ((X : PowerSeries ℚ) ^ (m * d 0 + (m + 1) * d 1)) := rfl
  rw [e2, coeff_X_pow]
  by_cases h : m * d 0 + (m + 1) * d 1 = N
  · simp [h]
  · have h' : ¬ N = m * d 0 + (m + 1) * d 1 := fun h2 => h h2.symm
    simp [h, h']

/-- No monomials in degrees `1, …, m-1`. -/
theorem coeff_phi_eq_zero {m : ℕ} (hm : 0 < m) (f : MvPowerSeries (Fin 2) ℚ) {N : ℕ}
    (h0 : 0 < N) (hN : N < m) : coeff N (phi m hm f) = 0 := by
  rw [coeff_phi]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  rw [ite_eq_right_iff]
  intro h
  exfalso
  have h1 : d 1 = 0 := by
    by_contra h1
    have : m + 1 ≤ (m + 1) * d 1 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h1)
    omega
  have h2 : d 0 = 0 := by
    by_contra h2
    have : m ≤ m * d 0 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h2)
    omega
  rw [h1, h2] at h
  omega

/-- Every `t^{m*m} * r` is in the image of `phi m`. -/
theorem exists_preimage {m : ℕ} (hm : 0 < m) (r : PowerSeries ℚ) :
    ∃ f, phi m hm f = X ^ (m * m) * r := by
  classical
  let F : MvPowerSeries (Fin 2) ℚ := fun d =>
    if d 1 < m ∧ m * m ≤ m * d 0 + (m + 1) * d 1
      then coeff (m * d 0 + (m + 1) * d 1 - m * m) r else 0
  refine ⟨F, ?_⟩
  ext N
  rw [coeff_phi, coeff_X_pow_mul']
  by_cases hN : m * m ≤ N
  · simp only [hN, ↓reduceIte]
    set q := N / m with hq
    set j := N % m with hj
    have hmod : m * q + j = N := Nat.div_add_mod N m
    have hjm : j < m := Nat.mod_lt _ hm
    have hmq : m ≤ q := by
      by_contra hlt
      push Not at hlt
      have : m * q + j < m * m := by nlinarith
      omega
    let dstar : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![q - j, j]
    have hd0 : dstar 0 = q - j := rfl
    have hd1 : dstar 1 = j := rfl
    have hexp : m * dstar 0 + (m + 1) * dstar 1 = N := by
      rw [hd0, hd1]
      have hk : q - j + j = q := Nat.sub_add_cancel (by omega)
      have h3 : m * q = m * (q - j) + m * j := by rw [← Nat.mul_add, hk]
      nlinarith
    rw [finsum_eq_single _ dstar]
    · simp only [hexp, ↓reduceIte]
      change F dstar = _
      have hc : dstar 1 < m ∧ m * m ≤ m * dstar 0 + (m + 1) * dstar 1 := by
        rw [hexp]; exact ⟨by rw [hd1]; exact hjm, hN⟩
      simp only [F, hc.1, hN, hexp, and_self, ↓reduceIte]
    · intro d hd
      by_cases hdN : m * d 0 + (m + 1) * d 1 = N
      · simp only [hdN, ↓reduceIte]
        change F d = 0
        simp only [F, ite_eq_right_iff]
        intro ⟨h1, _⟩
        exfalso
        apply hd
        have hj' : d 1 = j := by
          have : N = d 1 + m * (d 0 + d 1) := by rw [← hdN]; ring
          rw [hj, this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
        have hq' : d 0 + d 1 = q := by
          have : N = d 1 + m * (d 0 + d 1) := by rw [← hdN]; ring
          rw [hq, this, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h1, zero_add]
        ext i
        fin_cases i
        · change d 0 = q - j
          omega
        · exact hj'
      · simp only [hdN, ↓reduceIte]
  · simp only [hN, ↓reduceIte]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    by_cases hdN : m * d 0 + (m + 1) * d 1 = N
    · simp only [hdN, ↓reduceIte]
      change F d = 0
      simp only [F, ite_eq_right_iff]
      rintro ⟨_, h2⟩
      omega
    · simp only [hdN, ↓reduceIte]

/-- `t^{m·k}` lies in the image. -/
theorem X_pow_mul_mem_range {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (X : PowerSeries ℚ) ^ (m * k) ∈ (phi m hm).range := by
  refine ⟨(MvPowerSeries.X 0) ^ k, ?_⟩
  change phi m hm ((MvPowerSeries.X 0) ^ k) = _
  rw [map_pow]
  have h0 : phi m hm (MvPowerSeries.X 0) = X ^ m := by
    change MvPowerSeries.substAlgHom (hasSubst_sv hm) (MvPowerSeries.X 0) = _
    rw [MvPowerSeries.substAlgHom_X]
    rfl
  rw [h0, ← pow_mul]

/-- `t^{m²}·r` lies in the image. -/
theorem X_pow_mul_mem_range' {m : ℕ} (hm : 0 < m) (r : PowerSeries ℚ) :
    (X : PowerSeries ℚ) ^ (m * m) * r ∈ (phi m hm).range := by
  obtain ⟨f, hf⟩ := exists_preimage hm r
  exact ⟨f, hf⟩

/-- `t^e` lies in the image for `e ≥ m²`. -/
theorem X_pow_mem_range {m : ℕ} (hm : 0 < m) {e : ℕ} (he : m * m ≤ e) :
    (X : PowerSeries ℚ) ^ e ∈ (phi m hm).range := by
  have := X_pow_mul_mem_range' hm ((X : PowerSeries ℚ) ^ (e - m * m))
  rwa [← pow_add, Nat.add_sub_cancel' he] at this

/-- An element of the image is a constant plus a multiple of `t^m`. -/
theorem X_pow_dvd_sub_C_of_mem_range {m : ℕ} (hm : 0 < m) {p : PowerSeries ℚ}
    (hp : p ∈ (phi m hm).range) : (X : PowerSeries ℚ) ^ m ∣ p - C (coeff 0 p) := by
  obtain ⟨f, hf⟩ := hp
  have hf' : phi m hm f = p := hf
  subst hf'
  rw [PowerSeries.X_pow_dvd_iff]
  intro d hd
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  · rw [map_sub, coeff_phi_eq_zero hm f hd0 hd, coeff_C]
    simp [hd0.ne']

end R_104

end DartLean
