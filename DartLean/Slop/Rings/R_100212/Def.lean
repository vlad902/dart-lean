module

public import DartLean.Slop.CommutativeAlgebra.CompleteLocalDVR
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.CategoryTheory.Category.Init

@[expose] public section

/-! # A complete local ring whose adic completion is not complete local

`B = {f ∈ (k^ℕ)⟦X⟧ : the constant coefficient of `f` is a constant sequence}` — informally
`k + X·∏_ℕ k⟦X⟧` — is local with `𝔪 = (constant term 0)` and `𝔪ⁿ = Xⁿ-divisible`, hence
`𝔪`-adically complete: DART's "complete local" (`P_143`, no Noetherian hypothesis).

Let `I = (X eᵢ : i ∈ ℕ)` (`eᵢ` the coordinate idempotents).  Then `(X eᵢ)ⁱ = Xⁱ eᵢ ∈ Iⁱ`, but no
finitely generated subideal of `I` has coefficients of unbounded support, so the tail sums
`κ_m = Σ_{j > m} Xʲ eⱼ` form an `I`-adic Cauchy sequence whose limit `κ` in `Ŝ = B̂_I` is
**nonzero** (`κ_1 ∉ I`) and yet **divisible by every power of `X`**: `κ = Xⁿ · λₙ` with
`λₙ = lim_m Σ_{j > m} Xʲ e_{j+n}`.  Since `X` lies in the maximal ideal of the (local) ring `Ŝ`,
`κ ∈ ⋂ₙ 𝔪ⁿ`, so `Ŝ` is not `𝔪`-adically Hausdorff and `¬ P_143 Ŝ`.

This refutes `MP_13 P_143`.  Every counterexample needs a non-finitely-generated `I`: for `I`
finitely generated a complete local ring is already `I`-adically complete (Stacks 090T), so
`Ŝ = R`. -/

noncomputable section

namespace DartLean

namespace R_100212

open PowerSeries IsLocalRing

universe u

variable (k : Type u) [Field k]

/-- The ambient ring `(k^ℕ)⟦X⟧`. -/
abbrev P : Type u := PowerSeries (ℕ → k)

/-- Power series over `k^ℕ` with constant constant coefficient. -/
def Bsub : Subring (P k) where
  carrier := {f | ∀ i j, constantCoeff f i = constantCoeff f j}
  mul_mem' {a b} ha hb i j := by simp only [map_mul, Pi.mul_apply, ha i j, hb i j]
  one_mem' i j := by simp
  add_mem' {a b} ha hb i j := by simp only [map_add, Pi.add_apply, ha i j, hb i j]
  zero_mem' i j := by simp
  neg_mem' {a} ha i j := by simp only [map_neg, Pi.neg_apply, ha i j]

/-- The complete local ring `B`. -/
abbrev B : Type u := ↥(Bsub k)

variable {k}

theorem cc_eq {f : B k} (i : ℕ) : constantCoeff (f : P k) i = constantCoeff (f : P k) 0 :=
  f.property i 0

variable (k)

/-- The residue map `B → k`. -/
def ρ : B k →+* k :=
  (Pi.evalRingHom (fun _ : ℕ => k) 0).comp (constantCoeff.comp (Bsub k).subtype)

variable {k}

@[simp] theorem ρ_apply (f : B k) : ρ k f = constantCoeff (f : P k) 0 := rfl

theorem isUnit_of_ρ_ne_zero {f : B k} (hf : ρ k f ≠ 0) : IsUnit f := by
  have hc : constantCoeff (f : P k) = fun _ => ρ k f := funext fun i => cc_eq i
  have hu : IsUnit (f : P k) := by
    rw [isUnit_iff_constantCoeff, hc]
    exact ⟨⟨fun _ => ρ k f, fun _ => (ρ k f)⁻¹, funext fun _ => mul_inv_cancel₀ hf,
      funext fun _ => inv_mul_cancel₀ hf⟩, rfl⟩
  obtain ⟨u, hu⟩ := hu
  have hg : (↑u⁻¹ : P k) ∈ Bsub k := by
    have h1 : constantCoeff (↑u⁻¹ : P k) * constantCoeff (f : P k) = 1 := by
      rw [← map_mul, ← hu, Units.inv_mul, map_one]
    intro i j
    have hi := congrFun h1 i
    have hj := congrFun h1 j
    simp only [Pi.mul_apply, Pi.one_apply, hc] at hi hj
    rw [eq_inv_of_mul_eq_one_left hi, eq_inv_of_mul_eq_one_left hj]
  refine IsUnit.of_mul_eq_one (a := f) ⟨_, hg⟩ (Subtype.ext ?_)
  change (f : P k) * ↑u⁻¹ = 1
  rw [← hu, Units.mul_inv]

instance : IsLocalRing (B k) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    by_cases h : ρ k a = 0
    · right; exact isUnit_of_ρ_ne_zero (by simp only [map_sub, map_one, h]; simp)
    · left; exact isUnit_of_ρ_ne_zero h

theorem mem_maximalIdeal_iff {f : B k} : f ∈ maximalIdeal (B k) ↔ ρ k f = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h; by_contra h'; exact h (isUnit_of_ρ_ne_zero h')
  · intro h hu; have := hu.map (ρ k); rw [h] at this; exact not_isUnit_zero this

theorem X_dvd_of_mem {f : B k} (hf : f ∈ maximalIdeal (B k)) : (X : P k) ∣ f := by
  rw [X_dvd_iff]; funext i; rw [cc_eq]; exact mem_maximalIdeal_iff.mp hf

/-- `X` as an element of `B`. -/
def Xb : B k := ⟨X, fun i j => by simp⟩

theorem Xb_mem : (Xb : B k) ∈ maximalIdeal (B k) := mem_maximalIdeal_iff.mpr (by simp [Xb])

/-- **`𝔪ⁿ` is the set of `Xⁿ`-divisible elements.** -/
theorem mem_pow_iff {n : ℕ} {f : B k} : f ∈ maximalIdeal (B k) ^ n ↔ (X : P k) ^ n ∣ f := by
  constructor
  · intro hf
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · rw [pow_succ]; exact mul_dvd_mul (ih ha) (X_dvd_of_mem hb)
      · push_cast; exact dvd_add ha hb
  · intro hf
    cases n with
    | zero => simp
    | succ n =>
      obtain ⟨g, hg⟩ := hf
      have hXg : (X : P k) * g ∈ Bsub k := fun i j => by simp
      have : f = Xb ^ n * ⟨X * g, hXg⟩ := Subtype.ext (by
        simp only [Subring.coe_mul, SubmonoidClass.coe_pow, hg, Xb]; ring)
      rw [this, pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow Xb_mem n)
        (mem_maximalIdeal_iff.mpr (by simp))

theorem smod_iff {n : ℕ} {f g : B k} :
    f ≡ g [SMOD (maximalIdeal (B k) ^ n • ⊤ : Submodule (B k) (B k))] ↔
      (X : P k) ^ n ∣ (f : P k) - g := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, mem_pow_iff]; simp

theorem eq_zero_of_forall_dvd {f : P k} (h : ∀ n, (X : P k) ^ n ∣ f) : f = 0 := by
  exact PowerSeries.ext fun m => by simpa using X_pow_dvd_iff.mp (h (m + 1)) m (by omega)

instance : IsAdicComplete (maximalIdeal (B k)) (B k) where
  haus' x hx := Subtype.ext (eq_zero_of_forall_dvd fun n => by
    simpa using smod_iff.mp (hx n))
  prec' f hf := by
    let L : P k := PowerSeries.mk fun j => coeff j (f (j + 1) : P k)
    have hL : L ∈ Bsub k := fun i j => by
      simp only [L, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
      simpa [coeff_zero_eq_constantCoeff_apply] using (f 1).property i j
    refine ⟨⟨L, hL⟩, fun n => smod_iff.mpr (X_pow_dvd_iff.mpr fun j hj => ?_)⟩
    have h := X_pow_dvd_iff.mp (smod_iff.mp (hf (show j + 1 ≤ n by omega))) j (by omega)
    simp only [map_sub, sub_eq_zero] at h
    simp [L, h]

variable (k)

theorem P_143_B : P_143 (B k) := P_143_of_isAdicComplete _

/-! ### The ideal `I = (X eᵢ)` -/

/-- The coordinate idempotent `eᵢ`. -/
def δ (i : ℕ) : ℕ → k := Pi.single i 1

/-- The generator `X eᵢ`. -/
def g (i : ℕ) : B k := ⟨X * C (δ k i), fun a b => by simp⟩

/-- `I = (X eᵢ : i ∈ ℕ)`. -/
def I : Ideal (B k) := Ideal.span (Set.range (g k))

/-- The finitely supported elements. -/
def F : Ideal (B k) where
  carrier := {f | ∃ N, ∀ j i, N ≤ i → coeff j (f : P k) i = 0}
  add_mem' {a b} := by
    rintro ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun j i hi => by
      simp [hN j i (le_of_max_le_left hi), hM j i (le_of_max_le_right hi)]⟩
  zero_mem' := ⟨0, fun j i _ => by simp⟩
  smul_mem' c {a} := by
    rintro ⟨N, hN⟩
    refine ⟨N, fun j i hi => ?_⟩
    simp only [smul_eq_mul, Subring.coe_mul, coeff_mul, Finset.sum_apply, Pi.mul_apply]
    exact Finset.sum_eq_zero fun p _ => by rw [hN p.2 i hi, mul_zero]

theorem I_le_F : I k ≤ F k := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨i + 1, fun j i' hi => ?_⟩
  rcases j with _ | j
  · simp [g]
  · simp [g, δ, show i' ≠ i by omega]

theorem δ_pow (i e : ℕ) : δ k i ^ (e + 1) = δ k i := by
  funext a; by_cases h : a = i <;> simp [δ, h]

theorem I_le_max : I k ≤ maximalIdeal (B k) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact mem_maximalIdeal_iff.mpr (by simp [g])

theorem I_ne_top : I k ≠ ⊤ := fun h => (maximalIdeal.isMaximal (B k)).ne_top (top_le_iff.mp (h ▸ I_le_max k))

/-- `W n m = Σ_{j > m} Xʲ e_{j+n}`. -/
def W (n m : ℕ) : B k :=
  ⟨PowerSeries.mk fun j => if m < j then δ k (j + n) else 0, fun a b => by
    simp [← coeff_zero_eq_constantCoeff_apply]⟩

theorem W_step (n m : ℕ) : W k n m - W k n (m + 1) = g k (m + 1 + n) ^ (m + 1) := by
  apply Subtype.ext
  simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, g, mul_pow, ← map_pow, δ_pow]
  ext j : 1
  simp only [W, map_sub, coeff_mk, coeff_X_pow_mul', coeff_C]
  by_cases h : j = m + 1
  · subst h; simp [Nat.add_comm]
  · by_cases h' : m < j
    · simp [h', show m + 1 < j by omega, show m + 1 ≤ j by omega, show j - (m + 1) ≠ 0 by omega]
    · simp [h', show ¬ m + 1 < j by omega, show ¬ m + 1 ≤ j by omega]

theorem W_step_mem (n m : ℕ) : W k n m - W k n (m + 1) ∈ I k ^ (m + 1) := by
  rw [W_step]; exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self _)) _

theorem W_sub_mem (n a : ℕ) : ∀ b, a ≤ b → W k n a - W k n b ∈ I k ^ a := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have := Ideal.pow_le_pow_right (I := I k) (show a ≤ b + 1 by omega) (W_step_mem k n b)
    have h2 : W k n a - W k n (b + 1) = (W k n a - W k n b) + (W k n b - W k n (b + 1)) := by ring
    rw [h2]; exact Ideal.add_mem _ ih this

theorem X_pow_mul_W (n m : ℕ) : Xb ^ n * W k n m = W k 0 (m + n) := by
  apply Subtype.ext
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow, Xb]
  ext j : 1
  simp only [W, coeff_X_pow_mul', coeff_mk]
  by_cases h : n ≤ j
  · by_cases h' : m < j - n
    · simp [h, h', show m + n < j by omega, Nat.sub_add_cancel h]
    · simp [h, h', show ¬ m + n < j by omega]
  · simp [h, show ¬ m + n < j by omega]

/-- The `I`-adic Cauchy sequence `m ↦ W n m`. -/
def seq (n : ℕ) : AdicCompletion.AdicCauchySequence (I k) (B k) :=
  AdicCompletion.AdicCauchySequence.mk _ _ (W k n) fun m => by
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right (Nat.le_succ m) (W_step_mem k n m)

/-- `κ = lim_m Σ_{j > m} Xʲ eⱼ`. -/
def κ : AdicCompletion (I k) (B k) := AdicCompletion.mk _ _ (seq k 0)

theorem κ_eq (n : ℕ) :
    κ k = AdicCompletion.of (I k) (B k) Xb ^ n * AdicCompletion.mk _ _ (seq k n) := by
  refine AdicCompletion.ext_evalₐ fun m => ?_
  simp only [κ, map_mul, map_pow, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_mk]
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq]
  change W k 0 m - Xb ^ n * W k n m ∈ _
  rw [X_pow_mul_W]
  exact W_sub_mem k 0 m (m + n) (by omega)

theorem κ_ne_zero : κ k ≠ 0 := by
  intro h
  have := congrArg (AdicCompletion.evalₐ (I k) 1) h
  rw [κ, AdicCompletion.evalₐ_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem, pow_one] at this
  obtain ⟨N, hN⟩ := I_le_F k this
  have := hN (N + 2) (N + 2) (by omega)
  simp [seq, W, δ, show 1 < N + 2 by omega] at this

/-- The residue map of the completion. -/
def φ : AdicCompletion (I k) (B k) →+* k :=
  (Ideal.Quotient.lift (I k) (ρ k) fun _a ha => mem_maximalIdeal_iff.mp (I_le_max k ha)).comp
    (AdicCompletion.evalOneₐ (I k)).toRingHom

theorem not_isUnit_of_Xb : ¬ IsUnit (AdicCompletion.of (I k) (B k) Xb) := by
  intro hu
  have := hu.map (φ k)
  have h0 : φ k (AdicCompletion.of (I k) (B k) Xb) = 0 := by
    simp [φ, AdicCompletion.evalOneₐ_of, Xb]
  rw [h0] at this
  exact not_isUnit_zero this

/-- **The completion `B̂_I` is not complete local.** -/
theorem not_P_143_completion : ¬ P_143 (AdicCompletion (I k) (B k)) := by
  intro hP
  obtain ⟨_, hloc, hcomplete⟩ := hP
  have hX : AdicCompletion.of (I k) (B k) Xb ∈ maximalIdeal (AdicCompletion (I k) (B k)) :=
    (mem_maximalIdeal _).mpr (not_isUnit_of_Xb k)
  refine κ_ne_zero k (hcomplete.haus' _ fun n => ?_)
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top, κ_eq k n]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hX n)

end R_100212

end DartLean
