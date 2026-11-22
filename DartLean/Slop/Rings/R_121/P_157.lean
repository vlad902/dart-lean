module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Rings.R_121.FracModule
public import DartLean.Slop.Rings.R_121.Properties
public import DartLean.Slop.Rings.R_121.P_37

@[expose] public section

open Multiplicative SkewMonoidAlgebra

namespace DartLean

universe u

/-! # `RING_000121` is not a UGP ring (`PROP_000157`)

Notation: `S` the quantum torus, `R = S ∗ {1,h}`,
`t = 1 + x + y`, `σ = h(t) = 1 + x⁻¹ + y⁻¹`, `e = 1 + h` (`e² = 0` in characteristic `2`).

* `ασ + βt = λ + λ²` (explicit), so `R(σe) = Re`.
* If `σe = ue` with `u` a unit, then `J = {r ∈ S : rσ ∈ St}` is a principal left ideal
  (`J = S·π(e u⁻¹)`, `π` the `1`-coefficient).
* `J` is not principal (`R_121.UGP.not_principal`): `g₁ ∈ J` has `x`-width `1`, and no nonzero
  element of `J` has width `0`, so a generator `g` has width `1`; the width-`1` elements of `J`
  are `T`-multiples of `g₁` (computed in the module `K = Frac k[y^{±1}]`, `x·z = −(1+y)σ(z)`,
  where `t·1 = 0`), so `J = S g₁`; but `r₂ ∈ J` and `r₂ ∉ S g₁` (its `x²`-coefficient would force
  a common root of `y² + y + λ` and `λy² + y + 1`). -/

namespace R_121.UGP

open R_121 R_121

variable (prm : R_121.Param.{u})

instance smulComm_T : SMulCommClass (Multiplicative ℤ) prm.k (R_121.T prm) :=
  ⟨fun _ _ _ => by rw [R_121.smul_eq, R_121.smul_eq, map_smul]⟩

/-- The monomial `y^b x^a`. -/
noncomputable abbrev mm (a b : ℤ) : R_121.S prm := mono prm a b 1

lemma mono_eq_smul (a b : ℤ) (c : prm.k) : mono prm a b c = c • mm prm a b := by
  rw [Algebra.smul_def]
  change _ = single 1 (algebraMap prm.k (R_121.T prm) c) * _
  rw [MonoidAlgebra.coe_algebraMap]
  simp [mono, single_mul_single]

lemma mm_mul (a b a' b' : ℤ) :
    mm prm a b * mm prm a' b' = Lam prm (a * b') • mm prm (a + a') (b + b') := by
  rw [mm, mm, mono_mul, ← mono_eq_smul]; simp

lemma Lam_eq (n : ℤ) : Lam prm n = prm.lam ^ n := by simp [Lam]

/-- `c y^b ∈ T`. -/
noncomputable abbrev Yc (b : ℤ) (c : prm.k) : R_121.T prm := MonoidAlgebra.single (ofAdd b) c

lemma smul_mm (a b : ℤ) (c : prm.k) : c • mm prm a b = single (ofAdd a) (Yc prm b c) :=
  (mono_eq_smul prm a b c).symm

lemma mm_eq (a b : ℤ) : mm prm a b = single (ofAdd a) (Yc prm b 1) := rfl

/-! ## The elements -/

/-- `t = 1 + x + y`. -/
noncomputable def tS : R_121.S prm := mm prm 0 0 + mm prm 1 0 + mm prm 0 1

/-- `σ = 1 + x⁻¹ + y⁻¹`. -/
noncomputable def sigS : R_121.S prm := mm prm 0 0 + mm prm (-1) 0 + mm prm 0 (-1)

lemma hInv_sigS : R_121.hInv prm (sigS prm) = tS prm := by
  simp only [sigS, tS, map_add, mm, hInv_mono, neg_zero, neg_neg]

/-- `P = λ + y + y²`. -/
noncomputable def P : R_121.T prm := Yc prm 0 prm.lam + Yc prm 1 1 + Yc prm 2 1

/-- `Q' = (λy² + y + 1)(λ + y)`, expanded. -/
noncomputable def Q : R_121.T prm :=
  Yc prm 0 prm.lam + Yc prm 1 (prm.lam + 1) + Yc prm 2 (prm.lam ^ 2 + 1) + Yc prm 3 prm.lam

/-- `λP`. -/
noncomputable def lP : R_121.T prm :=
  Yc prm 0 (prm.lam ^ 2) + Yc prm 1 prm.lam + Yc prm 2 prm.lam

/-- `g₁ = Q' + λP·x`. -/
noncomputable def g1 : R_121.S prm := single 1 (Q prm) + single (ofAdd 1) (lP prm)

/-- The `x⁰`-coefficient of `r₂`. -/
noncomputable def F0 : R_121.T prm :=
  Yc prm 0 prm.lam + Yc prm 1 (1 + prm.lam + prm.lam ^ 2) +
    Yc prm 2 (1 + prm.lam + prm.lam ^ 2 + prm.lam ^ 4) +
    Yc prm 3 (prm.lam + prm.lam ^ 3 + prm.lam ^ 4) + Yc prm 4 (prm.lam ^ 3)

/-- The `x²`-coefficient of `r₂`, `λ²P`. -/
noncomputable def F2 : R_121.T prm :=
  Yc prm 0 (prm.lam ^ 3) + Yc prm 1 (prm.lam ^ 2) + Yc prm 2 (prm.lam ^ 2)

/-- `r₂ = F₀ + λ²P x²`. -/
noncomputable def r2 : R_121.S prm := single 1 (F0 prm) + single (ofAdd 2) (F2 prm)

local notation "ℓ" => prm.lam

lemma g1_eq : g1 prm = ℓ • mm prm 0 0 + (ℓ + 1) • mm prm 0 1 + (ℓ ^ 2 + 1) • mm prm 0 2 +
    ℓ • mm prm 0 3 + ℓ ^ 2 • mm prm 1 0 + ℓ • mm prm 1 1 + ℓ • mm prm 1 2 := by
  simp only [g1, Q, lP, smul_mm, single_add, ← ofAdd_zero]
  abel

lemma r2_eq : r2 prm = ℓ • mm prm 0 0 + (1 + ℓ + ℓ ^ 2) • mm prm 0 1 +
    (1 + ℓ + ℓ ^ 2 + ℓ ^ 4) • mm prm 0 2 + (ℓ + ℓ ^ 3 + ℓ ^ 4) • mm prm 0 3 +
    ℓ ^ 3 • mm prm 0 4 + ℓ ^ 3 • mm prm 2 0 + ℓ ^ 2 • mm prm 2 1 + ℓ ^ 2 • mm prm 2 2 := by
  simp only [r2, F0, F2, smul_mm, single_add, ← ofAdd_zero]
  abel

/-- `g₁ σ = v₁ t`. -/
lemma g1_mem : g1 prm * sigS prm =
    (ℓ • mm prm (-1) 0 + ℓ • mm prm (-1) 1 + ℓ ^ 2 • mm prm (-1) 2 + ℓ • mm prm 0 (-1) +
      (1 + ℓ ^ 2) • mm prm 0 0 + (1 + ℓ) • mm prm 0 1 + ℓ • mm prm 0 2) * tS prm := by
  have hl : prm.lam ≠ 0 := prm.lam_ne_zero
  rw [g1_eq, sigS, tS]
  simp only [mul_add, add_mul, mm_mul, smul_mul_assoc, smul_smul, Lam_eq]
  norm_num
  match_scalars <;> field_simp <;> ring

/-- `r₂ σ = v₂ t`. -/
lemma r2_mem : r2 prm * sigS prm =
    (ℓ • mm prm (-1) 0 + (ℓ + ℓ ^ 2) • mm prm (-1) 1 + (ℓ ^ 2 + ℓ ^ 4) • mm prm (-1) 2 +
      ℓ ^ 4 • mm prm (-1) 3 + ℓ • mm prm 0 (-1) + (1 + ℓ ^ 2) • mm prm 0 0 +
      (1 + ℓ + ℓ ^ 4) • mm prm 0 1 + (ℓ + ℓ ^ 3) • mm prm 0 2 + ℓ ^ 3 • mm prm 0 3 +
      ℓ • mm prm 1 (-1) + (1 + ℓ ^ 3) • mm prm 1 0 + (1 + ℓ ^ 2) • mm prm 1 1 +
      ℓ ^ 2 • mm prm 1 2) * tS prm := by
  have hl : prm.lam ≠ 0 := prm.lam_ne_zero
  have h2 : (2 : prm.k) = 0 := CharTwo.two_eq_zero
  rw [r2_eq, sigS, tS]
  simp only [mul_add, add_mul, mm_mul, smul_mul_assoc, smul_smul, Lam_eq]
  norm_num
  match_scalars <;> field_simp <;> ring_nf <;> simp [h2]

/-- `α σ + β t = λ + λ²`. -/
lemma bezout_S :
    ((ℓ⁻¹ + 1 + ℓ) • mm prm (-1) 1 + (ℓ⁻¹ ^ 3 + ℓ⁻¹ + 1) • mm prm (-1) 2 +
        ℓ⁻¹ ^ 4 • mm prm (-1) 3 + ℓ⁻¹ ^ 4 • mm prm (-1) 4 + mm prm 0 1 +
        (ℓ⁻¹ ^ 2 + ℓ⁻¹) • mm prm 0 2 + ℓ⁻¹ ^ 3 • mm prm 0 3) * sigS prm +
      ((ℓ⁻¹ + 1 + ℓ) • mm prm (-2) 1 + (ℓ⁻¹ ^ 2 + 1) • mm prm (-2) 2 +
        ℓ⁻¹ ^ 2 • mm prm (-2) 3 + (1 + ℓ + ℓ ^ 2) • mm prm (-1) 0 +
        (ℓ⁻¹ ^ 2 + ℓ⁻¹ + 1) • mm prm (-1) 1 + (ℓ⁻¹ ^ 3 + ℓ⁻¹ ^ 2 + ℓ⁻¹) • mm prm (-1) 2 +
        ℓ⁻¹ ^ 3 • mm prm (-1) 3) * tS prm = (ℓ + ℓ ^ 2) • mm prm 0 0 := by
  have hl : prm.lam ≠ 0 := prm.lam_ne_zero
  have h2 : (2 : prm.k) = 0 := CharTwo.two_eq_zero
  have h4 : (4 : prm.k) = 0 := by linear_combination 2 * h2
  have h6 : (6 : prm.k) = 0 := by linear_combination 3 * h2
  rw [sigS, tS]
  simp only [mul_add, add_mul, mm_mul, smul_mul_assoc, smul_smul, Lam_eq]
  norm_num
  match_scalars <;> field_simp <;> ring_nf <;> simp [h2, h4, h6]

lemma mm_zero_zero : mm prm 0 0 = 1 := mono_zero_zero_one prm

/-- `Sσ + St = S`. -/
lemma exists_bezout : ∃ α β : R_121.S prm, α * sigS prm + β * tS prm = 1 := by
  have hc : prm.lam + prm.lam ^ 2 ≠ 0 := by
    intro h
    have h1 : prm.lam * (1 + prm.lam) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h1 with h1 | h1
    · exact prm.lam_ne_zero h1
    · exact prm.lam_not_root_of_unity 1 one_pos (by
        rw [pow_one]; linear_combination h1 - (CharTwo.two_eq_zero : (2 : prm.k) = 0))
  refine ⟨(ℓ + ℓ ^ 2)⁻¹ • ((ℓ⁻¹ + 1 + ℓ) • mm prm (-1) 1 + (ℓ⁻¹ ^ 3 + ℓ⁻¹ + 1) • mm prm (-1) 2 +
        ℓ⁻¹ ^ 4 • mm prm (-1) 3 + ℓ⁻¹ ^ 4 • mm prm (-1) 4 + mm prm 0 1 +
        (ℓ⁻¹ ^ 2 + ℓ⁻¹) • mm prm 0 2 + ℓ⁻¹ ^ 3 • mm prm 0 3),
    (ℓ + ℓ ^ 2)⁻¹ • ((ℓ⁻¹ + 1 + ℓ) • mm prm (-2) 1 + (ℓ⁻¹ ^ 2 + 1) • mm prm (-2) 2 +
        ℓ⁻¹ ^ 2 • mm prm (-2) 3 + (1 + ℓ + ℓ ^ 2) • mm prm (-1) 0 +
        (ℓ⁻¹ ^ 2 + ℓ⁻¹ + 1) • mm prm (-1) 1 + (ℓ⁻¹ ^ 3 + ℓ⁻¹ ^ 2 + ℓ⁻¹) • mm prm (-1) 2 +
        ℓ⁻¹ ^ 3 • mm prm (-1) 3), ?_⟩
  rw [smul_mul_assoc, smul_mul_assoc, ← smul_add, bezout_S, smul_smul, inv_mul_cancel₀ hc,
    one_smul, mm_zero_zero]


/-! ## The module `C = K`, `x·z = −(1+y)σ(z)` -/

/-- Scalars in `K`. -/
noncomputable abbrev kc (c : prm.k) : K prm := emb prm (algebraMap prm.k (R_121.T prm) c)

/-- `y ∈ K`. -/
noncomputable def yK : K prm := emb prm (Yc prm 1 1)

lemma algebraMap_eq_Yc (c : prm.k) : algebraMap prm.k (R_121.T prm) c = Yc prm 0 c := by
  simp [Yc, MonoidAlgebra.coe_algebraMap]

lemma Yc_zero_one : Yc prm 0 1 = 1 := by simp [Yc, MonoidAlgebra.one_def]

lemma coeff_Yc (b n : ℤ) (c : prm.k) :
    (Yc prm b c).coeff (ofAdd n) = if b = n then c else 0 := by
  classical
  simp only [Yc, MonoidAlgebra.coeff_single, Finsupp.single_apply, ofAdd.injective.eq_iff]

lemma Yc_nat (b : ℕ) (c : prm.k) :
    Yc prm b c = algebraMap prm.k (R_121.T prm) c * Yc prm 1 1 ^ b := by
  rw [algebraMap_eq_Yc, MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, one_pow,
    mul_one, ← ofAdd_nsmul, ← ofAdd_add, zero_add, nsmul_one]

lemma emb_Yc_nat (b : ℕ) (c : prm.k) : emb prm (Yc prm b c) = kc prm c * yK prm ^ b := by
  rw [Yc_nat, map_mul, map_pow, yK]

lemma emb_Yc_neg_one : emb prm (Yc prm (-1) 1) = (yK prm)⁻¹ := by
  refine (eq_inv_of_mul_eq_one_left ?_)
  rw [yK, ← map_mul, MonoidAlgebra.single_mul_single, ← ofAdd_add, neg_add_cancel, ofAdd_zero,
    mul_one, ← MonoidAlgebra.one_def, map_one]

lemma yK_ne_zero : yK prm ≠ 0 := by
  intro h
  have := emb_Yc_neg_one prm
  rw [h, inv_zero] at this
  have h1 : emb prm (Yc prm (-1) 1 * Yc prm 1 1) = 1 := by
    rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, neg_add_cancel, ofAdd_zero, mul_one,
      ← MonoidAlgebra.one_def, map_one]
  rw [map_mul, this, zero_mul] at h1
  exact zero_ne_one h1

lemma kc_ne_zero {c : prm.k} (hc : c ≠ 0) : kc prm c ≠ 0 := by
  rw [kc, map_ne_zero_iff _ (emb_injective prm), algebraMap_eq_Yc]
  exact (MonoidAlgebra.single_ne_zero).mpr hc

lemma smul_kc (n : ℤ) (c : prm.k) : (ofAdd n) • kc prm c = kc prm c := by
  rw [kc, smul_emb, smul_algebraMap]

lemma smul_Yc (n b : ℤ) (c : prm.k) :
    (ofAdd n) • Yc prm b c = Yc prm b (c * prm.lam ^ (n * b)) := by
  rw [R_121.smul_eq, Yc, QuantumTorus.autHom_single]
  simp [one_mul, ← zpow_mul]

lemma smul_yK (n : ℤ) : (ofAdd n) • yK prm = kc prm (prm.lam ^ n) * yK prm := by
  have := emb_Yc_nat prm 1 (prm.lam ^ n)
  simp only [Nat.cast_one, pow_one] at this
  rw [yK, smul_emb, smul_Yc, mul_one, one_mul, this, yK]

@[simp] lemma kc_one : kc prm 1 = 1 := by simp only [kc, map_one]

lemma inv_smul_yK : (ofAdd (1 : ℤ))⁻¹ • yK prm = kc prm (prm.lam⁻¹) * yK prm := by
  rw [← ofAdd_neg, smul_yK, zpow_neg_one]

/-- `φ = −(1 + y)`. -/
noncomputable def phi : (K prm)ˣ :=
  Units.mk0 (-(1 + yK prm)) (by
    rw [neg_ne_zero, yK, show (1 : K prm) = emb prm (Yc prm 0 1) by rw [Yc_zero_one, map_one],
      ← map_add, map_ne_zero_iff _ (emb_injective prm)]
    intro h
    have := congrArg (fun t : R_121.T prm => t.coeff (ofAdd 1)) h
    simp [MonoidAlgebra.coeff_add] at this)

/-- The representation `S → End K`. -/
noncomputable abbrev ρ : R_121.S prm →+* AddMonoid.End (K prm) := rho prm (phi prm)

lemma ρ_smul_mm (a b : ℤ) (c : prm.k) (z : K prm) :
    ρ prm (c • mm prm a b) z = emb prm (Yc prm b c) *
      (((Xu prm (phi prm) ^ a : (AddMonoid.End (K prm))ˣ) : AddMonoid.End (K prm)) z) := by
  rw [smul_mm, ρ, rho_single]

lemma ρ_mm (a b : ℤ) (z : K prm) :
    ρ prm (mm prm a b) z = emb prm (Yc prm b 1) *
      (((Xu prm (phi prm) ^ a : (AddMonoid.End (K prm))ˣ) : AddMonoid.End (K prm)) z) := by
  rw [mm_eq, ρ, rho_single]

lemma X_zero (z : K prm) :
    (((Xu prm (phi prm) ^ (0 : ℤ) : (AddMonoid.End (K prm))ˣ) : AddMonoid.End (K prm)) z) = z := by
  rw [zpow_zero]; rfl

lemma emb_Yc_zero (c : prm.k) : emb prm (Yc prm 0 c) = kc prm c := by
  rw [kc, algebraMap_eq_Yc]

lemma emb_Yc_one (c : prm.k) : emb prm (Yc prm 1 c) = kc prm c * yK prm := by
  have := emb_Yc_nat prm 1 c
  simpa using this

lemma X_one (z : K prm) :
    (((Xu prm (phi prm) ^ (1 : ℤ) : (AddMonoid.End (K prm))ˣ) : AddMonoid.End (K prm)) z) =
      -(1 + yK prm) * (ofAdd (1 : ℤ)) • z := by
  rw [zpow_one, Xu_apply]; rfl

lemma X_neg_one (z : K prm) :
    (((Xu prm (phi prm) ^ (-1 : ℤ) : (AddMonoid.End (K prm))ˣ) : AddMonoid.End (K prm)) z) =
      (ofAdd (-1 : ℤ)) • ((-(1 + yK prm))⁻¹ * z) := by
  rw [zpow_neg_one, Xu_inv_apply]; rfl

lemma ρ_tS : ρ prm (tS prm) 1 = 0 := by
  rw [tS, map_add, map_add]
  change ρ prm (mm prm 0 0) 1 + ρ prm (mm prm 1 0) 1 + ρ prm (mm prm 0 1) 1 = 0
  rw [ρ_mm, ρ_mm, ρ_mm, X_one, emb_Yc_zero, emb_Yc_one]
  simp only [kc_one, one_mul, smul_one, mul_one, X_zero]
  ring

/-- `b̄ = σ·1`. -/
noncomputable abbrev bbar : K prm := ρ prm (sigS prm) 1

lemma bbar_eq : bbar prm = 1 + (-(1 + kc prm (prm.lam⁻¹) * yK prm))⁻¹ + (yK prm)⁻¹ := by
  rw [bbar, sigS, map_add, map_add]
  change ρ prm (mm prm 0 0) 1 + ρ prm (mm prm (-1) 0) 1 + ρ prm (mm prm 0 (-1)) 1 = _
  rw [ρ_mm, ρ_mm, ρ_mm, X_neg_one, emb_Yc_neg_one, emb_Yc_zero]
  simp [smul_neg, smul_add, inv_smul_yK]

omit prm in
lemma endAdd {M : Type*} [AddCommMonoid M] (f g : AddMonoid.End M) (z : M) :
    (f + g) z = f z + g z := rfl

lemma ρ_mul (a b : R_121.S prm) (z : K prm) : ρ prm (a * b) z = ρ prm a (ρ prm b z) := by
  rw [map_mul]; rfl

/-- `J ⊆ ann(b̄)`. -/
lemma ρ_bbar_of_mem {r v : R_121.S prm} (h : r * sigS prm = v * tS prm) :
    ρ prm r (bbar prm) = 0 := by
  rw [bbar, ← ρ_mul, h, ρ_mul, ρ_tS, map_zero]

lemma kc_lam_add_yK_ne_zero : kc prm prm.lam + yK prm ≠ 0 := by
  rw [← emb_Yc_zero, yK, ← map_add, map_ne_zero_iff _ (emb_injective prm)]
  intro h
  have := congrArg (fun t : R_121.T prm => t.coeff (ofAdd 0)) h
  simp [MonoidAlgebra.coeff_add, prm.lam_ne_zero] at this

lemma kc_inv (c : prm.k) : kc prm c⁻¹ = (kc prm c)⁻¹ :=
  map_inv₀ ((emb prm).comp (algebraMap prm.k (R_121.T prm))) c

lemma kc_mul (c d : prm.k) : kc prm (c * d) = kc prm c * kc prm d := by
  simp only [kc, map_mul]

lemma kc_add (c d : prm.k) : kc prm (c + d) = kc prm c + kc prm d := by
  simp only [kc, map_add]

lemma kc_pow (c : prm.k) (n : ℕ) : kc prm (c ^ n) = kc prm c ^ n := by
  simp only [kc, map_pow]

lemma emb_Yc_two (c : prm.k) : emb prm (Yc prm 2 c) = kc prm c * yK prm ^ 2 :=
  emb_Yc_nat prm 2 c

lemma emb_Yc_three (c : prm.k) : emb prm (Yc prm 3 c) = kc prm c * yK prm ^ 3 :=
  emb_Yc_nat prm 3 c

lemma emb_P : emb prm (P prm) = kc prm prm.lam + yK prm + yK prm ^ 2 := by
  rw [P, map_add, map_add, emb_Yc_zero, emb_Yc_one, emb_Yc_two, kc_one, one_mul, one_mul]

lemma emb_Q : emb prm (Q prm) = (kc prm prm.lam * yK prm ^ 2 + yK prm + 1) *
    (kc prm prm.lam + yK prm) := by
  rw [Q, map_add, map_add, map_add, emb_Yc_zero, emb_Yc_one, emb_Yc_two, emb_Yc_three, kc_add,
    kc_one, kc_add, kc_pow, kc_one]
  ring

lemma kc_lam_ne_zero : kc prm prm.lam ≠ 0 := kc_ne_zero prm prm.lam_ne_zero

lemma hb : bbar prm * (yK prm * (kc prm prm.lam + yK prm)) =
    kc prm prm.lam + yK prm + yK prm ^ 2 := by
  have h1 := kc_lam_add_yK_ne_zero prm
  have h2 := kc_lam_ne_zero prm
  have h3 := yK_ne_zero prm
  have h4 : -(1 + (kc prm prm.lam)⁻¹ * yK prm) ≠ 0 := by
    rw [neg_ne_zero]
    intro h
    apply h1
    field_simp at h
    linear_combination h
  rw [bbar_eq, kc_inv]
  field_simp
  ring

/-- `x·b̄`. -/
noncomputable abbrev xbbar : K prm := ρ prm (mm prm 1 0) (bbar prm)

lemma hXb : xbbar prm * (kc prm prm.lam * yK prm) =
    -(kc prm prm.lam * yK prm ^ 2 + yK prm + 1) := by
  have h2 := kc_lam_ne_zero prm
  have h3 := yK_ne_zero prm
  have h5 : -(1 + yK prm) ≠ 0 := (phi prm).ne_zero
  have h6 : 1 + yK prm ≠ 0 := fun h => h5 (by rw [h, neg_zero])
  rw [xbbar, ρ_mm, X_one, emb_Yc_zero, kc_one, one_mul, bbar_eq]
  simp only [smul_add, smul_inv'', smul_neg, smul_one, smul_mul', smul_kc, smul_yK, zpow_one,
    kc_inv]
  rw [show (kc prm prm.lam)⁻¹ * (kc prm prm.lam * yK prm) = yK prm by field_simp]
  field_simp
  ring

/-- **Width-`≤ 1` elements of `ann(b̄)`**: `λ c₀ P = c₁ Q'`. -/
lemma rel_of_ann (c0 c1 : R_121.T prm)
    (h : ρ prm (single (ofAdd 0) c0 + single (ofAdd 1) c1) (bbar prm) = 0) :
    algebraMap prm.k (R_121.T prm) prm.lam * c0 * P prm = c1 * Q prm := by
  apply emb_injective prm
  have h' : emb prm c0 * bbar prm + emb prm c1 * xbbar prm = 0 := by
    rw [xbbar, ρ_mm, X_one, emb_Yc_zero, kc_one, one_mul, ← X_one]
    have e0 := rho_single prm (phi prm) 0 c0 (bbar prm)
    have e1 := rho_single prm (phi prm) 1 c1 (bbar prm)
    rw [X_zero] at e0
    rw [← e0, ← e1]
    rw [map_add, endAdd] at h
    exact h
  rw [map_mul, map_mul, map_mul, emb_P, emb_Q]
  linear_combination (kc prm prm.lam * yK prm * (kc prm prm.lam + yK prm)) * h' -
    (kc prm prm.lam * emb prm c0) * hb prm - (emb prm c1 * (kc prm prm.lam + yK prm)) * hXb prm

/-! ## `T`-level algebra -/

/-- Scalars in `T`. -/
noncomputable abbrev aT (c : prm.k) : R_121.T prm := algebraMap prm.k (R_121.T prm) c

/-- `y ∈ T`. -/
noncomputable abbrev yT : R_121.T prm := Yc prm 1 1

lemma Yc_zero' (c : prm.k) : Yc prm 0 c = aT prm c := (algebraMap_eq_Yc prm c).symm

lemma Yc_one' (c : prm.k) : Yc prm 1 c = aT prm c * yT prm := by
  have := Yc_nat prm 1 c
  rw [Nat.cast_one, pow_one] at this
  exact this

lemma Yc_two' (c : prm.k) : Yc prm 2 c = aT prm c * yT prm ^ 2 := Yc_nat prm 2 c

lemma Yc_three' (c : prm.k) : Yc prm 3 c = aT prm c * yT prm ^ 3 := Yc_nat prm 3 c

lemma P_T : P prm = aT prm prm.lam + yT prm + yT prm ^ 2 := by
  rw [P, Yc_zero', Yc_one', Yc_two']
  simp only [aT, map_one, one_mul]

lemma Q_T : Q prm = aT prm prm.lam + (aT prm prm.lam + 1) * yT prm +
    (aT prm prm.lam ^ 2 + 1) * yT prm ^ 2 + aT prm prm.lam * yT prm ^ 3 := by
  rw [Q, Yc_zero', Yc_one', Yc_two', Yc_three']
  simp only [aT, map_add, map_pow, map_one]

lemma lP_T : lP prm = aT prm prm.lam * P prm := by
  rw [lP, P_T, Yc_zero', Yc_one', Yc_two']
  simp only [aT, map_pow]
  ring

lemma two_T : (2 : R_121.T prm) = 0 := by
  have : (2 : R_121.T prm) = algebraMap prm.k (R_121.T prm) 2 := (map_ofNat _ 2).symm
  rw [this, CharTwo.two_eq_zero, map_zero]

lemma aT_ne_zero {c : prm.k} (hc : c ≠ 0) : aT prm c ≠ 0 := by
  rw [← Yc_zero']; exact MonoidAlgebra.single_ne_zero.mpr hc

lemma P_ne_zero : P prm ≠ 0 := by
  intro h
  have := congrArg (fun t : R_121.T prm => t.coeff (ofAdd 0)) h
  simp [P, MonoidAlgebra.coeff_add, prm.lam_ne_zero] at this

/-- `s'P + Q' = λ³ + λ²` in `T` (characteristic `2`). -/
lemma bezout_T : (aT prm (prm.lam ^ 2 + prm.lam + 1) + aT prm prm.lam * yT prm) * P prm + Q prm =
    aT prm prm.lam ^ 3 + aT prm prm.lam ^ 2 := by
  rw [P_T, Q_T]
  simp only [aT, map_add, map_pow, map_one]
  linear_combination (aT prm prm.lam + (aT prm prm.lam ^ 2 + aT prm prm.lam + 1) * yT prm +
    (aT prm prm.lam ^ 2 + aT prm prm.lam + 1) * yT prm ^ 2 + aT prm prm.lam * yT prm ^ 3) *
      two_T prm

lemma single_zero_mul_g1 (e : R_121.T prm) :
    single (ofAdd 0) e * g1 prm = single (ofAdd 0) (e * Q prm) + single (ofAdd 1) (e * lP prm) := by
  rw [g1, mul_add, single_mul_single, single_mul_single, ofAdd_zero, one_mul, one_mul, one_smul,
    one_smul]

/-- **The width-`≤ 1` part of `ann(b̄)` is `T g₁`.** -/
lemma exists_mul_g1 (c0 c1 : R_121.T prm)
    (h : aT prm prm.lam * c0 * P prm = c1 * Q prm) :
    ∃ e : R_121.T prm, single (ofAdd 0) c0 + single (ofAdd 1) c1 = single (ofAdd 0) e * g1 prm := by
  have hl := prm.lam_ne_zero
  have hc : prm.lam ^ 3 + prm.lam ^ 2 ≠ 0 := by
    intro h0
    have h1 : prm.lam ^ 2 * (prm.lam + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp h1 with h1 | h1
    · exact hl (pow_eq_zero_iff (by norm_num) |>.mp h1)
    · exact prm.lam_not_root_of_unity 1 one_pos (by
        rw [pow_one]; linear_combination h1 - (CharTwo.two_eq_zero : (2 : prm.k) = 0))
  set a := aT prm prm.lam with ha
  set s' := aT prm (prm.lam ^ 2 + prm.lam + 1) + a * yT prm
  set u := aT prm (prm.lam ^ 3 + prm.lam ^ 2)⁻¹
  have hu : u * (a ^ 3 + a ^ 2) = 1 := by
    rw [ha, ← map_pow, ← map_pow, ← map_add, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have hai : aT prm prm.lam⁻¹ * a = 1 := by rw [ha, ← map_mul, inv_mul_cancel₀ hl, map_one]
  refine ⟨aT prm prm.lam⁻¹ * u * (c1 * s' + a * c0), ?_⟩
  have hc1 : c1 = aT prm prm.lam⁻¹ * u * (c1 * s' + a * c0) * lP prm := by
    rw [lP_T, ← ha]
    have hb := bezout_T prm
    rw [← ha] at hb
    linear_combination (-(c1 * u)) * hb + (-(u)) * h + (-c1) * hu +
      (-(u * (c1 * s' + a * c0) * P prm)) * hai
  have hc0 : c0 = aT prm prm.lam⁻¹ * u * (c1 * s' + a * c0) * Q prm := by
    have hne : a * P prm ≠ 0 := mul_ne_zero (aT_ne_zero prm hl) (P_ne_zero prm)
    apply mul_left_cancel₀ hne
    have : a * P prm * c0 = c1 * Q prm := by rw [← h]; ring
    rw [this]
    conv_lhs => rw [hc1]
    rw [lP_T, ← ha]
    ring
  rw [single_zero_mul_g1, ← hc0, ← hc1]

/-! ## Widths -/

lemma coeff_single_ofAdd (m n : ℤ) (t : R_121.T prm) :
    (single (ofAdd m) t : R_121.S prm).coeff (ofAdd n) = if m = n then t else 0 := by
  classical
  simp only [coeff_single, Finsupp.single_apply, ofAdd.injective.eq_iff]

/-- A width-`≤ 1` element is a two-term sum. -/
lemma eq_two_terms (s : R_121.S prm)
    (h : SkewLaurent.deg (ι prm s) ≤ SkewLaurent.ord (ι prm s) + 1) :
    s = single (ofAdd (SkewLaurent.ord (ι prm s)))
          (s.coeff (ofAdd (SkewLaurent.ord (ι prm s)))) +
        single (ofAdd (SkewLaurent.ord (ι prm s) + 1))
          (s.coeff (ofAdd (SkewLaurent.ord (ι prm s) + 1))) := by
  set d := SkewLaurent.ord (ι prm s)
  apply SkewMonoidAlgebra.ext
  intro g
  rw [← ofAdd_toAdd g, coeff_add, Finsupp.add_apply, coeff_single_ofAdd, coeff_single_ofAdd]
  by_cases h0 : d = toAdd g
  · rw [ite_eq_left h0, ite_eq_right (by omega), add_zero, h0]
  · by_cases h1 : d + 1 = toAdd g
    · rw [ite_eq_right h0, ite_eq_left h1, zero_add, h1]
    · rw [ite_eq_right h0, ite_eq_right h1, add_zero]
      by_contra hne
      have hcf : SkewLaurent.cf (ι prm s) (toAdd g) ≠ 0 := by
        rwa [ne_eq, ← coeff_eq_zero_iff]
      have := SkewLaurent.ord_le hcf
      have := SkewLaurent.le_deg hcf
      omega

omit prm in
lemma ord_deg_eq {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℤ) F]
    (f : SkewLaurent F) (a b : ℤ)
    (hsupp : ∀ n, SkewLaurent.cf f n ≠ 0 → a ≤ n ∧ n ≤ b) (ha : SkewLaurent.cf f a ≠ 0)
    (hb : SkewLaurent.cf f b ≠ 0) : SkewLaurent.ord f = a ∧ SkewLaurent.deg f = b := by
  have hf : f ≠ 0 := by rintro rfl; simp at ha
  refine ⟨le_antisymm (SkewLaurent.ord_le ha) ((hsupp _ (SkewLaurent.cf_ord_ne_zero hf)).1),
    le_antisymm ((hsupp _ (SkewLaurent.cf_deg_ne_zero hf)).2) (SkewLaurent.le_deg hb)⟩

lemma Q_ne_zero : Q prm ≠ 0 := by
  intro h
  have := congrArg (fun t : R_121.T prm => t.coeff (ofAdd 0)) h
  simp [Q, MonoidAlgebra.coeff_add, prm.lam_ne_zero] at this

lemma lP_ne_zero : lP prm ≠ 0 := by
  intro h
  have := congrArg (fun t : R_121.T prm => t.coeff (ofAdd 0)) h
  simp [lP, MonoidAlgebra.coeff_add, prm.lam_ne_zero] at this

lemma F0_ne_zero : F0 prm ≠ 0 := by
  intro h
  have := congrArg (fun t : R_121.T prm => t.coeff (ofAdd 0)) h
  simp [F0, MonoidAlgebra.coeff_add, prm.lam_ne_zero] at this

lemma F2_ne_zero : F2 prm ≠ 0 := by
  intro h
  have := congrArg (fun t : R_121.T prm => t.coeff (ofAdd 0)) h
  simp [F2, MonoidAlgebra.coeff_add, prm.lam_ne_zero] at this

lemma g1_coeff (n : ℤ) : (g1 prm).coeff (ofAdd n) =
    (if 0 = n then Q prm else 0) + (if 1 = n then lP prm else 0) := by
  rw [g1, coeff_add, Finsupp.add_apply, ← ofAdd_zero, coeff_single_ofAdd, coeff_single_ofAdd]

lemma r2_coeff (n : ℤ) : (r2 prm).coeff (ofAdd n) =
    (if 0 = n then F0 prm else 0) + (if 2 = n then F2 prm else 0) := by
  rw [r2, coeff_add, Finsupp.add_apply, ← ofAdd_zero, coeff_single_ofAdd, coeff_single_ofAdd]

lemma ord_deg_g1 : SkewLaurent.ord (ι prm (g1 prm)) = 0 ∧ SkewLaurent.deg (ι prm (g1 prm)) = 1 := by
  apply ord_deg_eq
  · intro n hn
    rw [cf_ι, g1_coeff] at hn
    by_contra hc
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, map_zero] at hn
    exact hn rfl
  · rw [cf_ι, g1_coeff, ite_eq_left rfl, ite_eq_right (by omega), add_zero, ne_eq,
      map_eq_zero_iff _ (emb_injective prm)]
    exact Q_ne_zero prm
  · rw [cf_ι, g1_coeff, ite_eq_right (by omega), ite_eq_left rfl, zero_add, ne_eq,
      map_eq_zero_iff _ (emb_injective prm)]
    exact lP_ne_zero prm

lemma ord_deg_r2 : SkewLaurent.ord (ι prm (r2 prm)) = 0 ∧ SkewLaurent.deg (ι prm (r2 prm)) = 2 := by
  apply ord_deg_eq
  · intro n hn
    rw [cf_ι, r2_coeff] at hn
    by_contra hc
    have h0 : ¬ (0 : ℤ) = n := fun h => hc ⟨by omega, by omega⟩
    have h2 : ¬ (2 : ℤ) = n := fun h => hc ⟨by omega, by omega⟩
    rw [ite_eq_right h0, ite_eq_right h2, add_zero, map_zero] at hn
    exact hn rfl
  · rw [cf_ι, r2_coeff, ite_eq_left rfl, ite_eq_right (by omega), add_zero, ne_eq,
      map_eq_zero_iff _ (emb_injective prm)]
    exact F0_ne_zero prm
  · rw [cf_ι, r2_coeff, ite_eq_right (by omega), ite_eq_left rfl, zero_add, ne_eq,
      map_eq_zero_iff _ (emb_injective prm)]
    exact F2_ne_zero prm

lemma g1_ne_zero : g1 prm ≠ 0 := by
  intro h
  have hz := congrArg (fun s => s.coeff (ofAdd 0)) h
  simp only [g1_coeff, ite_true, (by decide : ¬ ((1 : ℤ) = 0)), ite_false, add_zero] at hz
  exact Q_ne_zero prm hz

lemma r2_ne_zero : r2 prm ≠ 0 := by
  intro h
  have hz := congrArg (fun s => s.coeff (ofAdd 0)) h
  simp only [r2_coeff, ite_true, (by decide : ¬ ((2 : ℤ) = 0)), ite_false, add_zero] at hz
  exact F0_ne_zero prm hz

/-! ## `r₂ ∉ S g₁` -/

lemma single_mul_single_ofAdd (a b : ℤ) (t t' : R_121.T prm) :
    (single (ofAdd a) t : R_121.S prm) * single (ofAdd b) t'
      = single (ofAdd (a + b)) (t * ((ofAdd a) • t')) := by
  rw [single_mul_single, ofAdd_add]

/-- The `x²`-coefficient obstruction: `λ²P = s₁ σ(λP)` is impossible in `T`. -/
lemma no_root_div (s1 : R_121.T prm) (h : F2 prm = s1 * ((ofAdd (1 : ℤ)) • lP prm)) : False := by
  have hl : prm.lam ≠ 0 := prm.lam_ne_zero
  set L : AlgebraicClosure prm.k := algebraMap prm.k (AlgebraicClosure prm.k) prm.lam with hLdef
  have hinj : Function.Injective (algebraMap prm.k (AlgebraicClosure prm.k)) :=
    (algebraMap prm.k (AlgebraicClosure prm.k)).injective
  have hL : L ≠ 0 := by rw [hLdef, map_ne_zero_iff _ hinj]; exact hl
  have hL1 : L ≠ 1 := by
    rw [hLdef, ← map_one (algebraMap prm.k (AlgebraicClosure prm.k)), ne_eq, hinj.eq_iff]
    intro h1
    exact prm.lam_not_root_of_unity 1 one_pos (by rw [pow_one, h1])
  have h2 : (2 : AlgebraicClosure prm.k) = 0 := by
    have := congrArg (algebraMap prm.k (AlgebraicClosure prm.k))
      (CharTwo.two_eq_zero : (2 : prm.k) = 0)
    rwa [map_ofNat, map_zero] at this
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root
    (Polynomial.C L * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X + Polynomial.C 1)
    (by rw [Polynomial.degree_quadratic hL]; decide)
  have hb : L * r ^ 2 + r + 1 = 0 := by
    simpa [Polynomial.IsRoot] using hr
  have hr0 : r ≠ 0 := by rintro rfl; simp at hb
  let ev : R_121.T prm →ₐ[prm.k] AlgebraicClosure prm.k :=
    MonoidAlgebra.lift prm.k (AlgebraicClosure prm.k) (Multiplicative ℤ)
      ((Units.coeHom (AlgebraicClosure prm.k)).comp
        (zpowersHom (AlgebraicClosure prm.k)ˣ (Units.mk0 r hr0)))
  have hev : ∀ (b : ℕ) (c : prm.k), ev (Yc prm b c) =
      algebraMap prm.k (AlgebraicClosure prm.k) c * r ^ b := by
    intro b c
    simp [ev, Yc, MonoidAlgebra.lift_single, Algebra.smul_def]
  have hev0 : ∀ c, ev (Yc prm 0 c) = algebraMap prm.k (AlgebraicClosure prm.k) c := by
    intro c; simpa using hev 0 c
  have hev1 : ∀ c, ev (Yc prm 1 c) = algebraMap prm.k (AlgebraicClosure prm.k) c * r := by
    intro c; simpa using hev 1 c
  have hev2 : ∀ c, ev (Yc prm 2 c) = algebraMap prm.k (AlgebraicClosure prm.k) c * r ^ 2 := by
    intro c; simpa using hev 2 c
  have hσ : (ofAdd (1 : ℤ)) • lP prm =
      Yc prm 0 (prm.lam ^ 2) + Yc prm 1 (prm.lam ^ 2) + Yc prm 2 (prm.lam ^ 3) := by
    rw [lP, smul_add, smul_add, smul_Yc, smul_Yc, smul_Yc]
    congr 2 <;> [congr 1; skip; skip] <;> simp [pow_succ, mul_assoc]
  have he := congrArg ev h
  rw [map_mul, hσ, F2] at he
  simp only [map_add, hev0, hev1, hev2, map_pow] at he
  rw [← hLdef] at he
  have ha : r ^ 2 + r + L = 0 := by
    have hz : L ^ 2 * (r ^ 2 + r + L) = 0 := by
      linear_combination he + ev s1 * L ^ 2 * hb
    rcases mul_eq_zero.mp hz with hz | hz
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp hz) hL
    · exact hz
  have e1 : (L - 1) * (r + L + 1) = 0 := by linear_combination L * ha - hb
  have e2 : r + L + 1 = 0 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hL1)
  have e3 : L ^ 2 = 0 := by linear_combination ha - (r - L) * e2 - L * h2
  exact hL (pow_eq_zero_iff (by norm_num) |>.mp e3)

/-- **`r₂ ∉ S g₁`.** -/
lemma r2_not_mem : ¬ ∃ s, r2 prm = s * g1 prm := by
  rintro ⟨s, hs⟩
  have hs0 : s ≠ 0 := by rintro rfl; exact r2_ne_zero prm (by rw [hs, zero_mul])
  have hι := congrArg (ι prm) hs
  rw [map_mul] at hι
  have hord := SkewLaurent.ord_mul (ι_ne_zero prm hs0) (ι_ne_zero prm (g1_ne_zero prm))
  have hdeg := SkewLaurent.deg_mul (ι_ne_zero prm hs0) (ι_ne_zero prm (g1_ne_zero prm))
  rw [← hι, (ord_deg_r2 prm).1, (ord_deg_g1 prm).1] at hord
  rw [← hι, (ord_deg_r2 prm).2, (ord_deg_g1 prm).2] at hdeg
  have hdec := eq_two_terms prm s (by omega)
  rw [show SkewLaurent.ord (ι prm s) = 0 by omega, zero_add] at hdec
  have h2 := congrArg (fun z : R_121.S prm => z.coeff (ofAdd 2)) hs
  rw [hdec, g1, ← ofAdd_zero, add_mul, mul_add, mul_add, single_mul_single_ofAdd,
    single_mul_single_ofAdd, single_mul_single_ofAdd, single_mul_single_ofAdd, r2_coeff,
    coeff_add, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    coeff_single_ofAdd, coeff_single_ofAdd, coeff_single_ofAdd, coeff_single_ofAdd] at h2
  norm_num at h2
  exact no_root_div prm _ h2

/-- **`J = {r : rσ ∈ St}` is not a principal left ideal.** -/
theorem not_principal :
    ¬ ∃ g : R_121.S prm, ∀ r, (∃ v, r * sigS prm = v * tS prm) ↔ ∃ s, r = s * g := by
  rintro ⟨g, hg⟩
  obtain ⟨s1, hs1⟩ := (hg (g1 prm)).1 ⟨_, g1_mem prm⟩
  obtain ⟨s2, hs2⟩ := (hg (r2 prm)).1 ⟨_, r2_mem prm⟩
  obtain ⟨v, hv⟩ := (hg g).2 ⟨1, (one_mul g).symm⟩
  have hgJ := ρ_bbar_of_mem prm hv
  have hg0 : g ≠ 0 := by rintro rfl; exact g1_ne_zero prm (by rw [hs1, mul_zero])
  have hs10 : s1 ≠ 0 := by rintro rfl; exact g1_ne_zero prm (by rw [hs1, zero_mul])
  have hι := congrArg (ι prm) hs1
  rw [map_mul] at hι
  have hord := SkewLaurent.ord_mul (ι_ne_zero prm hs10) (ι_ne_zero prm hg0)
  have hdeg := SkewLaurent.deg_mul (ι_ne_zero prm hs10) (ι_ne_zero prm hg0)
  rw [← hι, (ord_deg_g1 prm).1] at hord
  rw [← hι, (ord_deg_g1 prm).2] at hdeg
  have h1 := SkewLaurent.ord_le_deg (ι_ne_zero prm hs10)
  have h2 := SkewLaurent.ord_le_deg (ι_ne_zero prm hg0)
  have hdec := eq_two_terms prm g (by omega)
  set d := SkewLaurent.ord (ι prm g)
  set c0 := g.coeff (ofAdd d)
  set c1 := g.coeff (ofAdd (d + 1))
  -- shift to degree `0`
  set g' : R_121.S prm := single (ofAdd (-d)) 1 * g with hg'
  have hg'eq : g' = single (ofAdd 0) ((ofAdd (-d)) • c0) + single (ofAdd 1) ((ofAdd (-d)) • c1) := by
    rw [hg', hdec, mul_add, single_mul_single_ofAdd, single_mul_single_ofAdd, one_mul, one_mul,
      neg_add_cancel, neg_add_cancel_left]
  have hann : ρ prm g' (bbar prm) = 0 := by rw [hg', ρ_mul, hgJ, map_zero]
  rw [hg'eq] at hann
  obtain ⟨e, he⟩ := exists_mul_g1 prm _ _ (rel_of_ann prm _ _ hann)
  have hgg : g = single (ofAdd d) 1 * g' := by
    rw [hg', ← mul_assoc, single_mul_single_ofAdd, add_neg_cancel, ofAdd_zero, smul_one, mul_one,
      single_one_one, one_mul]
  apply r2_not_mem prm
  refine ⟨s2 * single (ofAdd d) 1 * single (ofAdd 0) e, ?_⟩
  rw [hs2, hgg, hg'eq, he]
  simp only [mul_assoc]

/-! ## From `R` to `J` -/

/-- `R = S ∗ {1, h}` as a skew monoid algebra. -/
abbrev RR : Type u := SkewMonoidAlgebra (R_121.S prm) (Multiplicative (ZMod 2))

/-- `E(w) = w(1 + h)`. -/
noncomputable def E (w : R_121.S prm) : RR prm := single 1 w + single hTwo w

lemma two_S : (2 : R_121.S prm) = 0 := by
  have : (2 : R_121.S prm) = algebraMap prm.k (R_121.S prm) 2 := (map_ofNat _ 2).symm
  rw [this, CharTwo.two_eq_zero, map_zero]

lemma smul_hTwo (s : R_121.S prm) : hTwo • s = R_121.hInv prm s := smul_h prm s

lemma mul_E (a b w : R_121.S prm) :
    (single 1 a + single hTwo b : RR prm) * E prm w = E prm (a * w + b * R_121.hInv prm w) := by
  rw [E, E, add_mul, mul_add, mul_add, single_mul_single, single_mul_single, single_mul_single,
    single_mul_single, hTwo_mul_hTwo, one_mul, one_mul, mul_one]
  simp only [one_smul, smul_hTwo, single_add]
  abel

lemma single_one_mul_E (a w : R_121.S prm) :
    (single 1 a : RR prm) * E prm w = E prm (a * w) := by
  have := mul_E prm a 0 w
  rwa [single_zero, add_zero, zero_mul, add_zero] at this

lemma E_eq_zero {w : R_121.S prm} (h : E prm w = 0) : w = 0 := by
  have := congrArg (fun z : RR prm => z.coeff 1) h
  simp only [E, coeff_add, coeff_single, Finsupp.add_apply, Finsupp.single_apply,
    one_ne_hTwo.symm, ite_true, ite_false, add_zero, coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply] at this
  exact this

lemma E_zero : E prm 0 = 0 := by simp [E]

lemma E_mul_E : E prm 1 * E prm 1 = 0 := by
  have := mul_E prm 1 1 1
  rw [show (single 1 1 + single hTwo 1 : RR prm) = E prm 1 from rfl] at this
  rw [this, (R_121.hInv prm).map_one, mul_one, one_add_one_eq_two, two_S, E_zero]

lemma coeff_single_one_mul (s : R_121.S prm) (X : RR prm) :
    ((single 1 s : RR prm) * X).coeff 1 = s * X.coeff 1 := by
  conv_lhs => rw [decompTwo X]
  rw [mul_add, single_mul_single, single_mul_single, one_mul, one_mul, one_smul, one_smul,
    coeff_add, Finsupp.add_apply, coeff_single, coeff_single, Finsupp.single_apply,
    Finsupp.single_apply, ite_eq_left rfl, ite_eq_right one_ne_hTwo.symm, add_zero]

lemma decomp_coeff (z : RR prm) : z = single 1 (z.coeff 1) + single hTwo (z.coeff hTwo) :=
  decompTwo z

lemma mul_E' (z : RR prm) (w : R_121.S prm) :
    z * E prm w = E prm (z.coeff 1 * w + z.coeff hTwo * R_121.hInv prm w) := by
  have := mul_E prm (z.coeff 1) (z.coeff hTwo) w
  rwa [← decomp_coeff] at this

lemma neg_eq_self_S (a : R_121.S prm) : -a = a := by
  rw [neg_eq_iff_add_eq_zero, ← two_mul, two_S, zero_mul]

/-- The kernel of `· E(1)` is `S E(1)`. -/
lemma eq_of_mul_E_one {z : RR prm} (h : z * E prm 1 = 0) : z = single 1 (z.coeff 1) * E prm 1 := by
  rw [mul_E', (R_121.hInv prm).map_one, mul_one, mul_one] at h
  have h0 := E_eq_zero prm h
  have h1 : z.coeff hTwo = z.coeff 1 := by
    rw [eq_neg_of_add_eq_zero_right h0, neg_eq_self_S]
  rw [single_one_mul_E, mul_one, E]
  conv_lhs => rw [decomp_coeff prm z, h1]

/-- **`R_121` is not a left UGP ring.** -/
theorem not_P_157_left_RR : ¬ P_157.left (RR prm) := by
  intro hU
  obtain ⟨α, β, hαβ⟩ := exists_bezout prm
  have hset : {x : RR prm | ∃ r : RR prm, x = r * E prm (sigS prm)} =
      {x : RR prm | ∃ r : RR prm, x = r * E prm 1} := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * single 1 (sigS prm), by rw [mul_assoc, single_one_mul_E, mul_one]⟩
    · rintro ⟨r, rfl⟩
      refine ⟨r * (single 1 α + single hTwo β), ?_⟩
      rw [mul_assoc, mul_E, hInv_sigS, hαβ]
  obtain ⟨u, hu, hau⟩ := hU _ _ hset
  obtain ⟨U, rfl⟩ := hu
  obtain ⟨w, hw⟩ : ∃ w : RR prm, w = ((U⁻¹ : (RR prm)ˣ) : RR prm) := ⟨_, rfl⟩
  have hUw : (U : RR prm) * w = 1 := by rw [hw, Units.mul_inv]
  have hwU : w * (U : RR prm) = 1 := by rw [hw, Units.inv_mul]
  apply not_principal prm
  refine ⟨(E prm 1 * w).coeff 1, fun r => ⟨?_, ?_⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨z, hzdef⟩ : ∃ z : RR prm, z = single 1 r + single hTwo v := ⟨_, rfl⟩
    have hz : z * E prm (sigS prm) = 0 := by
      rw [hzdef, mul_E, hInv_sigS, hv, ← two_mul, two_S, zero_mul, E_zero]
    rw [hau, ← mul_assoc] at hz
    have hzU := eq_of_mul_E_one prm hz
    obtain ⟨c, hc⟩ : ∃ c, c = (z * U).coeff 1 := ⟨_, rfl⟩
    rw [← hc] at hzU
    refine ⟨c, ?_⟩
    have hzz : z = single 1 c * E prm 1 * w := by
      rw [← hzU, mul_assoc, hUw, mul_one]
    have hr : r = z.coeff 1 := by
      rw [hzdef, coeff_add, Finsupp.add_apply, coeff_single, coeff_single, Finsupp.single_apply,
        Finsupp.single_apply, ite_eq_left rfl, ite_eq_right one_ne_hTwo.symm, add_zero]
    rw [hr, hzz, mul_assoc, coeff_single_one_mul]
  · rintro ⟨s, rfl⟩
    obtain ⟨z, hzdef⟩ : ∃ z : RR prm, z = single 1 s * E prm 1 * w := ⟨_, rfl⟩
    have hz : z * E prm (sigS prm) = 0 := by
      rw [hau, hzdef, mul_assoc, mul_assoc, ← mul_assoc w, hwU, one_mul, E_mul_E, mul_zero]
    rw [mul_E', hInv_sigS] at hz
    have h0 := E_eq_zero prm hz
    refine ⟨z.coeff hTwo, ?_⟩
    have hzc : z.coeff 1 = s * (E prm 1 * w).coeff 1 := by
      rw [hzdef, mul_assoc, coeff_single_one_mul]
    rw [← hzc, eq_neg_of_add_eq_zero_left h0, neg_eq_self_S]

end R_121.UGP

/-- **`RING_000121` is not a left UGP ring** (`PROP_000157`). -/
@[dart_ring_property]
theorem not_P_157_left_R_121 (prm : R_121.Param.{u}) : ¬ P_157.left (R_121 prm) :=
  R_121.UGP.not_P_157_left_RR prm

/-- **`RING_000121` is not a right UGP ring**: it has an involution (`P_163_R_121`). -/
@[dart_ring_property]
theorem not_P_157_right_R_121 (prm : R_121.Param.{u}) : ¬ P_157.right (R_121 prm) := by
  intro h
  obtain ⟨_⟩ := P_163_R_121 prm
  exact not_P_157_left_R_121 prm (P_157.well_defined (starRingEquiv (R := R_121 prm)).symm h)

end DartLean
