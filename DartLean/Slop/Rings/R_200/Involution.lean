module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_200.AntiAut
public import Mathlib.Algebra.Category.Grp.Injective

@[expose] public noncomputable section

/-! # `RING_000200`: when `twist ∘ exp(-Δ)` is an involution

For twist data `(σ, θ)`
(`TwistData`), `ε = twist σ θ` satisfies `ε Δ = θ(p₁⁻¹) θ(q₁⁻¹) Δ ε = -Δ ε`, so
`ε ∘ exp(-Δ) = exp(Δ) ∘ ε` (`twist_expDN`) and `φ² = ε²` for `φ = ε ∘ exp(-Δ)` (`phi_phi`).  If
`σ² = id` and `θ(g) σ(θ(g)) = 1` then `ε² = id`, and `φ` is an involution of `A`
(`starRingOfTwist`, `P_163_R_200_of_twistData`).  Such data needs a semilinear `σ` (complex
conjugation for `K = F(i)`, `F` real closed — Artin–Schreier): a `K`-linear `θ` cannot work. -/

namespace DartLean.R_200

open HahnSeries Finset SummableFamily

section

variable {F : Type*} [Field F] [IsAlgClosed F]

/-- In an algebraically closed field, `Additive Fˣ` is divisible. -/
@[instance_reducible]
def divisibleUnits : DivisibleBy (Additive Fˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
    have hn' : 0 < n.natAbs := Int.natAbs_pos.2 hn
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul x : Fˣ) : F) hn'
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn'.ne'] at hz
      exact (Additive.toMul x).ne_zero hz.symm
    have hzx : Units.mk0 z hz0 ^ n.natAbs = Additive.toMul x := Units.ext (by simpa using hz)
    rcases Int.natAbs_eq n with h | h
    · refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
      change Additive.ofMul (Units.mk0 z hz0 ^ n) = x
      rw [h, zpow_natCast, hzx]
      rfl
    · refine ⟨Additive.ofMul (Units.mk0 z hz0)⁻¹, ?_⟩
      change Additive.ofMul ((Units.mk0 z hz0)⁻¹ ^ n) = x
      rw [h, zpow_neg, zpow_natCast, inv_pow, inv_inv, hzx]
      rfl

/-- A character `χ : ℚ → Fˣ` with prescribed `χ(1) = a` (`Fˣ` is divisible, hence injective). -/
theorem exists_char (a : Fˣ) :
    ∃ χ : ℚ →+ Additive Fˣ, χ 1 = Additive.ofMul a := by
  let := divisibleUnits (F := F)
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Fˣ)).extension_property_addMonoidHom
    (Int.castAddHom ℚ) Int.cast_injective (zmultiplesHom (Additive Fˣ) (Additive.ofMul a))
  refine ⟨h, ?_⟩
  have := DFunLike.congr_fun hh 1
  simpa using this

end

variable {F : Type*} [Field F] [CharZero F]

section

variable {σ : F →+* F} {θ : Γ → F}

theorem twist_Dl_pow (hθ : ∀ g h, θ (g + h) = θ g * θ h) (hgen : ∀ j, 2 ≤ j → θ (-gen j) = 1)
    (m k : ℕ) (v : F⟦Γ⟧) :
    twist σ θ ((Dl F m ^ k) v) = (tw θ false * tw θ true) ^ k • (Dl F m ^ k) (twist σ θ v) := by
  rw [Dl_pow, mul_apply_eq_comp, mul_apply_eq_comp, twist_DN_pow hθ hgen,
    twist_DN_pow hθ hgen, map_smul, smul_smul, mul_pow, mul_comm]

/-- `ε ∘ exp(cΔ) = exp(σ(c) θ(p₁⁻¹) θ(q₁⁻¹) Δ) ∘ ε`. -/
theorem twist_expDN (hθ : ∀ g h, θ (g + h) = θ g * θ h) (hgen : ∀ j, 2 ≤ j → θ (-gen j) = 1)
    (m : ℕ) (c : F) (v : F⟦Γ⟧) :
    twist σ θ (expDN m c v) = expDN m (σ c * (tw θ false * tw θ true)) (twist σ θ v) := by
  rw [expDN, twist_hsum, expDN]
  refine hsum_congr fun k => ?_
  change twist σ θ (expTerm F m c v k) = expTerm F m _ (twist σ θ v) k
  rw [expTerm, expTerm, twist_smul, twist_Dl_pow hθ hgen, smul_smul]
  congr 1
  simp only [map_mul, map_pow, map_inv₀, map_natCast]
  ring

omit [CharZero F] in
theorem twist_twist (u : F⟦Γ⟧) :
    twist σ θ (twist σ θ u) = twist (σ.comp σ) (fun g => θ g * σ (θ g)) u := by
  ext g
  simp only [coeff_twist, map_mul, RingHom.coe_comp, Function.comp_apply]
  ring

end

/-- `φ² = ε²` on `A`. -/
theorem phi_phi (d : TwistData F) {u : F⟦Γ⟧} (hu : u ∈ Asub F) :
    phi (d.σ : F →+* F) d.θ (phi (d.σ : F →+* F) d.θ u) =
      twist (d.σ : F →+* F) d.θ (twist (d.σ : F →+* F) d.θ u) := by
  obtain ⟨m, n, hn, hu⟩ := hu
  have hn' := hn.ne'
  have h1 := twist_expDN (σ := (d.σ : F →+* F)) d.map_add d.gen m 1
    (expDN m (-1) u)
  rw [map_one, one_mul, d.tw_mul] at h1
  rw [phi, expD_eq_expDN hn' (phi_support hn' hu), phi, expD_eq_expDN hn' hu, ← h1, expDN_expDN,
    add_neg_cancel, expDN_zero]

/-- An involutive twist gives an involution `a ↦ φ(a)` of Makar-Limanov's `A`. -/
@[instance_reducible]
def starRingOfTwist (d : TwistData F) (hσ : ∀ r, d.σ (d.σ r) = r)
    (hθ : ∀ g, d.θ g * d.σ (d.θ g) = 1) : StarRing (MLA F) where
  star a := (antiEquiv d a).unop
  star_involutive a := by
    apply Subtype.ext
    change phi (d.σ : F →+* F) d.θ (phi (d.σ : F →+* F) d.θ a.val) = a.val
    rw [phi_phi d a.property, twist_twist]
    ext g
    simp [hσ, hθ]
  star_mul a b := by
    change (antiEquiv d (a * b)).unop = (antiEquiv d b).unop * (antiEquiv d a).unop
    rw [map_mul, MulOpposite.unop_mul]
  star_add a b := by
    change (antiEquiv d (a + b)).unop = (antiEquiv d a).unop + (antiEquiv d b).unop
    rw [map_add, MulOpposite.unop_add]

omit [CharZero F] in
/-- The values of a character `χ : ℚ → Fˣ` with `χ(1)⁴ = 1` are roots of unity. -/
theorem char_pow_eq_one {χ : ℚ →+ Additive Fˣ} {a : Fˣ} (hχ : χ 1 = Additive.ofMul a)
    (ha : a ^ 4 = 1) (r : ℚ) : ∃ n, 0 < n ∧ (Additive.toMul (χ r)) ^ n = 1 := by
  refine ⟨r.den * 4, by positivity, ?_⟩
  have h1 : r.den • χ r = r.num • χ 1 := by
    rw [← map_nsmul, ← map_zsmul, nsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm,
      Rat.mul_den_eq_num]
  have h2 : Additive.toMul (χ r) ^ r.den = a ^ r.num := by
    have := congrArg Additive.toMul h1
    rwa [toMul_nsmul, toMul_zsmul, hχ, toMul_ofMul] at this
  rw [pow_mul, h2, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha, one_zpow]

variable [IsAlgClosed F]

/-- Twist data from a conjugation `s` of `F` inverting all roots of unity:
`θ(g) = χ(e_{p₁}(g)) χ(e_{q₁}(g))` with `χ(1) = i`, `σ = s`. -/
def twistDataConj (s : F ≃+* F) (χ : ℚ →+ Additive Fˣ) {i : Fˣ}
    (hχ : χ 1 = Additive.ofMul i) (hi : (i : F) ^ 2 = -1) : TwistData F where
  σ := s
  θ g := ((Additive.toMul (χ (exps g 0)) * Additive.toMul (χ (exps g 1)) : Fˣ) : F)
  map_add g h := by simp [Finsupp.add_apply, map_add]; ring
  map_zero := by simp
  gen j hj := by simp [gen, show j ≠ 0 by omega, show j ≠ 1 by omega]
  tw_mul := by
    have h1 : χ (-1) = Additive.ofMul i⁻¹ := by rw [map_neg, hχ]; rfl
    simp only [tw, gen, Bool.false_eq_true, ↓reduceIte, exps_neg, exps_ofExps,
      Finsupp.coe_neg, Pi.neg_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      one_ne_zero, zero_ne_one, ↓reduceIte, neg_zero, map_zero, h1, toMul_ofMul, toMul_zero,
      mul_one, one_mul, Units.val_inv_eq_inv_val, ← sq]
    rw [inv_pow, hi, inv_neg, inv_one]

end DartLean.R_200

namespace DartLean

/-- `PROP_000163` for `RING_000200`, reduced to the existence of involutive twist data
(`σ² = id`, `θ(g) σ(θ(g)) = 1`); it is obtained from complex conjugation. -/
theorem P_163_R_200_of_twistData (prm : R_200.Param) (d : R_200.TwistData prm.F)
    (hσ : ∀ r, d.σ (d.σ r) = r) (hθ : ∀ g, d.θ g * d.σ (d.θ g) = 1) : P_163 (R_200 prm) :=
  ⟨R_200.starRingOfTwist d hσ hθ⟩

/-- `PROP_000163` for `RING_000200` from an involutive automorphism `s` of the coefficient field
inverting every root of unity (complex conjugation for `K = F(i)`, `F` real closed). -/
theorem P_163_R_200_of_conj (prm : R_200.Param) (s : prm.F ≃+* prm.F) (hs : ∀ r, s (s r) = r)
    (hζ : ∀ ζ : prm.F, ∀ n, 0 < n → ζ ^ n = 1 → s ζ = ζ⁻¹) : P_163 (R_200 prm) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : prm.F) two_pos
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  obtain ⟨χ, hχ⟩ := R_200.exists_char (F := prm.F) (Units.mk0 i hi0)
  have h4 : Units.mk0 i hi0 ^ 4 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hi]
    norm_num)
  refine P_163_R_200_of_twistData prm (R_200.twistDataConj s χ hχ (by rw [Units.val_mk0]; exact hi)) hs
    fun g => ?_
  have hu : ∀ r : ℚ, s ((Additive.toMul (χ r) : prm.Fˣ) : prm.F) =
      ((Additive.toMul (χ r) : prm.Fˣ) : prm.F)⁻¹ :=
    fun r => by
      obtain ⟨n, hn, hpow⟩ := R_200.char_pow_eq_one hχ h4 r
      exact hζ _ n hn (by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one])
  change ((Additive.toMul (χ (R_200.exps g 0)) * Additive.toMul (χ (R_200.exps g 1)) : prm.Fˣ) :
      prm.F) * s (((Additive.toMul (χ _) * Additive.toMul (χ _) : prm.Fˣ) : prm.F)) = 1
  rw [Units.val_mul, map_mul, hu, hu]
  field_simp

end DartLean
