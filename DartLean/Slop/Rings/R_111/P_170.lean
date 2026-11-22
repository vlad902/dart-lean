module

public import DartLean.Slop.Rings.R_111.P_154
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

namespace DartLean

open SkewPowerSeries MulOpposite

/-! # `RING_000111` is not left linearly compact (`PROP_000170`, left)

The constant-term map `R → A` is a ring map, and every element of the left ideal `R yᵏ` has
constant term in `yᵏ A`.  Let `D = ∑ⱼ dⱼ yʲ ∈ F[[y]]` with `dⱼ = 1` if `j` is a power of `2` and
`0` otherwise, and let `cₖ ∈ A` be its truncation below degree `k`.  The cosets `cₖ + R yᵏ` are
nested, hence finitely solvable; a common solution would have a constant term `a ∈ A` whose
`y`-adic expansion is `D`.  But `A = F[y]_{(y)} ⊆ F[[y]]`, so `D = f/s` with polynomials `f`, `s`,
`s(0) = 1` — and then `s D = f` is impossible: in degree `n = 2^{N+1}` (`N` larger than both
degrees), `(s D)ₙ = dₙ = 1` because `n - i` is not a power of `2` for `0 < i ≤ deg s`, while
`fₙ = 0`.

(The lacunary `0/1`-sequence makes the irrationality of `D` elementary and works over any
field.) -/

namespace R_111

open R_111 R_111

open Classical in
/-- The lacunary power series `∑ y^{2^i}`. -/
noncomputable def D (K : Type*) [Field K] : PowerSeries K :=
  PowerSeries.mk fun j => if ∃ i, j = 2 ^ i then 1 else 0

open Classical in
theorem coeff_D (K : Type*) [Field K] (j : ℕ) :
    PowerSeries.coeff j (D K) = if ∃ i, j = 2 ^ i then 1 else 0 := by
  simp [D]

/-- **`∑ y^{2^i}` is not rational with a denominator of constant term `1`.** -/
theorem coe_mul_D_ne (K : Type*) [Field K] (s f : Polynomial K) (hs : s.coeff 0 = 1) :
    (s : PowerSeries K) * D K ≠ (f : PowerSeries K) := by
  intro h
  set N := s.natDegree + f.natDegree + 1 with hN
  have hNlt : N < 2 ^ N := Nat.lt_two_pow_self
  have h1 := congrArg (PowerSeries.coeff (2 ^ (N + 1))) h
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by
    have : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega), PowerSeries.coeff_mul, Finset.sum_eq_single (0, 2 ^ (N + 1))] at h1
  · rw [Polynomial.coeff_coe, hs, coeff_D, ite_eq_left ⟨N + 1, rfl⟩, one_mul] at h1
    exact one_ne_zero h1
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hne (by simp only [zero_add] at hab; rw [hab])
    rw [Polynomial.coeff_coe]
    by_cases hadeg : s.natDegree < a
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hadeg, zero_mul]
    · rw [coeff_D, ite_eq_right, mul_zero]
      rintro ⟨j, rfl⟩
      have hlt1 : 2 ^ N < 2 ^ j := by
        have : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [pow_succ]; ring
        omega
      have hlt2 : 2 ^ j < 2 ^ (N + 1) := by omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt1
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
      omega
  · intro h0
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add _)) h0

variable (prm : R_111.Param.{u})

/-- The inclusion `A ⊆ F[[y]]` (the denominators `1 + y g` are units of `F[[y]]`). -/
noncomputable def ι : Aalg prm →+* PowerSeries (F prm) :=
  IsLocalization.lift (M := den prm) (g := Polynomial.coeToPowerSeries.ringHom) fun s => by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.coeToPowerSeries.ringHom_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      coeff_zero_of_mem_den prm s.property]
    exact isUnit_one

theorem ι_algebraMap (p : Polynomial (F prm)) :
    ι prm (algebraMap (Polynomial (F prm)) (Aalg prm) p) = (p : PowerSeries (F prm)) :=
  IsLocalization.lift_eq _ _

theorem ι_yA : ι prm (yA prm) = PowerSeries.X := by
  rw [yA, ι_algebraMap, Polynomial.coe_X]

/-- The truncation of `D` below degree `k`, as an element of `A`. -/
noncomputable def P (k : ℕ) : Aalg prm :=
  algebraMap (Polynomial (F prm)) (Aalg prm) (PowerSeries.trunc k (D (F prm)))

theorem P_sub_P {i K : ℕ} (hiK : i ≤ K) : ∃ w : Aalg prm, P prm K - P prm i = yA prm ^ i * w := by
  have hdvd : (Polynomial.X : Polynomial (F prm)) ^ i ∣
      PowerSeries.trunc K (D (F prm)) - PowerSeries.trunc i (D (F prm)) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hd,
      ite_eq_left (by omega), sub_self]
  obtain ⟨W, hW⟩ := hdvd
  refine ⟨algebraMap _ _ W, ?_⟩
  have := congrArg (algebraMap (Polynomial (F prm)) (Aalg prm)) hW
  rw [@RingHom.map_sub _ _ _ (Aalg prm).toRing.toNonAssocRing, RingHom.map_mul, RingHom.map_pow]
    at this
  exact this

/-- `S → R = Sᵐᵒᵖ`. -/
def toR (f : @SkewPowerSeries (Aalg prm) (Aalg prm).toRing (φ prm)) : R_111 prm := op f

theorem toR_mul (f g : @SkewPowerSeries (Aalg prm) (Aalg prm).toRing (φ prm)) :
    toR prm f * toR prm g = toR prm (g * f) := rfl

theorem toR_sub (f g : @SkewPowerSeries (Aalg prm) (Aalg prm).toRing (φ prm)) :
    toR prm f - toR prm g = toR prm (f - g) := rfl

theorem toR_injective : Function.Injective (toR prm) := fun _ _ h => op_injective h

theorem toR_surj (x : R_111 prm) : ∃ f, toR prm f = x := ⟨unop x, rfl⟩

end R_111

open R_111

/-- **`R_111` is not left linearly compact** (`PROP_000170`, left): the nested cosets
`cₖ + R yᵏ` (`cₖ` the truncations of the lacunary series `∑ y^{2^i}`) are finitely solvable but
have no common solution. -/
@[dart_ring_property]
theorem not_P_170_left_R_111 (prm : R_111.Param.{u}) : ¬ P_170.left (R_111 prm) := by
  open R_111 R_111 in
  intro h
  let I : ℕ → Ideal (R_111 prm) := fun k => Ideal.span {toR prm (C (yA prm ^ k))}
  let c : ℕ → R_111 prm := fun k => toR prm (C (P prm k))
  have hmemI : ∀ (k : ℕ) (w : Aalg prm), toR prm (C (yA prm ^ k * w)) ∈ I k := by
    intro k w
    refine Ideal.mem_span_singleton'.mpr ⟨toR prm (C w), ?_⟩
    rw [toR_mul, ← CHom_apply, ← CHom_apply, ← CHom_apply, ← RingHom.map_mul]
  obtain ⟨x, hx⟩ := h (ULift ℕ) (fun i => I i.down) (fun i => c i.down) fun s => by
    refine ⟨c (s.sup fun i => i.down), fun i hi => ?_⟩
    obtain ⟨w, hw⟩ := P_sub_P prm (Finset.le_sup (f := fun i : ULift ℕ => i.down) hi)
    change toR prm (C (P prm _)) - toR prm (C (P prm i.down)) ∈ I i.down
    rw [toR_sub, ← CHom_apply, ← CHom_apply,
      ← @RingHom.map_sub _ _ (Aalg prm).toRing.toNonAssocRing, CHom_apply, hw]
    exact hmemI _ w
  obtain ⟨x', rfl⟩ := toR_surj prm x
  -- the constant term of a solution has `y`-adic expansion `D`
  let a₀ : Aalg prm := x'.coeff 0
  have hcongr : ∀ k, ∃ w : Aalg prm, a₀ - P prm k = yA prm ^ k * w := by
    intro k
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hx ⟨k⟩)
    obtain ⟨b', rfl⟩ := toR_surj prm b
    change toR prm b' * toR prm (C (yA prm ^ k)) = toR prm x' - toR prm (C (P prm k)) at hb
    rw [toR_mul, toR_sub] at hb
    have h0 := congrArg (fun z : @SkewPowerSeries (Aalg prm) (Aalg prm).toRing (φ prm) => z.coeff 0)
      (toR_injective prm hb)
    simp only [coeff_zero_mul, coeff_C, coeff_sub, ite_true] at h0
    exact ⟨_, h0.symm⟩
  have hD : ι prm a₀ = D (F prm) := by
    ext m
    obtain ⟨w, hw⟩ := hcongr (m + 1)
    have hdvd : (PowerSeries.X : PowerSeries (F prm)) ^ (m + 1) ∣
        ι prm a₀ - (PowerSeries.trunc (m + 1) (D (F prm)) : PowerSeries (F prm)) := by
      refine ⟨ι prm w, ?_⟩
      have hw' : a₀ = P prm (m + 1) + yA prm ^ (m + 1) * w := by rw [← hw]; abel
      have := congrArg (ι prm) hw'
      rw [(ι prm).map_add, (ι prm).map_mul, (ι prm).map_pow, ι_yA, P, ι_algebraMap] at this
      rw [this, add_sub_cancel_left]
    have := PowerSeries.X_pow_dvd_iff.mp hdvd m (by omega)
    rw [map_sub, sub_eq_zero, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left (by omega)]
      at this
    exact this
  obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.mk'_surjective (den prm) a₀
  have hspec := IsLocalization.mk'_spec (Aalg prm) f s
  have h1 := congrArg (ι prm) hspec
  rw [(ι prm).map_mul, ι_algebraMap, ι_algebraMap] at h1
  change ι prm (IsLocalization.mk' (Aalg prm) f s) * _ = _ at h1
  rw [show IsLocalization.mk' (Aalg prm) f s = a₀ from hfs, hD, mul_comm] at h1
  exact coe_mul_D_ne (F prm) s f (coeff_zero_of_mem_den prm s.property) h1

end DartLean
