module

public import DartLean.Slop.FreeAlgebra.CohnEmbedding.Field

@[expose] public noncomputable section

/-! # Cohn's embedding theorem, part 5: the valuation on `D`

Every nonzero `d ∈ D` is uniquely `τᵏ ι(ε)` with `k ∈ ℤ` and `ε` a unit of `S` (`exists_decomp`,
`decomp_unique`); `wD d = k` is a valuation on `D` (`valD`) extending `v` (`valD_embedL`).
-/

namespace DartLean.CohnEmbedding

universe u

open AddMonoidAlgebra OreLocalization

variable {R : Type u} [Ring R] (v : AddValuation R (WithTop ℤ))
variable [hsepF : Fact (Separated v)] [hOreF : Fact (LeadingLeftOre v)]

theorem iotaD_ne_zero {a : LimS v} (ha : a ≠ 0) : iotaD v a ≠ 0 :=
  fun h => ha (iotaD_injective v (h.trans (RingHom.map_zero _).symm))

theorem iotaD_tT_pow (r : ℕ) : iotaD v (tT v ^ r) = tau v ^ r := RingHom.map_pow _ _ _

theorem iotaD_unit_inv {δ : LimS v} (hδ : IsUnit δ) :
    iotaD v (↑hδ.unit⁻¹ : LimS v) = (iotaD v δ)⁻¹ := by
  refine (eq_inv_of_mul_eq_one_right ?_)
  rw [← RingHom.map_mul, IsUnit.mul_val_inv, RingHom.map_one]

theorem not_isUnit_tT_pow {m : ℕ} (hm : 0 < m) : ¬ IsUnit (tT v ^ m) := by
  intro h
  have h1 : IsUnit ((tT v ^ m).val 1) := h.map (Pi.evalRingHom _ 1 |>.comp (limS v).subtype)
  rw [LimS.pow_apply] at h1
  have h0 : (tT v).val 1 ^ m = 0 := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ']
    have := tS_pow_self_mul v 1 ((tT v).val 1 ^ m')
    rwa [pow_one] at this
  rw [h0] at h1
  have hnt : (1 : Lev v 1) ≠ 0 := by simpa using tS_pow_ne_zero v 0
  exact hnt (isUnit_zero_iff.mp h1).symm

theorem tau_zpow_commute (k : ℤ) (x : CohnFieldL v) : Commute (tau v ^ k) x :=
  (tau_commute v x).zpow_left₀ k

theorem zpow_inv_mul_zpow (i j : ℤ) (a b : CohnFieldL v) :
    (tau v ^ j * a)⁻¹ * (tau v ^ i * b) = tau v ^ (i - j) * (a⁻¹ * b) := by
  calc (tau v ^ j * a)⁻¹ * (tau v ^ i * b) = a⁻¹ * (tau v ^ (-j) * (tau v ^ i * b)) := by
        rw [mul_inv_rev, ← zpow_neg, mul_assoc]
    _ = tau v ^ (-j) * (tau v ^ i * (a⁻¹ * b)) := by
        rw [((tau_zpow_commute v (-j) a⁻¹).symm).left_comm,
          ((tau_zpow_commute v i a⁻¹).symm).left_comm]
    _ = tau v ^ (i - j) * (a⁻¹ * b) := by
        rw [← mul_assoc, ← zpow_add₀ (tau_ne_zero v), neg_add_eq_sub]

theorem tau_zpow_ne_zero (k : ℤ) : tau v ^ k ≠ 0 := zpow_ne_zero k (tau_ne_zero v)

/-- Every nonzero element of `D` is `τᵏ ι(ε)` with `ε` a unit of `S`. -/
theorem exists_decomp {d : CohnFieldL v} (hd : d ≠ 0) :
    ∃ (k : ℤ) (ε : LimS v), IsUnit ε ∧ d = tau v ^ k * iotaD v ε := by
  induction d using OreLocalization.ind with
  | _ a s =>
  have hs : (s : LimS v) ≠ 0 := nonZeroDivisors.ne_zero s.property
  have ha : a ≠ 0 := by rintro rfl; exact hd (zero_oreDiv' s)
  have hs' : iotaD v s ≠ 0 := iotaD_ne_zero v hs
  have e : a /ₒ s = (iotaD v s)⁻¹ * iotaD v a := by
    rw [eq_inv_mul_iff_mul_eq₀ hs']
    exact OreLocalization.mul_cancel
  obtain ⟨i, ε, hε, rfl⟩ := exists_eq_tT_pow_mul_unit v ha
  obtain ⟨j, δ, hδ, hsj⟩ := exists_eq_tT_pow_mul_unit v hs
  refine ⟨(i : ℤ) - j, ↑hδ.unit⁻¹ * ε, (Units.isUnit _).mul hε, ?_⟩
  rw [e, hsj, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, iotaD_tT_pow, iotaD_tT_pow,
    iotaD_unit_inv, ← zpow_natCast, ← zpow_natCast, zpow_inv_mul_zpow]

theorem decomp_unique {k j : ℤ} {ε δ : LimS v} (hε : IsUnit ε) (hδ : IsUnit δ)
    (h : tau v ^ k * iotaD v ε = tau v ^ j * iotaD v δ) : k = j := by
  -- reduce to `τᵐ = ι(unit)` with `m > 0`
  have key : ∀ {k j : ℤ} {ε δ : LimS v}, IsUnit ε → IsUnit δ →
      tau v ^ k * iotaD v ε = tau v ^ j * iotaD v δ → ¬ k < j := by
    intro k j ε δ hε hδ h hlt
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j - k = m := ⟨(j - k).toNat, by omega⟩
    have hm0 : 0 < m := by omega
    have h2 : iotaD v ε = tau v ^ (j - k) * iotaD v δ := by
      calc iotaD v ε = tau v ^ (-k) * (tau v ^ k * iotaD v ε) := by
            rw [← mul_assoc, ← zpow_add₀ (tau_ne_zero v), neg_add_cancel, zpow_zero, one_mul]
        _ = tau v ^ (-k) * (tau v ^ j * iotaD v δ) := by rw [h]
        _ = tau v ^ (j - k) * iotaD v δ := by
            rw [← mul_assoc, ← zpow_add₀ (tau_ne_zero v), neg_add_eq_sub]
    have e : tau v ^ (m : ℤ) = iotaD v (ε * ↑hδ.unit⁻¹) := by
      rw [RingHom.map_mul, iotaD_unit_inv, h2, mul_assoc,
        mul_inv_cancel₀ (iotaD_ne_zero v hδ.ne_zero), mul_one, hm]
    rw [zpow_natCast, ← iotaD_tT_pow] at e
    exact not_isUnit_tT_pow v hm0 (iotaD_injective v e ▸ hε.mul (Units.isUnit _))
  rcases lt_trichotomy k j with hlt | heq | hgt
  · exact absurd hlt (key hε hδ h)
  · exact heq
  · exact absurd hgt (key hδ hε h.symm)

theorem decomp_ne_zero {k : ℤ} {ε : LimS v} (hε : IsUnit ε) : tau v ^ k * iotaD v ε ≠ 0 :=
  mul_ne_zero (tau_zpow_ne_zero v k) (iotaD_ne_zero v hε.ne_zero)

open Classical in
/-- The valuation `w` on `D`: `w(τᵏ ι(ε)) = k`. -/
def wD (d : CohnFieldL v) : WithTop ℤ :=
  if h : d = 0 then ⊤ else ((exists_decomp v h).choose : WithTop ℤ)

@[simp] theorem wD_zero : wD v 0 = ⊤ := by simp [wD]

theorem wD_eq {d : CohnFieldL v} {k : ℤ} {ε : LimS v} (hε : IsUnit ε)
    (h : d = tau v ^ k * iotaD v ε) : wD v d = k := by
  have hd : d ≠ 0 := h ▸ decomp_ne_zero v hε
  rw [wD, dite_eq_right hd]
  obtain ⟨ε', hε', h'⟩ := (exists_decomp v hd).choose_spec
  exact_mod_cast decomp_unique v hε' hε (h'.symm.trans h)

theorem wD_eq_top_iff {d : CohnFieldL v} : wD v d = ⊤ ↔ d = 0 := by
  constructor
  · intro h
    by_contra hd
    obtain ⟨k, ε, hε, hk⟩ := exists_decomp v hd
    rw [wD_eq v hε hk] at h
    exact WithTop.coe_ne_top h
  · rintro rfl; exact wD_zero v

theorem wD_one : wD v 1 = 0 :=
  wD_eq v (k := 0) isUnit_one (by rw [zpow_zero, RingHom.map_one, one_mul])

theorem wD_mul (x y : CohnFieldL v) : wD v (x * y) = wD v x + wD v y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨k, ε, hε, rfl⟩ := exists_decomp v hx
  obtain ⟨j, δ, hδ, rfl⟩ := exists_decomp v hy
  rw [wD_eq v hε rfl, wD_eq v hδ rfl, wD_eq v (k := k + j) (hε.mul hδ)]
  · rfl
  rw [RingHom.map_mul, zpow_add₀ (tau_ne_zero v), mul_assoc, mul_assoc,
    ← mul_assoc (iotaD v ε), ← (tau_zpow_commute v j _).eq, mul_assoc]

theorem wD_add_of_le {k j : ℤ} (ε δ : LimS v) (hkj : k ≤ j) :
    (k : WithTop ℤ) ≤ wD v (tau v ^ k * iotaD v ε + tau v ^ j * iotaD v δ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j = k + m := ⟨(j - k).toNat, by omega⟩
  have e : tau v ^ k * iotaD v ε + tau v ^ j * iotaD v δ =
      tau v ^ k * iotaD v (ε + tT v ^ m * δ) := by
    rw [hm, zpow_add₀ (tau_ne_zero v), RingHom.map_add, RingHom.map_mul, iotaD_tT_pow, mul_add,
      mul_assoc, zpow_natCast]
  rw [e]
  by_cases hs : ε + tT v ^ m * δ = 0
  · rw [hs, RingHom.map_zero, mul_zero, wD_zero]; exact le_top
  obtain ⟨r, η, hη, hr⟩ := exists_eq_tT_pow_mul_unit v hs
  rw [hr, RingHom.map_mul, iotaD_tT_pow, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ (tau_ne_zero v),
    wD_eq v hη rfl]
  exact_mod_cast (show k ≤ k + (r : ℤ) by omega)

theorem wD_add (x y : CohnFieldL v) : min (wD v x) (wD v y) ≤ wD v (x + y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨k, ε, hε, rfl⟩ := exists_decomp v hx
  obtain ⟨j, δ, hδ, rfl⟩ := exists_decomp v hy
  rw [wD_eq v hε rfl, wD_eq v hδ rfl]
  rcases le_total k j with hkj | hjk
  · exact (min_le_left _ _).trans (wD_add_of_le v ε δ hkj)
  · rw [add_comm]; exact (min_le_right _ _).trans (wD_add_of_le v δ ε hjk)

/-- **The valuation on Cohn's field** `D` (left version). -/
def valD : AddValuation (CohnFieldL v) (WithTop ℤ) :=
  AddValuation.of (wD v) (wD_zero v) (wD_one v) (wD_add v) (wD_mul v)

theorem valD_apply (d : CohnFieldL v) : valD v d = wD v d := rfl

/-- `w` extends `v`. -/
theorem valD_embedL (x : R) : valD v (embedL v x) = v x := by
  rw [valD_apply]
  by_cases hx : x = 0
  · rw [hx, RingHom.map_zero, wD_zero, AddValuation.map_zero]
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (val_ne_top hsepF.out hx)
  obtain ⟨N, hN⟩ := exists_nonneg v x
  have hK : 0 ≤ z + N := by rw [← hz, ← WithTop.coe_add] at hN; exact_mod_cast hN
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, (K : ℤ) = z + N := ⟨(z + N).toNat, by omega⟩
  -- `x tᴺ = tᴷ c₀` with `c₀ = x t^{N-K} ∈ U`
  have hc₀ : (single ((N : ℤ) - K) x : Lau R) ∈ rees v := by
    rw [mem_rees, lval_single, ← hz, ← WithTop.coe_add]; exact_mod_cast (show 0 ≤ z + (N - K) by omega)
  set c₀ : rees v := ⟨_, hc₀⟩
  have hc₀0 : lval v (c₀ : Lau R) = 0 := by
    change lval v (single ((N : ℤ) - K) x) = 0
    rw [lval_single, ← hz, ← WithTop.coe_add]; exact_mod_cast (show z + (N - K) = 0 by omega)
  have hmono : monoC v N x = tC v ^ K * c₀ := by
    apply Subtype.ext
    rw [coe_monoC v hN]
    change single (N : ℤ) x = ((tC v ^ K : rees v) : Lau R) * single ((N : ℤ) - K) x
    rw [coe_tC_pow, tp, single_mul_single, one_mul]; congr 1; ring
  have hu : IsUnit (iota v c₀) := by
    refine isUnit_of_proj_one_ne_zero v ?_
    rw [iota_apply, Ne, frac_eq_zero_iff, hc₀0]
    exact_mod_cast (show ¬ ((1 : ℕ) : ℤ) ≤ 0 by omega)
  have e : embedL v x = tau v ^ ((K : ℤ) - N) * iotaD v (iota v c₀) := by
    change embFun v x = _
    rw [embFun_eq v hN, embN, hmono, RingHom.map_mul, RingHom.map_mul, RingHom.map_pow, iota_tC,
      iotaD_tT_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, mul_assoc,
      ← (tau_zpow_commute v _ _).eq, ← mul_assoc, ← zpow_add₀ (tau_ne_zero v), sub_eq_add_neg]
  rw [wD_eq v hu e, ← hz]
  congr 1; omega

end DartLean.CohnEmbedding
