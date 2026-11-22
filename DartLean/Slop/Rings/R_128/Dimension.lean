module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.Ideal.Height
public import DartLean.Slop.Rings.R_128.Loc
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_128.P_149

@[expose] public section

namespace DartLean

/-! # `DIM_000001` for `RING_000128`: Krull dimension `1`

DaRT records `DIM_000001 = 1` on both sides, citing `CITE_000461` = Miles Reid, *Akizuki's
counterexample*, arXiv:alg-geom/9503017, whose Theorem (iii) reads *"`C_M` is a 1-dimensional
Noetherian local ring"*.  Since `Def.lean` follows the paper (`R_128 = C_M`), the citation is on
point and the recorded value is the right one.

`R_128` is a local domain, and its maximal ideal is nonzero (it contains `2`, and `2` is neither
zero nor a unit in `ℤ_[2]`), so `0 ⊊ 𝔪` is a chain of primes and `ringKrullDim ≥ 1` —
`R_128_one_le_ringKrullDim`, proved here.

The reverse inequality is Reid's **Main Claim**: for `0 ≠ f ∈ M`, the principal ideal `f C_M`
contains a power of `t = 2` (`R_128.main_claim`, `R_128.exists_two_pow_mem_span`), proved from
Reid's normal form (9), `C = ℤ + ℤ·2(z₀ − 1) + 2^N C` (`R_128.normalForm_of_mem`).  Given it, a
nonzero prime `P` contains some `2^k`, hence `2`, hence also `2(z₀ − 1)` because
`(2(z₀ − 1))² = 2·(2(z₀ − 1)²)`; and `𝔪 = (2, 2(z₀ − 1))` (`R_128.maximalIdeal_eq_span`), so
`P = 𝔪` (`R_128.eq_maximalIdeal_of_isPrime`): `Spec C_M = {0, 𝔪}`. -/

namespace R_128

/-! ## Reid's normal form (9) and the Main Claim

Reid (*Akizuki's counterexample*, arXiv:alg-geom/9503017, (9)) shows that for every `N` each
`f ∈ C` can be written `f = X + Y·t^{n_r+1}(z_r − a_r) + t^N Z` with `X, Y ∈ A`, `Z ∈ C`.  Since
`2^{n_r+1}Y_r` and `x₀ = 2Y₀` differ by an integer (`two_pow_mul_Y_eq`), this is the statement

  `C = ℤ + ℤ·x₀ + 2^N C`   for every `N`   (`normalForm_of_mem`),

which is proved by checking that the right-hand side is closed under multiplication (the only
non-linear term is `x₀² = 4Y₀²`) and contains the generators; for the generators `Y_i²` this is
Reid's second trick (8), `Y_i² = 2^{2m} Y_{i+1}² + 2^{2m − n_{i+1}}·2^{n_{i+1}+1}Y_{i+1} + 2^{2m}`,
iterated `N` times (`normalForm_Y_sq`). -/

variable (prm : R_128.Param)

theorem x0_mem : (2 : ℤ_[2]) * Y prm 0 ∈ subringC prm :=
  Subring.subset_closure (Or.inl rfl)

theorem Y_sq_mem (i : ℕ) : Y prm i ^ 2 ∈ subringC prm :=
  Subring.subset_closure (Or.inr ⟨i, rfl⟩)

/-- `2^{n_r+1} Y_r = 2Y₀ + k` for an integer `k`. -/
theorem two_pow_mul_Y_eq (r : ℕ) :
    ∃ k : ℤ, (2 : ℤ_[2]) ^ (n prm r + 1) * Y prm r = 2 * Y prm 0 + k := by
  refine ⟨-2 * ((partialSum prm (r + 1) : ℤ) - 1), ?_⟩
  rw [Y_zero_eq_level prm r]
  push_cast
  ring

/-- Reid's normal form (9) at depth `N`: `f ∈ ℤ + ℤ·2Y₀ + 2^N C`. -/
def NormalForm (prm : R_128.Param) (N : ℕ) (f : ℤ_[2]) : Prop :=
  ∃ X B : ℤ, ∃ Z ∈ subringC prm, f = X + B * (2 * Y prm 0) + 2 ^ N * Z

/-- Reid's second trick (8), iterated: `Y_i² ∈ ℤ + ℤ·2Y₀ + 2^N C` for every `N`. -/
theorem normalForm_Y_sq (N : ℕ) : ∀ i, NormalForm prm N (Y prm i ^ 2) := by
  induction N with
  | zero => exact fun i => ⟨0, 0, Y prm i ^ 2, Y_sq_mem prm i, by simp⟩
  | succ N ih =>
    intro i
    have hgrow : 2 * n prm i + 2 ≤ n prm (i + 1) := prm.n_succ i
    set m : ℕ := n prm (i + 1) - n prm i with hm
    set d : ℕ := 2 * m - 1 with hd
    set e : ℕ := 2 * m - n prm (i + 1) with he
    have hY := Y_eq_succ prm i
    rw [← hm] at hY
    have h1 : (2 : ℤ_[2]) ^ m * 2 ^ m = 2 ^ (d + 1) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (2 : ℤ_[2]) ^ e * 2 ^ (n prm (i + 1) + 1) = 2 * 2 ^ (d + 1) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hid : Y prm i ^ 2
        = 2 ^ (d + 1) * Y prm (i + 1) ^ 2 + 2 ^ e * (2 ^ (n prm (i + 1) + 1) * Y prm (i + 1))
          + 2 ^ (d + 1) := by
      linear_combination (Y prm i + 2 ^ m * (Y prm (i + 1) + 1)) * hY
        + (Y prm (i + 1) + 1) ^ 2 * h1 - Y prm (i + 1) * h2
    obtain ⟨X, B, Z, hZ, hXZ⟩ := ih (i + 1)
    obtain ⟨k, hk⟩ := two_pow_mul_Y_eq prm (i + 1)
    refine ⟨2 ^ (d + 1) * X + 2 ^ e * k + 2 ^ (d + 1), 2 ^ (d + 1) * B + 2 ^ e,
      2 ^ d * Z, Subring.mul_mem _ (two_pow_mem _ _) hZ, ?_⟩
    rw [hid]
    push_cast
    linear_combination (2 : ℤ_[2]) ^ (d + 1) * hXZ + (2 : ℤ_[2]) ^ e * hk

theorem normalForm_add {N : ℕ} {f g : ℤ_[2]} (hf : NormalForm prm N f)
    (hg : NormalForm prm N g) : NormalForm prm N (f + g) := by
  obtain ⟨X, B, Z, hZ, rfl⟩ := hf
  obtain ⟨X', B', Z', hZ', rfl⟩ := hg
  exact ⟨X + X', B + B', Z + Z', Subring.add_mem _ hZ hZ', by push_cast; ring⟩

/-- **Reid's normal form (9)**: `C ⊆ ℤ + ℤ·2Y₀ + 2^N C` for every `N`. -/
theorem normalForm_of_mem (N : ℕ) {f : ℤ_[2]} (hf : f ∈ subringC prm) :
    NormalForm prm N f := by
  refine Subring.closure_induction (p := fun x _ => NormalForm prm N x) ?_ ?_ ?_ ?_ ?_ ?_ hf
  · rintro x (hx | ⟨i, rfl⟩)
    · simp only [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨0, 1, 0, zero_mem _, by simp [Y]⟩
    · exact normalForm_Y_sq prm N i
  · exact ⟨0, 0, 0, zero_mem _, by simp⟩
  · exact ⟨1, 0, 0, zero_mem _, by simp⟩
  · intro x y _ _ hx hy
    exact normalForm_add prm hx hy
  · rintro x _ ⟨X, B, Z, hZ, rfl⟩
    exact ⟨-X, -B, -Z, Subring.neg_mem _ hZ, by push_cast; ring⟩
  · intro f g _ hg hf' hg'
    obtain ⟨X, B, Z, hZ, hfe⟩ := hf'
    obtain ⟨X', B', Z', hZ', hge⟩ := hg'
    obtain ⟨X'', B'', Z'', hZ'', hYe⟩ := normalForm_Y_sq prm N 0
    have hgC : g ∈ subringC prm := hg
    refine ⟨X * X' + 4 * B * B' * X'', X * B' + X' * B + 4 * B * B' * B'',
      Z * g + (X + B * (2 * Y prm 0)) * Z' + 4 * B * B' * Z'', ?_, ?_⟩
    · refine Subring.add_mem _ (Subring.add_mem _ (Subring.mul_mem _ hZ hgC)
        (Subring.mul_mem _ (Subring.add_mem _ (intCast_mem _ X)
          (Subring.mul_mem _ (intCast_mem _ B) (x0_mem prm))) hZ')) ?_
      have h4 : ((4 * B * B' : ℤ) : ℤ_[2]) ∈ subringC prm := intCast_mem _ _
      push_cast at h4
      exact Subring.mul_mem _ h4 hZ''
    · push_cast
      linear_combination g * hfe + (X + B * (2 * Y prm 0)) * hge + 4 * B * B' * hYe

theorem norm_two_pow_mul_le (k : ℕ) (x : ℤ_[2]) : ‖(2 : ℤ_[2]) ^ k * x‖ ≤ ((2 : ℝ)⁻¹) ^ k := by
  rw [norm_mul, DartLean.R_128.norm_two_pow]
  calc ((2 : ℝ)⁻¹) ^ k * ‖x‖ ≤ ((2 : ℝ)⁻¹) ^ k * 1 := by
        gcongr; exact PadicInt.norm_le_one _
    _ = _ := mul_one _

theorem norm_int_mul_le (B : ℤ) (x : ℤ_[2]) : ‖(B : ℤ_[2]) * x‖ ≤ ‖x‖ := by
  rw [norm_mul]
  calc ‖(B : ℤ_[2])‖ * ‖x‖ ≤ 1 * ‖x‖ := by
        gcongr; exact PadicInt.norm_le_one _
    _ = _ := one_mul _

theorem zpow_neg_two_eq (a : ℕ) : ((2 : ℕ) : ℝ) ^ (-(a : ℤ)) = ((2 : ℝ)⁻¹) ^ a := by
  rw [zpow_neg, zpow_natCast, inv_pow]
  norm_num

/-- **Reid's Main Claim**, in `ℤ_[2]`: for `0 ≠ c ∈ C` there are `g, h ∈ C` with `‖h‖ = 1`
and `c·g = 2^a·h`.  Following Reid: write `c = X + B·2^{n_r+1}Y_r + 2^a Z` by the normal form,
with `a = v₂(c)` and `n_r ≥ a`; then `2^a ∣ X`, say `X = 2^a u`, and
`g = 2^a(u + Z) − B·2^{n_r+1}Y_r` gives `c·g = 2^{2a}((u + Z)² − B² 2^{2(n_r+1−a)} Y_r²)`. -/
theorem main_claim {c : ℤ_[2]} (hc : c ∈ subringC prm) (h0 : c ≠ 0) :
    ∃ a : ℕ, ∃ g ∈ subringC prm, ∃ h ∈ subringC prm, ‖h‖ = 1 ∧ c * g = 2 ^ a * h := by
  set a : ℕ := c.valuation with ha
  have hca : ‖c‖ = ((2 : ℝ)⁻¹) ^ a := by
    rw [PadicInt.norm_eq_zpow_neg_valuation h0, ← ha]
    exact zpow_neg_two_eq a
  obtain ⟨X, B, Z, hZ, hf⟩ := normalForm_of_mem prm a hc
  have hnr : a ≤ n prm a := by
    have := le_n_sub prm 0 a
    simpa [prm.n_zero] using this
  obtain ⟨k, hk⟩ := two_pow_mul_Y_eq prm a
  set w : ℤ_[2] := 2 ^ (n prm a + 1) * Y prm a with hw
  have hwC : w ∈ subringC prm := by
    rw [hk]
    exact Subring.add_mem _ (x0_mem prm) (intCast_mem _ k)
  have hc' : c = ((X - B * k : ℤ) : ℤ_[2]) + B * w + 2 ^ a * Z := by
    rw [hf, hk]; push_cast; ring
  have hBw : ‖(B : ℤ_[2]) * w‖ ≤ ((2 : ℝ)⁻¹) ^ a :=
    (norm_int_mul_le B w).trans ((norm_two_pow_mul_le _ _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  have hX : ‖((X - B * k : ℤ) : ℤ_[2])‖ ≤ ((2 : ℝ)⁻¹) ^ a := by
    have he : ((X - B * k : ℤ) : ℤ_[2]) = c + (-((B : ℤ_[2]) * w) + -(2 ^ a * Z)) := by
      rw [hc']; ring
    rw [he]
    refine (PadicInt.nonarchimedean _ _).trans (max_le hca.le ?_)
    refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rwa [norm_neg]
    · rw [norm_neg]; exact norm_two_pow_mul_le _ _
  rw [← zpow_neg_two_eq, PadicInt.norm_int_le_pow_iff_dvd] at hX
  obtain ⟨u, hu⟩ := hX
  have hc'' : c = 2 ^ a * ((u : ℤ_[2]) + Z) + B * w := by
    rw [hc', hu]; push_cast; ring
  refine ⟨2 * a, 2 ^ a * ((u : ℤ_[2]) + Z) - B * w, ?_,
    ((u : ℤ_[2]) + Z) ^ 2 - (B : ℤ_[2]) ^ 2 * 2 ^ (2 * (n prm a + 1) - 2 * a) * Y prm a ^ 2,
    ?_, ?_, ?_⟩
  · exact Subring.sub_mem _ (Subring.mul_mem _ (two_pow_mem _ _)
      (Subring.add_mem _ (intCast_mem _ u) hZ)) (Subring.mul_mem _ (intCast_mem _ B) hwC)
  · refine Subring.sub_mem _ (Subring.pow_mem _ (Subring.add_mem _ (intCast_mem _ u) hZ) 2) ?_
    exact Subring.mul_mem _ (Subring.mul_mem _ (Subring.pow_mem _ (intCast_mem _ B) 2)
      (two_pow_mem _ _)) (Y_sq_mem prm a)
  · -- norms: `‖g‖ = ‖c‖` since `g = c − 2Bw` with `‖2Bw‖ < ‖c‖`
    have hg : 2 ^ a * ((u : ℤ_[2]) + Z) - B * w = c + -(2 * (B * w)) := by
      rw [hc'']; ring
    have hsmall : ‖-(2 * ((B : ℤ_[2]) * w))‖ < ‖c‖ := by
      rw [norm_neg, hca]
      calc ‖2 * ((B : ℤ_[2]) * w)‖ ≤ ((2 : ℝ)⁻¹) ^ (n prm a + 2) := by
            have : (2 : ℤ_[2]) * ((B : ℤ_[2]) * w)
                = 2 ^ (n prm a + 2) * ((B : ℤ_[2]) * Y prm a) := by
              rw [hw]; ring
            rw [this]; exact norm_two_pow_mul_le _ _
        _ < ((2 : ℝ)⁻¹) ^ a := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hgn : ‖2 ^ a * ((u : ℤ_[2]) + Z) - B * w‖ = ‖c‖ := by
      rw [hg, PadicInt.norm_add_eq_max_of_ne (ne_of_gt hsmall), max_eq_left hsmall.le]
    have hprod : c * (2 ^ a * ((u : ℤ_[2]) + Z) - B * w) = 2 ^ (2 * a) *
        (((u : ℤ_[2]) + Z) ^ 2 - (B : ℤ_[2]) ^ 2 * 2 ^ (2 * (n prm a + 1) - 2 * a) *
          Y prm a ^ 2) := by
      have hpow : (2 : ℤ_[2]) ^ (2 * a) * 2 ^ (2 * (n prm a + 1) - 2 * a)
          = 2 ^ (n prm a + 1) * 2 ^ (n prm a + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hc'', hw]
      linear_combination ((B : ℤ_[2]) ^ 2 * Y prm a ^ 2) * hpow
    have hn := congrArg norm hprod
    rw [norm_mul, norm_mul, hgn, hca, DartLean.R_128.norm_two_pow] at hn
    rw [pow_mul'] at hn
    have hx2 : (((2 : ℝ)⁻¹) ^ a) ^ 2 ≠ 0 := by positivity
    refine mul_left_cancel₀ hx2 ?_
    rw [← hn]
    ring
  · rw [hc'', hw]
    have hpow : (2 : ℤ_[2]) ^ (2 * a) * 2 ^ (2 * (n prm a + 1) - 2 * a)
        = 2 ^ (n prm a + 1) * 2 ^ (n prm a + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    linear_combination ((B : ℤ_[2]) ^ 2 * Y prm a ^ 2) * hpow

end R_128

/-- The maximal ideal of `R_128` is nonzero: it contains `2`. -/
theorem R_128_maximalIdeal_ne_bot (prm : R_128.Param) :
    IsLocalRing.maximalIdeal (R_128 prm) ≠ ⊥ := by
  have hnorm : ‖(2 : ℤ_[2])‖ ≠ 1 := by
    have hn2 : ‖(2 : ℤ_[2]) ^ 1‖ = ((2 : ℝ)⁻¹) ^ 1 := R_128.norm_two_pow 1
    rw [pow_one, pow_one] at hn2
    rw [hn2]
    norm_num
  have h2 : (2 : R_128 prm) ∈ IsLocalRing.maximalIdeal (R_128 prm) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hmap : IsUnit (R_128.emb prm 2) := hu.map _
    rw [map_ofNat] at hmap
    exact hnorm (PadicInt.isUnit_iff.mp hmap)
  intro h
  rw [h, Ideal.mem_bot] at h2
  have := congrArg (R_128.emb prm) h2
  rw [map_ofNat, map_zero] at this
  exact absurd this (by norm_num)

/-- **`ringKrullDim R_128 ≥ 1`**: `0 ⊊ 𝔪` is a chain of primes in the local domain `C_M`. -/
theorem R_128_one_le_ringKrullDim (prm : R_128.Param) : 1 ≤ ringKrullDim (R_128 prm) := by
  have hbot : (⊥ : Ideal (R_128 prm)).IsPrime := Ideal.isPrime_bot
  have hmax : (IsLocalRing.maximalIdeal (R_128 prm)).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal (R_128 prm)).isPrime
  have hlt : (⊥ : Ideal (R_128 prm)) < IsLocalRing.maximalIdeal (R_128 prm) :=
    bot_lt_iff_ne_bot.mpr (R_128_maximalIdeal_ne_bot prm)
  have h1 : (1 : ℕ∞) ≤ (IsLocalRing.maximalIdeal (R_128 prm)).height :=
    le_trans le_add_self (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  calc (1 : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) := rfl
    _ ≤ (((IsLocalRing.maximalIdeal (R_128 prm)).height : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast h1
    _ ≤ ringKrullDim (R_128 prm) := Ideal.height_le_ringKrullDim_of_ne_top hmax.ne_top'

namespace R_128

/-! ## The Main Claim in `C_M`, the maximal ideal, and `Spec C_M = {0, 𝔪}` -/

variable (prm : R_128.Param)

theorem algebraMap_mul_eq (x : R_128 prm) {c s : subringC prm}
    (h : emb prm x * (s : ℤ_[2]) = (c : ℤ_[2])) :
    x * algebraMap (subringC prm) (R_128 prm) s = algebraMap (subringC prm) (R_128 prm) c := by
  apply emb_injective prm
  rw [map_mul, emb_algebraMap, emb_algebraMap, h]

theorem isUnit_algebraMap_of_norm_eq_one {s : subringC prm} (hs : ‖(s : ℤ_[2])‖ = 1) :
    IsUnit (algebraMap (subringC prm) (R_128 prm) s) :=
  IsLocalization.map_units (R_128 prm)
    (⟨s, mem_primeCompl_of_norm_eq_one prm hs⟩ : (maximalIdeal' prm).primeCompl)

/-- **Reid's Main Claim** in `RING_000128 = C_M`: every nonzero principal ideal contains a power
of `2`. -/
theorem exists_two_pow_mem_span {x : R_128 prm} (hx : x ≠ 0) :
    ∃ a : ℕ, (2 : R_128 prm) ^ a ∈ Ideal.span {x} := by
  obtain ⟨c, s, hs, hcs⟩ := exists_mul_coe_eq prm x
  have hspec := algebraMap_mul_eq prm x hcs
  obtain ⟨us, hus⟩ := isUnit_algebraMap_of_norm_eq_one prm hs
  have hc0 : (c : ℤ_[2]) ≠ 0 := by
    intro h0
    apply hx
    have : algebraMap (subringC prm) (R_128 prm) c = 0 := by
      rw [show c = 0 from Subtype.ext h0, map_zero]
    rw [← hspec, ← hus] at this
    exact (Units.mul_left_eq_zero us).mp this
  obtain ⟨a, g, hg, h, hh, hn, heq⟩ := main_claim prm c.property hc0
  obtain ⟨uh, huh⟩ := isUnit_algebraMap_of_norm_eq_one prm (s := ⟨h, hh⟩) hn
  have hC : c * (⟨g, hg⟩ : subringC prm) = 2 ^ a * ⟨h, hh⟩ := Subtype.ext (by push_cast; exact_mod_cast heq)
  have hR := congrArg (algebraMap (subringC prm) (R_128 prm)) hC
  rw [map_mul, map_mul, map_pow, map_ofNat, ← hspec, ← huh] at hR
  refine ⟨a, ?_⟩
  rw [Ideal.mem_span_singleton']
  refine ⟨algebraMap (subringC prm) (R_128 prm) s * algebraMap (subringC prm) (R_128 prm)
    ⟨g, hg⟩ * ↑uh⁻¹, ?_⟩
  calc algebraMap (subringC prm) (R_128 prm) s * algebraMap (subringC prm) (R_128 prm) ⟨g, hg⟩
        * ↑uh⁻¹ * x
      = x * algebraMap (subringC prm) (R_128 prm) s * algebraMap (subringC prm) (R_128 prm)
          ⟨g, hg⟩ * ↑uh⁻¹ := by ring
    _ = 2 ^ a * ↑uh * ↑uh⁻¹ := by rw [hR]
    _ = 2 ^ a := by rw [mul_assoc, Units.mul_inv, mul_one]

/-- `x₀ = 2(z₀ − 1)`, as an element of `RING_000128`. -/
noncomputable def xZero (prm : R_128.Param) : R_128 prm :=
  algebraMap (subringC prm) (R_128 prm) ⟨2 * Y prm 0, x0_mem prm⟩

@[simp] theorem emb_xZero : emb prm (xZero prm) = 2 * Y prm 0 := by
  rw [xZero, emb_algebraMap]

theorem norm_emb_lt_one_of_mem_maximalIdeal {y : R_128 prm}
    (hy : y ∈ IsLocalRing.maximalIdeal (R_128 prm)) : ‖emb prm y‖ < 1 := by
  rcases (PadicInt.norm_le_one (emb prm y)).lt_or_eq with h | h
  · exact h
  · exact absurd (isUnit_of_norm_emb_eq_one prm h) ((IsLocalRing.mem_maximalIdeal _).mp hy)

theorem mem_maximalIdeal_of_norm_emb_lt_one {y : R_128 prm} (hy : ‖emb prm y‖ < 1) :
    y ∈ IsLocalRing.maximalIdeal (R_128 prm) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact hy.ne (PadicInt.isUnit_iff.mp (hu.map (emb prm)))

/-- **`𝔪 = (2, 2(z₀ − 1))`** — Reid's `M C_M = (t, t(z₀ − a₀))`. -/
theorem maximalIdeal_eq_span :
    IsLocalRing.maximalIdeal (R_128 prm) = Ideal.span {2, xZero prm} := by
  have hhalf : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using DartLean.R_128.norm_two_pow 1
  apply le_antisymm
  · intro y hy
    obtain ⟨c, s, hs, hcs⟩ := exists_mul_coe_eq prm y
    have hspec := algebraMap_mul_eq prm y hcs
    obtain ⟨us, hus⟩ := isUnit_algebraMap_of_norm_eq_one prm hs
    have hcn : ‖(c : ℤ_[2])‖ < 1 := by
      rw [← hcs, norm_mul, hs, mul_one]
      exact norm_emb_lt_one_of_mem_maximalIdeal prm hy
    obtain ⟨X, B, Z, hZ, hf⟩ := normalForm_of_mem prm 1 c.property
    have hX : ‖((X : ℤ) : ℤ_[2])‖ < 1 := by
      have he : ((X : ℤ) : ℤ_[2]) = (c : ℤ_[2]) + (-((B : ℤ_[2]) * (2 * Y prm 0)) + -(2 ^ 1 * Z)) := by
        rw [hf]; ring
      rw [he]
      refine lt_of_le_of_lt (PadicInt.nonarchimedean _ _) (max_lt hcn ?_)
      refine lt_of_le_of_lt (PadicInt.nonarchimedean _ _) (max_lt ?_ ?_)
      · rw [norm_neg]
        refine lt_of_le_of_lt (norm_int_mul_le B _) ?_
        rw [← pow_one (2 : ℤ_[2])]
        exact lt_of_le_of_lt (norm_two_pow_mul_le 1 _) (by norm_num)
      · rw [norm_neg]
        exact lt_of_le_of_lt (norm_two_pow_mul_le 1 _) (by norm_num)
    rw [PadicInt.norm_int_lt_one_iff_dvd] at hX
    obtain ⟨X₁, hX₁⟩ := hX
    have hwC : (X₁ : ℤ_[2]) + Z ∈ subringC prm := Subring.add_mem _ (intCast_mem _ _) hZ
    have hcR : algebraMap (subringC prm) (R_128 prm) c
        = (algebraMap (subringC prm) (R_128 prm) ⟨_, hwC⟩) * 2 + (B : R_128 prm) * xZero prm := by
      apply emb_injective prm
      simp only [emb_algebraMap, map_add, map_mul, map_ofNat, map_intCast, emb_xZero]
      rw [hf, hX₁]
      push_cast
      ring
    have hmem : algebraMap (subringC prm) (R_128 prm) c ∈ Ideal.span {2, xZero prm} :=
      Ideal.mem_span_pair.mpr ⟨_, _, hcR.symm⟩
    have hy' : y = algebraMap (subringC prm) (R_128 prm) c * ↑us⁻¹ := by
      rw [← hspec, ← hus, mul_assoc, Units.mul_inv, mul_one]
    rw [hy']
    exact Ideal.mul_mem_right _ _ hmem
  · rw [Ideal.span_le]
    rintro y (rfl | rfl)
    · refine mem_maximalIdeal_of_norm_emb_lt_one prm ?_
      rw [map_ofNat, hhalf]
      norm_num
    · refine mem_maximalIdeal_of_norm_emb_lt_one prm ?_
      rw [emb_xZero, norm_mul, hhalf]
      have := PadicInt.norm_le_one (Y prm 0)
      nlinarith

/-- **`Spec C_M = {0, 𝔪}`**: every nonzero prime of `RING_000128` is the maximal ideal. -/
theorem eq_maximalIdeal_of_isPrime {P : Ideal (R_128 prm)} (hP : P.IsPrime) (hne : P ≠ ⊥) :
    P = IsLocalRing.maximalIdeal (R_128 prm) := by
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨a, ha⟩ := exists_two_pow_mem_span prm hx0
  have h2a : (2 : R_128 prm) ^ a ∈ P :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxP)) ha
  have h2 : (2 : R_128 prm) ∈ P := hP.mem_of_pow_mem a h2a
  have hsq : xZero prm ^ 2 ∈ P := by
    have hmem : (2 : ℤ_[2]) * Y prm 0 ^ 2 ∈ subringC prm :=
      Subring.mul_mem _ (by have := two_pow_mem (subringC prm) 1; rwa [pow_one] at this)
        (Y_sq_mem prm 0)
    have he : xZero prm ^ 2 = algebraMap (subringC prm) (R_128 prm) ⟨_, hmem⟩ * 2 := by
      apply emb_injective prm
      simp only [map_pow, map_mul, emb_xZero, emb_algebraMap, map_ofNat]
      ring
    rw [he]
    exact Ideal.mul_mem_left _ _ h2
  have hx : xZero prm ∈ P := hP.mem_of_pow_mem 2 hsq
  refine le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) ?_
  rw [maximalIdeal_eq_span, Ideal.span_le]
  rintro y (rfl | rfl)
  · exact h2
  · exact hx

theorem krullDimLE_one : Ring.KrullDimLE 1 (R_128 prm) :=
  Ring.KrullDimLE.mk₁' fun P hne hP => by
    rw [eq_maximalIdeal_of_isPrime prm hP hne]
    exact IsLocalRing.maximalIdeal.isMaximal _

end R_128

/-- **DaRT's `DIM_000001 = 1` for `RING_000128`** (Reid's Theorem (iii)). -/
@[dart_ring_fact]
theorem R_128_krullDim_eq (prm : R_128.Param) : ringClassicalKrullDim (R_128 prm) = 1 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (le_antisymm (Ring.krullDimLE_iff.mp (R_128.krullDimLE_one prm)) (R_128_one_le_ringKrullDim prm))

/-- And on the right (DaRT records `DIM_000001 = 1` on both sides);
`ringClassicalKrullDim` is left/right symmetric. -/
@[dart_ring_fact]
theorem R_128_krullDim_op_eq (prm : R_128.Param) :
    ringClassicalKrullDim (R_128 prm)ᵐᵒᵖ = 1 := by
  rw [ringClassicalKrullDim_op]
  exact R_128_krullDim_eq prm

/-- **`#R_128 = ℵ₀`** (DART `DIM_000003`): for every parameter, countable, and infinite since `ringKrullDim = 1 ≠ 0`. -/
@[dart_ring_fact]
theorem R_128_card_eq (prm : R_128.Param) : Cardinal.mk (R_128 prm) = Cardinal.aleph0 := by
  have : Countable (R_128 prm) := P_149_R_128 prm
  have : Infinite (R_128 prm) := infinite_of_ringKrullDim_ne_zero (by
    rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans (R_128_krullDim_eq _))]; norm_num)
  exact Cardinal.mk_eq_aleph0 _

end DartLean
