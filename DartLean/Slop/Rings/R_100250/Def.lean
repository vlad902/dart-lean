module

public import DartLean.Slop.Rings.R_100071.Def
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Slop.RingProperties.P_174.Meta
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
public import Mathlib.Data.Rat.Denumerable

@[expose] public section

/-! # The adic completion of an almost maximal ring need not be almost maximal

Witness for `¬ MP_13 P_174` (`not_MP_13_P_174` in `P_174/MetaRefutations.lean`).

* `O = k[[t^ℚ≥0]]` (`hahnO`) is linearly compact; `W = O ⧸ tO` is linearly compact, local, with
  residue map `ε : W → k` and nil maximal ideal (`isUnit_of_eps_ne_zero`,
  `isNilpotent_of_eps_eq_zero`).
* **Nil lemma** (`exists_mul_eq_X_pow`): an `a ∈ W⟦x⟧` with a unit coefficient divides a power
  of `x`: `a = n + xʲu` with `n` nilpotent and `u` a unit, and `a ∣ (a - n)ᴹ = xʲᴹuᴹ`.
* **Dense subrings** (`toSeries`, `P_174_left_of`): if `R ⊆ A⟦x⟧` contains `x`, satisfies
  `R ∩ xA⟦x⟧ = xR` and `R + xA⟦x⟧ = A⟦x⟧`, then `R̂_(x)` maps onto `A⟦x⟧`, and `R` is almost
  maximal as soon as `A` is linearly compact and every nonzero `r ∈ R` divides a power of `x`
  (`R ⧸ J` is then a quotient of `R ⧸ xᴺR ≅ A⟦x⟧ ⧸ (xᴺ) ≅ Aᴺ`; Zelinsky, *Linearly compact
  modules and rings*, Amer. J. Math. **75** (1953) 79–90, for quotients and finite sums).
* **The ring** (`ringR`): with `x, h_w` (`w ∈ W`) algebraically independent in `k⟦x⟧` over a
  countable `k` (`exists_genRed_algebraicIndependent`: `|W| ≤ |k⟦x⟧| = trdeg_k k⟦x⟧`), put
  `f_w = (w - ε w) + h_w`, `A = k[x, f_w]`, `R = {s ∈ W⟦x⟧ | b s = a, a, b ∈ A, ρ b ≠ 0}`
  (`ρ` = reduction along `ε`, injective on `A`), i.e. `Frac A ∩ W⟦x⟧`.
* **Failure** (`not_P_174_left_completion`): `R̂ ↠ W⟦x⟧ ↠ (O ⧸ t^{1/2}O)⟦x⟧` has nonzero kernel,
  and the target is not linearly compact (`not_P_170_left_powerSeries`, chain `t^{1/(j+3)}`). -/

noncomputable section

namespace DartLean

namespace R_100250

open R_100071

universe u

variable (k : Type u) [Field k]

/-! ### The coefficient ring `W = O ⧸ tO` -/

/-- `W = O ⧸ tO`, `O = k[[t^ℚ≥0]]` the Hahn valuation ring. -/
abbrev W : Type u := hahnO k ⧸ valIdeal k 1

theorem valIdeal_anti {δ δ' : ℚ} (h : δ ≤ δ') : valIdeal k δ' ≤ valIdeal k δ := fun _ ha =>
  le_trans (WithTop.coe_le_coe.mpr h) ha

theorem order_pos_of_coeff_zero {f : hahnO k} (hf : (f : HahnSeries ℚ k) ≠ 0)
    (h0 : (f : HahnSeries ℚ k).coeff 0 = 0) : 0 < (f : HahnSeries ℚ k).order := by
  have h1 : (0 : WithTop ℚ) ≤ HahnSeries.addVal ℚ k f := f.property
  rw [HahnSeries.addVal_apply_of_ne hf, WithTop.coe_nonneg] at h1
  refine lt_of_le_of_ne h1 fun h => ?_
  have := mt HahnSeries.leadingCoeff_eq_zero.mp hf
  rw [HahnSeries.leadingCoeff_eq, ← h] at this
  exact this h0

theorem coeff_zero_eq_zero_of_order_pos {f : HahnSeries ℚ k} (h : 0 < f.order) :
    f.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_order h

theorem order_nonneg (f : hahnO k) (hf : (f : HahnSeries ℚ k) ≠ 0) :
    0 ≤ (f : HahnSeries ℚ k).order := by
  have h1 : (0 : WithTop ℚ) ≤ HahnSeries.addVal ℚ k f := f.property
  rwa [HahnSeries.addVal_apply_of_ne hf, WithTop.coe_nonneg] at h1

/-- The constant coefficient `O → k`, a ring homomorphism. -/
def eps0 : hahnO k →+* k where
  toFun f := (f : HahnSeries ℚ k).coeff 0
  map_one' := by simp
  map_zero' := by simp
  map_add' f g := by simp
  map_mul' f g := by
    change ((f : HahnSeries ℚ k) * g).coeff 0 = _
    by_cases hf : (f : HahnSeries ℚ k) = 0
    · simp [hf]
    by_cases hg : (g : HahnSeries ℚ k) = 0
    · simp [hg]
    have hfg : (f : HahnSeries ℚ k) * g ≠ 0 := mul_ne_zero hf hg
    have ho := HahnSeries.order_mul_of_ne_zero (x := (f : HahnSeries ℚ k)) (y := g)
      (by simpa using hfg)
    rcases (order_nonneg k f hf).eq_or_lt with h1 | h1
    · rcases (order_nonneg k g hg).eq_or_lt with h2 | h2
      · have := HahnSeries.coeff_mul_order_add_order (f : HahnSeries ℚ k) g
        rw [← h1, ← h2, add_zero] at this
        rw [this, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← h1, ← h2]
      · rw [coeff_zero_eq_zero_of_order_pos k h2, mul_zero,
          coeff_zero_eq_zero_of_order_pos k (by rw [ho, ← h1, zero_add]; exact h2)]
    · rw [coeff_zero_eq_zero_of_order_pos k h1, zero_mul,
        coeff_zero_eq_zero_of_order_pos k
          (by rw [ho]; exact add_pos_of_pos_of_nonneg h1 (order_nonneg k g hg))]

theorem eps0_eq_zero_of_mem {f : hahnO k} (hf : f ∈ valIdeal k 1) : eps0 k f = 0 := by
  change (f : HahnSeries ℚ k).coeff 0 = 0
  by_cases h : (f : HahnSeries ℚ k) = 0
  · simp [h]
  refine coeff_zero_eq_zero_of_order_pos k ?_
  have h1 : ((1 : ℚ) : WithTop ℚ) ≤ HahnSeries.addVal ℚ k f := hf
  rw [HahnSeries.addVal_apply_of_ne h, WithTop.coe_le_coe] at h1
  linarith

/-- The residue map `ε : W → k`. -/
def eps : W k →+* k := Ideal.Quotient.lift _ (eps0 k) fun _ h => eps0_eq_zero_of_mem k h

/-- Constants `k → O`. -/
def iota0 : k →+* hahnO k :=
  (HahnSeries.C : k →+* HahnSeries ℚ k).codRestrict (hahnO k).toSubring fun c => by
    change (0 : WithTop ℚ) ≤ HahnSeries.addVal ℚ k (HahnSeries.C c)
    by_cases hc : c = 0
    · simp [hc]
    rw [HahnSeries.addVal_apply_of_ne (by simpa using hc), HahnSeries.order_C]
    exact le_rfl

/-- Constants `ι : k → W`. -/
def iota : k →+* W k := (Ideal.Quotient.mk _).comp (iota0 k)

theorem eps_iota (c : k) : eps k (iota k c) = c := by
  change (HahnSeries.C c : HahnSeries ℚ k).coeff 0 = c
  simp

theorem isUnit_of_eps_ne_zero {w : W k} (hw : eps k w ≠ 0) : IsUnit w := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective w
  have h0 : (f : HahnSeries ℚ k).coeff 0 ≠ 0 := hw
  have hf : (f : HahnSeries ℚ k) ≠ 0 := fun h => h0 (by simp [h])
  have hord : (f : HahnSeries ℚ k).order = 0 :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) (order_nonneg k f hf)
  have hv : HahnSeries.addVal ℚ k (f : HahnSeries ℚ k) = 0 := by
    rw [HahnSeries.addVal_apply_of_ne hf, hord]; rfl
  have hinv : (f : HahnSeries ℚ k)⁻¹ ∈ hahnO k := by
    have h1 : HahnSeries.addVal ℚ k (f : HahnSeries ℚ k) +
        HahnSeries.addVal ℚ k (f : HahnSeries ℚ k)⁻¹ = 0 := by
      rw [← AddValuation.map_mul, mul_inv_cancel₀ hf, AddValuation.map_one]
    rw [hv, zero_add] at h1
    change (0 : WithTop ℚ) ≤ _
    rw [h1]
  have hu : IsUnit f := IsUnit.of_mul_eq_one (b := ⟨_, hinv⟩) (Subtype.ext (mul_inv_cancel₀ hf))
  exact hu.map _

theorem isNilpotent_of_eps_eq_zero {w : W k} (hw : eps k w = 0) : IsNilpotent w := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective w
  have h0 : (f : HahnSeries ℚ k).coeff 0 = 0 := hw
  by_cases hf : (f : HahnSeries ℚ k) = 0
  · exact ⟨1, by rw [pow_one, show f = 0 from Subtype.ext hf, map_zero]⟩
  have hpos := order_pos_of_coeff_zero k hf h0
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / (f : HahnSeries ℚ k).order)
  refine ⟨n, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  change ((1 : ℚ) : WithTop ℚ) ≤ HahnSeries.addVal ℚ k ((f : HahnSeries ℚ k) ^ n)
  rw [AddValuation.map_pow, HahnSeries.addVal_apply_of_ne hf, ← WithTop.coe_nsmul,
    WithTop.coe_le_coe, nsmul_eq_mul]
  rw [div_le_iff₀ hpos] at hn
  linarith

theorem one_notMem_valIdeal {δ : ℚ} (hδ : 0 < δ) : (1 : hahnO k) ∉ valIdeal k δ := by
  intro h
  change ((δ : ℚ) : WithTop ℚ) ≤ HahnSeries.addVal ℚ k 1 at h
  rw [AddValuation.map_one] at h
  exact absurd (WithTop.coe_le_coe.mp h) (not_le.mpr hδ)

instance : Nontrivial (W k) :=
  Ideal.Quotient.nontrivial_iff.mpr fun h => one_notMem_valIdeal k one_pos (h ▸ Submodule.mem_top)

theorem isLinearlyCompact_W : IsLinearlyCompact (W k) (W k) :=
  IsLinearlyCompact.quotient (P_170_left_R_100071 ⟨k⟩) _

/-! ### `W⟦x⟧` has a nonzero ideal with non-linearly-compact quotient -/

/-- `B = (O ⧸ t^{1/2} O)⟦x⟧`. -/
abbrev B : Type u := PowerSeries (hahnO k ⧸ valIdeal k (1 / 2))

theorem addVal_hahnC (j : ℕ) :
    HahnSeries.addVal ℚ k (hahnC k j : HahnSeries ℚ k) = (((1 : ℚ) / (j + 1) : ℚ) : WithTop ℚ) :=
  addVal_single_one k _

theorem hahnC_mem_valIdeal {j : ℕ} {δ : ℚ} (h : δ ≤ 1 / (j + 1)) : hahnC k j ∈ valIdeal k δ := by
  change (δ : WithTop ℚ) ≤ _
  rw [addVal_hahnC]
  exact WithTop.coe_le_coe.mpr h

theorem hahnC_notMem_valIdeal {j : ℕ} {δ : ℚ} (h : 1 / (j + 1) < δ) :
    hahnC k j ∉ valIdeal k δ := by
  intro hm
  change (δ : WithTop ℚ) ≤ _ at hm
  rw [addVal_hahnC] at hm
  exact absurd (WithTop.coe_le_coe.mp hm) (not_le.mpr h)

theorem not_P_171_B : ¬ P_171.left (B k) := by
  rintro ⟨_, h⟩
  let q := Ideal.Quotient.mk (valIdeal k (1 / 2))
  refine not_P_170_left_powerSeries (fun j => q (hahnC k (j + 2))) (fun N hmem => ?_) h
  have himg : (fun j => q (hahnC k (j + 2))) '' Set.Iic N =
      q '' ((fun j => hahnC k (j + 2)) '' Set.Iic N) := by
    rw [Set.image_image]
  rw [himg, ← Ideal.map_span, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    at hmem
  obtain ⟨y, hy, hyq⟩ := hmem
  have hle : Ideal.span ((fun j => hahnC k (j + 2)) '' Set.Iic N) ≤
      valIdeal k (1 / ((N : ℚ) + 3)) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    refine hahnC_mem_valIdeal k ?_
    have hj' : (j : ℚ) ≤ N := by exact_mod_cast (Set.mem_Iic.mp hj)
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hd : hahnC k (N + 1 + 2) - y ∈ valIdeal k (1 / ((N : ℚ) + 3)) := by
    refine valIdeal_anti k ?_ (Ideal.Quotient.eq.mp hyq.symm)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℚ) ≤ N := N.cast_nonneg
    linarith
  have hmem := (valIdeal k _).add_mem hd (hle hy)
  rw [sub_add_cancel] at hmem
  refine hahnC_notMem_valIdeal k ?_ hmem
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- `π : W⟦x⟧ → B`, reduction of coefficients mod `t^{1/2}`. -/
def piB : PowerSeries (W k) →+* B k :=
  PowerSeries.map (Ideal.Quotient.factor (valIdeal_anti k (by norm_num : (1 / 2 : ℚ) ≤ 1)))

theorem piB_surjective : Function.Surjective (piB k) :=
  PowerSeries.map_surjective _ (Ideal.Quotient.factor_surjective _)

/-- `c = t^{1/2} ∈ W`, a nonzero element of `W` killed by `π`. -/
def cHalf : W k := Ideal.Quotient.mk _ (hahnC k 1)

theorem cHalf_ne_zero : cHalf k ≠ 0 := by
  rw [cHalf, Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact hahnC_notMem_valIdeal k (by norm_num)

theorem piB_C_cHalf : piB k (PowerSeries.C (cHalf k)) = 0 := by
  rw [piB, PowerSeries.map_C, cHalf, Ideal.Quotient.factor_mk,
    (Ideal.Quotient.eq_zero_iff_mem).mpr (hahnC_mem_valIdeal k (by norm_num)), map_zero]

/-! ### The nil lemma: series with a unit coefficient divide a power of `x` -/

open PowerSeries in
theorem exists_mul_eq_X_pow {a : PowerSeries (W k)} (ha : PowerSeries.map (eps k) a ≠ 0) :
    ∃ (N : ℕ) (c : PowerSeries (W k)), a * c = X ^ N := by
  classical
  have hex : ∃ j, eps k (coeff j a) ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact ha (PowerSeries.ext fun j => by rw [coeff_map, h j, map_zero])
  set j := Nat.find hex
  have hj : eps k (coeff j a) ≠ 0 := Nat.find_spec hex
  have hlt : ∀ i < j, eps k (coeff i a) = 0 := fun i hi => by
    simpa using Nat.find_min hex hi
  set n : PowerSeries (W k) := ∑ i ∈ Finset.range j, C (coeff i a) * X ^ i with hn
  set u : PowerSeries (W k) := PowerSeries.mk fun i => coeff (i + j) a with hu
  have hcoeffn : ∀ m, coeff m n = if m < j then coeff m a else 0 := by
    intro m
    simp only [hn, map_sum, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have hsplit : a = n + X ^ j * u := by
    ext m
    rw [map_add, hcoeffn, coeff_X_pow_mul', hu, coeff_mk]
    by_cases hm : m < j
    · simp [hm, show ¬ j ≤ m by omega]
    · simp [hm, show j ≤ m by omega, Nat.sub_add_cancel (show j ≤ m by omega)]
  have hnil : IsNilpotent n := isNilpotent_sum fun i hi =>
    Commute.isNilpotent_mul_right (Commute.all _ _)
      ((isNilpotent_of_eps_eq_zero k (hlt i (Finset.mem_range.mp hi))).map C)
  have hunit : IsUnit u := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, hu, coeff_mk, zero_add]
    exact isUnit_of_eps_ne_zero k hj
  obtain ⟨M, hM⟩ := hnil
  have hdvd : a ∣ (X ^ j * u) ^ M := by
    have := sub_dvd_pow_sub_pow (X ^ j * u) (-n) M
    rwa [sub_neg_eq_add, add_comm, ← hsplit, neg_pow, hM, mul_zero, sub_zero] at this
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨j * M, c * ((hunit.unit⁻¹ : (PowerSeries (W k))ˣ) : PowerSeries (W k)) ^ M, ?_⟩
  rw [← mul_assoc, ← hc, mul_pow, mul_assoc, ← mul_pow, IsUnit.mul_val_inv, one_pow, mul_one,
    pow_mul]

theorem eq_zero_of_mul_eq_zero {a s : PowerSeries (W k)} (ha : PowerSeries.map (eps k) a ≠ 0)
    (h : a * s = 0) : s = 0 := by
  obtain ⟨N, c, hc⟩ := exists_mul_eq_X_pow k ha
  have : PowerSeries.X ^ N * s = PowerSeries.X ^ N * 0 := by
    rw [← hc, mul_zero, mul_comm a c, mul_assoc, h, mul_zero]
  exact PowerSeries.X_pow_mul_injective this

/-! ### Dense subrings of `A⟦x⟧` closed under division by `x`

For a subring `R ⊆ S = A⟦x⟧` with `x ∈ R`, `R ∩ xS = xR` and `R + xS = S`, the `(x)`-adic
completion of `R` maps onto `S`, and `R ⧸ xᴺR ≅ S ⧸ xᴺS`. -/

section Dense

open PowerSeries

variable {A : Type u} [CommRing A] (R : Subring (PowerSeries A))

/-- `x` as an element of `R`. -/
abbrev xR (hX : X ∈ R) : R := ⟨X, hX⟩

theorem mem_of_X_pow_mul_mem (hdiv : ∀ s, X * s ∈ R → s ∈ R) :
    ∀ (n : ℕ) (s : PowerSeries A), X ^ n * s ∈ R → s ∈ R
  | 0, s, h => by simpa using h
  | n + 1, s, h => mem_of_X_pow_mul_mem hdiv n s (hdiv _ (by rwa [pow_succ', mul_assoc] at h))

theorem mem_span_pow_iff (hX : X ∈ R) (hdiv : ∀ s, X * s ∈ R → s ∈ R) (n : ℕ) (r : R) :
    r ∈ (Ideal.span {xR R hX}) ^ n ↔ (X : PowerSeries A) ^ n ∣ (r : PowerSeries A) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩
  · rintro ⟨s, hs⟩
    have hsR : s ∈ R := mem_of_X_pow_mul_mem R hdiv n s (hs ▸ r.property)
    exact ⟨⟨s, hsR⟩, Subtype.ext (by simpa using hs)⟩

theorem level_eq (I : Ideal R) (n : ℕ) : (I ^ n • ⊤ : Ideal R) = I ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem exists_mem_X_pow_dvd (hX : X ∈ R) (hconst : ∀ a : A, ∃ r ∈ R, constantCoeff r = a) :
    ∀ (n : ℕ) (s : PowerSeries A), ∃ r ∈ R, (X : PowerSeries A) ^ n ∣ s - r
  | 0, s => ⟨0, R.zero_mem, by simp⟩
  | n + 1, s => by
    obtain ⟨r₀, hr₀, hc⟩ := hconst (constantCoeff s)
    obtain ⟨t, ht⟩ : X ∣ s - r₀ := X_dvd_iff.mpr (by rw [map_sub, hc, sub_self])
    obtain ⟨r', hr', d, hd⟩ := exists_mem_X_pow_dvd hX hconst n t
    refine ⟨r₀ + X * r', R.add_mem hr₀ (R.mul_mem hX hr'), d, ?_⟩
    rw [pow_succ', mul_assoc, ← hd, mul_sub, ← ht]
    ring

variable (hX : X ∈ R) (hdiv : ∀ s, X * s ∈ R → s ∈ R)

/-- A representative of level `n` of a point of the completion. -/
def rep (ξ : AdicCompletion (Ideal.span {xR R hX}) R) (n : ℕ) : R :=
  (Ideal.Quotient.mk_surjective (ξ.val n)).choose

theorem mk_rep (ξ : AdicCompletion (Ideal.span {xR R hX}) R) (n : ℕ) :
    Ideal.Quotient.mk _ (rep R hX ξ n) = ξ.val n :=
  (Ideal.Quotient.mk_surjective (ξ.val n)).choose_spec

include hdiv in
theorem coeff_eq_of_mk_eq {n : ℕ} (a b : R)
    (h : Ideal.Quotient.mk ((Ideal.span {xR R hX}) ^ n • ⊤ : Ideal R) a =
      Ideal.Quotient.mk ((Ideal.span {xR R hX}) ^ n • ⊤ : Ideal R) b) {i : ℕ} (hi : i < n) :
    coeff i (a : PowerSeries A) = coeff i (b : PowerSeries A) := by
  rw [Ideal.Quotient.eq, level_eq, mem_span_pow_iff R hX hdiv, X_pow_dvd_iff] at h
  simpa [sub_eq_zero] using h i hi

include hdiv in
theorem coeff_rep {ξ : AdicCompletion (Ideal.span {xR R hX}) R} {n : ℕ} (r : R)
    (hr : Ideal.Quotient.mk _ r = ξ.val n) {i : ℕ} (hi : i < n) :
    coeff i (r : PowerSeries A) = coeff i (rep R hX ξ (i + 1) : PowerSeries A) := by
  have hc := ξ.property (show i + 1 ≤ n by omega)
  rw [← hr, ← mk_rep R hX ξ (i + 1), AdicCompletion.transitionMap_ideal_mk] at hc
  exact coeff_eq_of_mk_eq R hX hdiv r _ hc (Nat.lt_succ_self i)

/-- The comparison map `R̂ → A⟦x⟧`. -/
def toSeries : AdicCompletion (Ideal.span {xR R hX}) R →+* PowerSeries A where
  toFun ξ := PowerSeries.mk fun i => coeff i (rep R hX ξ (i + 1) : PowerSeries A)
  map_one' := by
    ext i
    rw [coeff_mk, ← coeff_rep R hX hdiv (ξ := 1) (n := i + 1) 1
      (by rw [map_one, AdicCompletion.val_one]) (Nat.lt_succ_self i)]
    rfl
  map_zero' := by
    ext i
    rw [coeff_mk, ← coeff_rep R hX hdiv (ξ := 0) (n := i + 1) 0
      (by rw [map_zero]; rfl) (Nat.lt_succ_self i)]
    simp
  map_add' ξ η := by
    ext i
    rw [coeff_mk, map_add, coeff_mk, coeff_mk,
      ← coeff_rep R hX hdiv (ξ := ξ + η) (n := i + 1) (rep R hX ξ (i + 1) + rep R hX η (i + 1))
      (by rw [map_add, mk_rep, mk_rep]; rfl) (Nat.lt_succ_self i)]
    simp
  map_mul' ξ η := by
    ext i
    rw [coeff_mk, ← coeff_rep R hX hdiv (ξ := ξ * η) (n := i + 1)
      (rep R hX ξ (i + 1) * rep R hX η (i + 1))
      (by rw [map_mul, mk_rep, mk_rep, AdicCompletion.val_mul]) (Nat.lt_succ_self i),
      Subring.coe_mul, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_mk, coeff_mk, coeff_rep R hX hdiv (rep R hX ξ (i + 1)) (mk_rep R hX ξ _)
      (show p.1 < i + 1 by omega),
      coeff_rep R hX hdiv (rep R hX η (i + 1)) (mk_rep R hX η _) (show p.2 < i + 1 by omega)]

theorem toSeries_surjective (hconst : ∀ a : A, ∃ r ∈ R, constantCoeff r = a) :
    Function.Surjective (toSeries R hX hdiv) := by
  intro s
  choose r hr hdvd using fun n => exists_mem_X_pow_dvd R hX hconst n s
  let ξ : AdicCompletion (Ideal.span {xR R hX}) R :=
    ⟨fun n => Ideal.Quotient.mk _ ⟨r n, hr n⟩, fun {m n} hmn => by
      change AdicCompletion.transitionMap _ _ hmn (Ideal.Quotient.mk _ _) = _
      rw [AdicCompletion.transitionMap_ideal_mk, Ideal.Quotient.eq, level_eq,
        mem_span_pow_iff R hX hdiv]
      have h1 := hdvd m
      have h2 := dvd_trans (pow_dvd_pow X hmn) (hdvd n)
      have := dvd_sub h1 h2
      simpa using this⟩
  refine ⟨ξ, PowerSeries.ext fun i => ?_⟩
  change coeff i (PowerSeries.mk fun i => coeff i (rep R hX ξ (i + 1) : PowerSeries A)) = _
  rw [coeff_mk, ← coeff_rep R hX hdiv (ξ := ξ) (n := i + 1) ⟨r (i + 1), hr (i + 1)⟩ rfl
    (Nat.lt_succ_self i)]
  have := (X_pow_dvd_iff.mp (hdvd (i + 1))) i (Nat.lt_succ_self i)
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

end Dense

/-! ### Truncated power series over a linearly compact ring are linearly compact -/

section Trunc

open PowerSeries

variable {A : Type u} [CommRing A]

theorem isLinearlyCompact_quot_X_pow (hA : IsLinearlyCompact A A) (N : ℕ) :
    IsLinearlyCompact (PowerSeries A ⧸ Ideal.span {(X : PowerSeries A) ^ N})
      (PowerSeries A ⧸ Ideal.span {(X : PowerSeries A) ^ N}) := by
  classical
  let K := Ideal.span {(X : PowerSeries A) ^ N}
  let f : (Fin N → A) →ₗ[A] PowerSeries A :=
    { toFun v := ∑ i : Fin N, C (v i) * X ^ (i : ℕ)
      map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
      map_smul' c v := by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.smul_sum,
          smul_eq_C_mul, mul_assoc] }
  let L : (Fin N → A) →ₗ[A] PowerSeries A ⧸ K := (Ideal.Quotient.mkₐ A K).toLinearMap ∘ₗ f
  have hL : Function.Surjective L := by
    intro t
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨fun i => coeff (i : ℕ) s, ?_⟩
    change Ideal.Quotient.mk K (∑ i : Fin N, C (coeff (i : ℕ) s) * X ^ (i : ℕ)) = _
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sum]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨m, hm⟩ (fun b _ hb => ite_eq_right_iff.mpr fun h =>
      absurd (Fin.ext h.symm) hb) (by simp)]
    simp
  have h1 : IsLinearlyCompact A (PowerSeries A ⧸ K) := (hA.funFin N).of_surjective L hL
  exact h1.of_restrictScalars

end Trunc

section AlmostMaximal

open PowerSeries

variable {A : Type u} [CommRing A] (R : Subring (PowerSeries A)) (hX : X ∈ R)
  (hdiv : ∀ s, X * s ∈ R → s ∈ R) (hconst : ∀ a : A, ∃ r ∈ R, constantCoeff r = a)

include hdiv hconst in
/-- **`R` is almost maximal** when every nonzero element divides a power of `x` in `R` and the
coefficient ring is linearly compact: `R ⧸ J` is a quotient of `R ⧸ xᴺR ≅ A[x] ⧸ (xᴺ)`. -/
theorem P_174_left_of (hA : IsLinearlyCompact A A)
    (hmul : ∀ r : R, r ≠ 0 → ∃ N, xR R hX ^ N ∈ Ideal.span {r}) : P_174.left R := by
  refine ⟨inferInstance, fun J hJ => ?_⟩
  obtain ⟨r, hrJ, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨N, hN⟩ := hmul r hr0
  let ψ : R →+* PowerSeries A ⧸ Ideal.span {(X : PowerSeries A) ^ N} :=
    (Ideal.Quotient.mk _).comp R.subtype
  have hψ : Function.Surjective ψ := by
    intro t
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨r', hr', hd⟩ := exists_mem_X_pow_dvd R hX hconst N s
    refine ⟨⟨r', hr'⟩, ?_⟩
    change Ideal.Quotient.mk _ r' = _
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact (dvd_neg.mpr hd).trans (by rw [neg_sub])
  have hker : RingHom.ker ψ ≤ J := by
    intro a ha
    rw [RingHom.mem_ker] at ha
    change Ideal.Quotient.mk _ (a : PowerSeries A) = 0 at ha
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      ← mem_span_pow_iff R hX hdiv, Ideal.span_singleton_pow] at ha
    have hxJ : xR R hX ^ N ∈ J := (Ideal.span_singleton_le_iff_mem J).mpr hrJ hN
    exact (Ideal.span_singleton_le_iff_mem J).mpr hxJ ha
  have hT := isLinearlyCompact_quot_X_pow hA N
  have h1 : P_170.left (R ⧸ RingHom.ker ψ) :=
    P_170.well_defined (RingHom.quotientKerEquivOfSurjective hψ).symm hT
  have h2 : P_170.left ((R ⧸ RingHom.ker ψ) ⧸ J.map (Ideal.Quotient.mk (RingHom.ker ψ))) :=
    IsLinearlyCompact.quotient h1 _
  exact ⟨inferInstance, P_170.well_defined (DoubleQuot.quotQuotEquivQuotOfLE hker) h2⟩

theorem span_xR_ne_top [Nontrivial A] : Ideal.span {xR R hX} ≠ ⊤ := by
  intro h
  have h1 : (1 : R) ∈ Ideal.span {xR R hX} := h ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h1
  have := congrArg (fun r : R => constantCoeff (r : PowerSeries A)) ht
  simp at this

end AlmostMaximal

/-! ### The almost maximal ring `R`

Given `h : W → k⟦x⟧` with `x, h_w` (`w ∈ W`) algebraically independent over `k`, put
`f_w = (w - ε(w)) + h_w ∈ W⟦x⟧`, `A = k[x, f_w]` (the image of `σ`), and
`R = {s ∈ W⟦x⟧ | b s = a for some a, b ∈ A, ρ b ≠ 0}` — informally `Frac A ∩ W⟦x⟧`, where
`ρ : W⟦x⟧ → k⟦x⟧` reduces the coefficients along `ε`. Every `b ∈ A` with `ρ b ≠ 0` divides a power
of `x` (`exists_mul_eq_X_pow`), and `ρ` is injective on `A` (algebraic independence). -/

section Construction

open PowerSeries

variable {k} (h : W k → PowerSeries k)

/-- The generators `x, f_w` of `A`. -/
def gen : Option (W k) → PowerSeries (W k) := fun o =>
  o.elim X fun w => C (w - iota k (eps k w)) + PowerSeries.map (iota k) (h w)

/-- `σ : k[Y_∗] → W⟦x⟧`, `Y_none ↦ x`, `Y_w ↦ f_w`. -/
def sigma : MvPolynomial (Option (W k)) k →+* PowerSeries (W k) :=
  MvPolynomial.eval₂Hom ((C : W k →+* PowerSeries (W k)).comp (iota k)) (gen h)

/-- `ρ : W⟦x⟧ → k⟦x⟧`. -/
abbrev rho : PowerSeries (W k) →+* PowerSeries k := PowerSeries.map (eps k)

/-- The reduced generators `x, h_w`. -/
def genRed : Option (W k) → PowerSeries k := fun o => o.elim X h

theorem eps_comp_iota : (eps k).comp (iota k) = RingHom.id k := RingHom.ext (eps_iota k)

theorem rho_sigma (P : MvPolynomial (Option (W k)) k) :
    rho (sigma h P) = MvPolynomial.aeval (genRed h) P := by
  have : (rho (k := k)).comp (sigma h) = (MvPolynomial.aeval (genRed h)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [sigma, eps_iota]
    · rcases o with _ | w
      · simp [sigma, gen, genRed]
      · simp only [sigma, gen, genRed, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Option.elim_some, map_add, map_C,
          map_sub, eps_iota, sub_self, zero_add, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rw [← RingHom.comp_apply, ← PowerSeries.map_comp, eps_comp_iota, PowerSeries.map_id]
        rfl
  exact congrArg (fun φ => φ P) this

variable (hind : AlgebraicIndependent k (genRed h))

include hind in
theorem rho_sigma_ne_zero {P : MvPolynomial (Option (W k)) k} (hP : sigma h P ≠ 0) :
    rho (sigma h P) ≠ 0 := by
  intro h0
  rw [rho_sigma] at h0
  have : P = 0 := hind (by rw [h0, map_zero])
  exact hP (by rw [this, map_zero])

/-- `R = Frac A ∩ W⟦x⟧`. -/
def ringR : Subring (PowerSeries (W k)) where
  carrier := {s | ∃ P Q, rho (sigma h Q) ≠ 0 ∧ sigma h Q * s = sigma h P}
  mul_mem' := by
    rintro a b ⟨P₁, Q₁, h₁, e₁⟩ ⟨P₂, Q₂, h₂, e₂⟩
    refine ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul, map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    rw [map_mul, map_mul, ← e₁, ← e₂]
    ring
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨P₁, Q₁, h₁, e₁⟩ ⟨P₂, Q₂, h₂, e₂⟩
    refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by rw [map_mul, map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← e₁, ← e₂]
    ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨P, Q, h₁, e⟩
    exact ⟨-P, Q, h₁, by rw [map_neg, ← e, mul_neg]⟩

theorem sigma_mem (P : MvPolynomial (Option (W k)) k) : sigma h P ∈ ringR h :=
  ⟨P, 1, by simp, by simp⟩

theorem X_mem : (X : PowerSeries (W k)) ∈ ringR h := by
  have := sigma_mem h (MvPolynomial.X none)
  simpa [sigma, gen] using this

theorem mem_of_X_mul_mem : ∀ s, (X : PowerSeries (W k)) * s ∈ ringR h → s ∈ ringR h := by
  rintro s ⟨P, Q, hQ, e⟩
  refine ⟨P, Q * MvPolynomial.X none, ?_, ?_⟩
  · rw [map_mul, map_mul]
    exact mul_ne_zero hQ (by simp [sigma, gen, PowerSeries.X_ne_zero])
  · rw [map_mul, ← e]
    simp only [sigma, gen, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Option.elim_none]
    ring

theorem exists_constantCoeff (w : W k) : ∃ r ∈ ringR h, constantCoeff r = w := by
  refine ⟨sigma h (MvPolynomial.X (some w)) +
    sigma h (MvPolynomial.C (eps k w - constantCoeff (h w))),
    (ringR h).add_mem (sigma_mem h _) (sigma_mem h _), ?_⟩
  simp only [sigma, gen, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Option.elim_some,
    MvPolynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply, map_add, constantCoeff_C,
    map_sub]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
  ring

include hind in
theorem exists_pow_mem_span (r : ringR h) (hr : r ≠ 0) :
    ∃ N, xR (ringR h) (X_mem h) ^ N ∈ Ideal.span {r} := by
  obtain ⟨P, Q, hQ, e⟩ := r.property
  have hP : sigma h P ≠ 0 := by
    intro h0
    rw [h0] at e
    exact hr (Subtype.ext (eq_zero_of_mul_eq_zero k hQ e))
  obtain ⟨N, c, hc⟩ := exists_mul_eq_X_pow k (rho_sigma_ne_zero h hind hP)
  have ht : sigma h Q * c ∈ ringR h := by
    refine ⟨Q * MvPolynomial.X none ^ N, P, rho_sigma_ne_zero h hind hP, ?_⟩
    rw [map_mul, map_pow]
    simp only [sigma, gen, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Option.elim_none]
    simp only [sigma, MvPolynomial.coe_eval₂Hom] at hc
    rw [← hc]
    ring
  refine ⟨N, Ideal.mem_span_singleton'.mpr ⟨⟨_, ht⟩, Subtype.ext ?_⟩⟩
  change sigma h Q * c * (r : PowerSeries (W k)) = X ^ N
  rw [mul_comm (sigma h Q), mul_assoc, e, mul_comm, hc]

include hind in
theorem P_174_left_ringR : P_174.left (ringR h) :=
  P_174_left_of (ringR h) (X_mem h) (mem_of_X_mul_mem h) (exists_constantCoeff h)
    (isLinearlyCompact_W k) (exists_pow_mem_span h hind)

theorem not_P_174_left_completion :
    ¬ P_174.left (AdicCompletion (Ideal.span {xR (ringR h) (X_mem h)}) (ringR h)) := by
  let T := toSeries (ringR h) (X_mem h) (mem_of_X_mul_mem h)
  have hT := toSeries_surjective (ringR h) (X_mem h) (mem_of_X_mul_mem h) (exists_constantCoeff h)
  obtain ⟨ξ, hξ⟩ := hT (C (cHalf k))
  refine not_P_174_of_surjective ((piB k).comp T) ((piB_surjective k).comp hT) (fun hbot => ?_)
    (not_P_171_B k)
  have hmem : ξ ∈ RingHom.ker ((piB k).comp T) := by
    rw [RingHom.mem_ker, RingHom.comp_apply]
    change piB k (T ξ) = 0
    rw [hξ, piB_C_cHalf]
  rw [hbot, Ideal.mem_bot] at hmem
  have : C (cHalf k) = 0 := by rw [← hξ, hmem, map_zero]
  exact cHalf_ne_zero k (by simpa using congrArg (coeff 0) this)

end Construction

/-! ### Choosing the transcendentals: `|W| ≤ trdeg_k k⟦x⟧`

For countable `k`, `|W| ≤ |HahnSeries ℚ k| ≤ |ℚ → k| = |ℕ → k| ≤ |k⟦x⟧|`, and a transcendence
basis `B ∋ x` of `k⟦x⟧` over `k` has `|k⟦x⟧| = |k| ⊔ |B| ⊔ ℵ₀ = |B|` (`|k⟦x⟧| > ℵ₀`). -/

section Cardinality

open PowerSeries Cardinal

variable {k}

theorem transcendental_X : Transcendental k (X : PowerSeries k) := by
  rw [transcendental_iff_injective]
  have : (Polynomial.aeval (X : PowerSeries k)) = Polynomial.coeToPowerSeries.algHom (R := k) k :=
    Polynomial.algHom_ext (by simp [Polynomial.coeToPowerSeries.algHom_apply])
  intro p q hpq
  rw [this, Polynomial.coeToPowerSeries.algHom_apply, Polynomial.coeToPowerSeries.algHom_apply,
    Algebra.algebraMap_self, PowerSeries.map_id] at hpq
  exact Polynomial.coe_injective _ hpq

theorem mk_W_le : #(W k) ≤ #(PowerSeries k) := by
  calc #(W k) ≤ #(hahnO k) := mk_le_of_surjective Ideal.Quotient.mk_surjective
    _ ≤ #(HahnSeries ℚ k) := mk_le_of_injective Subtype.val_injective
    _ ≤ #(ℚ → k) := mk_le_of_injective HahnSeries.coeff_injective
    _ = #(ℕ → k) := mk_congr (Equiv.arrowCongr (Denumerable.eqv ℚ) (Equiv.refl k))
    _ ≤ #(PowerSeries k) := mk_le_of_injective (f := PowerSeries.mk) fun a b hab =>
        funext fun n => by simpa using congrArg (coeff n) hab

theorem aleph0_lt_mk_powerSeries : ℵ₀ < #(PowerSeries k) := by
  calc ℵ₀ < 2 ^ ℵ₀ := cantor ℵ₀
    _ ≤ #k ^ ℵ₀ := power_le_power_right (two_le_iff.mpr ⟨0, 1, zero_ne_one⟩)
    _ = #(ℕ → k) := by rw [mk_arrow, mk_nat, lift_aleph0, lift_uzero]
    _ ≤ #(PowerSeries k) := mk_le_of_injective (f := PowerSeries.mk) fun a b hab =>
        funext fun n => by simpa using congrArg (coeff n) hab

theorem exists_genRed_algebraicIndependent [Countable k] :
    ∃ h : W k → PowerSeries k, AlgebraicIndependent k (genRed h) := by
  classical
  have hXind : AlgebraicIndepOn k id ({X} : Set (PowerSeries k)) :=
    (algebraicIndependent_singleton_iff (⟨X, rfl⟩ : ({X} : Set (PowerSeries k)))).mpr
      transcendental_X
  obtain ⟨t, hXt, hB⟩ := exists_isTranscendenceBasis_superset hXind
  let x₀ : t := ⟨X, hXt rfl⟩
  have : Nonempty t := ⟨x₀⟩
  have hcard := hB.lift_cardinalMk_eq_max_lift
  simp only [lift_id] at hcard
  have hk : #k ≤ ℵ₀ := mk_le_aleph0
  have ht : ℵ₀ ≤ #t := by
    by_contra hlt
    have : #(PowerSeries k) ≤ ℵ₀ := by
      rw [hcard]
      exact max_le (max_le hk (le_of_not_ge hlt)) le_rfl
    exact absurd (aleph0_lt_mk_powerSeries (k := k)) (not_lt.mpr this)
  have hWt : #(W k) ≤ #t := by
    refine mk_W_le.trans ?_
    rw [hcard]
    exact max_le (max_le (hk.trans ht) le_rfl) ht
  have hOt : #(Option (W k)) ≤ #t := by
    rw [mk_option]
    exact add_le_of_le ht hWt (one_le_aleph0.trans ht)
  obtain ⟨j⟩ := (le_def _ _).mp hOt
  let j' : Option (W k) → t := fun o => Equiv.swap (j none) x₀ (j o)
  have hj' : Function.Injective j' := (Equiv.injective _).comp j.injective
  refine ⟨fun w => (j' (some w) : PowerSeries k), ?_⟩
  have heq : genRed (fun w => (j' (some w) : PowerSeries k)) = ((↑) : t → PowerSeries k) ∘ j' := by
    funext o
    rcases o with _ | w
    · simp [genRed, j', x₀]
    · rfl
  rw [heq]
  exact hB.1.comp j' hj'

end Cardinality

end R_100250

/-- The parameters of `R_100250`: power series `h_w` with `x, h_w` algebraically independent. -/
structure R_100250.Param where
  h : R_100250.W (ULift.{u} (ZMod 2)) → PowerSeries (ULift.{u} (ZMod 2))
  independent : AlgebraicIndependent (ULift.{u} (ZMod 2)) (R_100250.genRed h)

/-- Vacuity guard: the family is nonempty. -/
instance R_100250.Param.nonempty : Nonempty R_100250.Param.{u} :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ⟨h, hind⟩ := R_100250.exists_genRed_algebraicIndependent (k := ULift.{u} (ZMod 2))
  ⟨⟨h, hind⟩⟩

/-- **R_100250**: the almost maximal ring `R ⊆ W⟦x⟧` over `𝔽₂`. -/
abbrev R_100250 (prm : R_100250.Param.{u}) : Type u := R_100250.ringR prm.h

/-- The parameters of `R_100251`: those of `R_100250`. -/
structure R_100251.Param.{u} extends R_100250.Param.{u}

/-- Vacuity guard: the family is nonempty. -/
instance R_100251.Param.nonempty : Nonempty R_100251.Param.{u} :=
  R_100250.Param.nonempty.map R_100251.Param.mk

/-- **R_100251**: the `(x)`-adic completion of `R_100250`. -/
abbrev R_100251 (prm : R_100251.Param.{u}) : Type u :=
  AdicCompletion (Ideal.span {R_100250.xR (R_100250.ringR prm.h) (R_100250.X_mem prm.h)})
    (R_100250 prm.toParam)

instance (prm : R_100251.Param.{u}) : Nontrivial (R_100251 prm) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (R_100250.toSeries (R_100250.ringR prm.h) (R_100250.X_mem prm.h)
    (R_100250.mem_of_X_mul_mem prm.h)).domain_nontrivial

end DartLean
