module

public import DartLean.Slop.Rings.R_115.Def
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Rings.R_115.DischingerMullerRing
public import DartLean.Slop.Triangular.TriangularJacobson
public import DartLean.Slop.PowerSeries.TrivExtFamilySubsets
public import DartLean.Slop.QuasiFrobenius.FrobeniusLocal
public import DartLean.Slop.Socle.SocleSingularConstructions

@[expose] public section

namespace DartLean

/-- **Nilpotents** of `RING_000115`: the elements with zero `S`-coordinate. -/
@[dart_ring_fact]
theorem R_115_nilpotents_eq (prm : R_115.Param.{u}) :
    nilpotents (R_115 prm) = {x | TrivSqZeroExt.fst x = 0} := by
  have : NoZeroDivisors (R_115.Series prm) :=
    R_115.noZeroDivisors_series prm
  exact nilpotents_trivSqZeroExt_of_isReduced (R := R_115.Series prm) (M := R_115.Cogen prm)

/-- **The prime radical** (`SUBSET_000011`): the elements with vanishing diagonal, since the
diagonal is reduced and the off-diagonal part is a nilpotent ideal. -/
theorem R_115_mem_primeRadical_iff (prm : R_115.Param.{u}) (x : (R_115 prm)) :
    x ∈ primeRadical (R_115 prm) ↔ TrivSqZeroExt.fst x = 0 := by
  have : NoZeroDivisors (R_115.Series prm) :=
    R_115.noZeroDivisors_series prm
  exact TrivSqZeroExt.mem_primeRadical_iff_of_isReduced (R := R_115.Series prm) (M := R_115.Cogen prm) (x := x)

/-- `primeRadical (R_115 prm)` as a set (`R_115_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_115_primeRadical_eq (prm : R_115.Param.{u}) :
    (primeRadical (R_115 prm) : Set ((R_115 prm))) = {x : (R_115 prm) | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_115_mem_primeRadical_iff (x := y)

/-! ## Units, the radical, zero divisors (`SUB_1`, `SUB_2`, `SUB_9`, `SUB_10`)

`x = (s, e)` is a unit iff `s` is, iff `s₀ ≠ 0` (`LeftSkewPowerSeries.isUnit_iff_isUnit_coeff_zero`);
the non-units are closed under addition, so `R` is local with `J(R) = {s₀ = 0}`.  A non-unit
kills `X⁰ = (0, single 0 1)` on the left (`s · X⁰ = X⁰ s₀`), so it is a zero divisor. -/

namespace R_115.Sub

open _root_.TrivSqZeroExt LeftSkewPowerSeries SkewInversePoly

variable {prm : R_115.Param.{u}}

theorem isUnit_iff (x : R_115 prm) :
    IsUnit x ↔ (TrivSqZeroExt.fst x : R_115.Series prm).coeff 0 ≠ 0 := by
  refine (isUnit_iff_isUnit_fst (R := R_115.Series prm) (M := R_115.Cogen prm)
    (x := (show TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm) from x))).trans ?_
  rw [isUnit_iff_isUnit_coeff_zero, isUnit_iff_ne_zero]

instance isLocalRing (prm : R_115.Param.{u}) : IsLocalRing (R_115 prm) :=
  IsLocalRing.of_nonunits_add fun a b ha hb => by
    rw [mem_nonunits_iff, isUnit_iff, not_not] at ha hb ⊢
    change (TrivSqZeroExt.fst a + TrivSqZeroExt.fst b : R_115.Series prm).coeff 0 = 0
    rw [LeftSkewPowerSeries.coeff_add, ha, hb, add_zero]

theorem not_isUnit_iff (x : R_115 prm) :
    ¬ IsUnit x ↔ (TrivSqZeroExt.fst x : R_115.Series prm).coeff 0 = 0 := by
  rw [isUnit_iff, not_not]

end R_115.Sub

/-- **`SUB_2` (units) for `RING_000115`**: `s + e` is a unit iff `s₀ ≠ 0`. -/
theorem R_115_mem_units_iff (prm : R_115.Param.{u}) (x : R_115 prm) :
    x ∈ units (R_115 prm) ↔ (TrivSqZeroExt.fst x : R_115.Series prm).coeff 0 ≠ 0 :=
  R_115.Sub.isUnit_iff x

/-- `units (R_115 prm)` as a set (`R_115_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_115_units_eq (prm : R_115.Param.{u}) :
    (units (R_115 prm) : Set (R_115 prm)) =
      {x : R_115 prm | (TrivSqZeroExt.fst x : R_115.Series prm).coeff 0 ≠ 0} :=
  Set.ext fun y => R_115_mem_units_iff (x := y)

/-- **`SUB_1` (Jacobson radical) for `RING_000115`**: `{s + e : s₀ = 0}` (`R` is local). -/
theorem R_115_mem_jacobson_iff (prm : R_115.Param.{u}) (x : R_115 prm) :
    x ∈ Ring.jacobson (R_115 prm) ↔ (TrivSqZeroExt.fst x : R_115.Series prm).coeff 0 = 0 := by
  rw [IsLocalRing.jacobson_eq_nonunitsIdeal, IsLocalRing.mem_nonunitsIdeal]
  exact R_115.Sub.not_isUnit_iff x

/-- `Ring.jacobson (R_115 prm)` as a set (`R_115_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_115_jacobson_eq (prm : R_115.Param.{u}) :
    (Ring.jacobson (R_115 prm) : Set (R_115 prm)) =
      {x : R_115 prm | (TrivSqZeroExt.fst x : R_115.Series prm).coeff 0 = 0} :=
  Set.ext fun y => R_115_mem_jacobson_iff (x := y)

/-- **`SUB_10` (maximal ideal) for `RING_000115`**: the unique maximal ideal, `{s + e : s₀ = 0}`. -/
theorem R_115_mem_maximalIdeal_iff (prm : R_115.Param.{u}) (x : R_115 prm) :
    x ∈ IsLocalRing.nonunitsIdeal (R_115 prm) ↔
      (TrivSqZeroExt.fst x : R_115.Series prm).coeff 0 = 0 := by
  rw [IsLocalRing.mem_nonunitsIdeal]
  exact R_115.Sub.not_isUnit_iff x

@[dart_ring_fact]
theorem R_115_maximalIdeal_eq (prm : R_115.Param.{u}) :
    (IsLocalRing.nonunitsIdeal (R_115 prm) : Set (R_115 prm)) = {x | (TrivSqZeroExt.fst x : R_115.Series prm).coeff 0 = 0} :=
  Set.ext (R_115_mem_maximalIdeal_iff prm)

/-- **`SUB_9` (zero divisors) for `RING_000115`**: the non-units `{s + e : s₀ = 0}`. -/
theorem R_115_mem_zeroDivisors_iff (prm : R_115.Param.{u}) (x : R_115 prm) :
    x ∈ zeroDivisors (R_115 prm) ↔ (TrivSqZeroExt.fst x : R_115.Series prm).coeff 0 = 0 := by
  constructor
  · intro hx
    rw [← R_115.Sub.not_isUnit_iff]
    exact fun hu => hx hu.mem_nonZeroDivisors
  · intro h0 hreg
    let y : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm) :=
      TrivSqZeroExt.inr (SkewInversePoly.single 0 1)
    have hxy : (show TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm) from x) * y = 0 := by
      ext
      · simp [y]
      · simp only [y, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr,
          MulOpposite.op_zero, zero_smul, add_zero, TrivSqZeroExt.snd_zero,
          SkewInversePoly.smul_def, SkewInversePoly.leftAct_single_zero]
        rw [h0, zero_mul, SkewInversePoly.single_zero_right]
    have := (mem_nonZeroDivisors_iff.mp hreg).1 (show R_115 prm from y) hxy
    have h1 := congrArg (fun z : TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm) =>
      (TrivSqZeroExt.snd z).coeff 0) this
    simp [y] at h1

/-- `zeroDivisors (R_115 prm)` as a set (`R_115_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_115_zeroDivisors_eq (prm : R_115.Param.{u}) :
    (zeroDivisors (R_115 prm) : Set (R_115 prm)) =
      {x : R_115 prm | (TrivSqZeroExt.fst x : R_115.Series prm).coeff 0 = 0} :=
  Set.ext fun y => R_115_mem_zeroDivisors_iff (x := y)

/-! ## Socles and singular ideals (`SUB_5`–`SUB_8`)

Write `Q = 0 ⋉ X⁰K = {(0, X⁰c)}`.  On both sides `Q` is the socle and it is essential:

* `(0, X⁰c)` spans the minimal one-sided ideal `Q` (`s · X⁰c = X⁰ s₀c`, `X⁰c · s = X⁰ c s₀`);
* an element `(s, e)` with `s ≠ 0` lies in no minimal one-sided ideal (multiplying by `X` gives a
  generator not dividing it back), and for `e ≠ 0` with top index `M`, `Xᴹ · e = X⁰ e_M` and
  `e · (e_M⁻¹ Xᴹ) = X⁰ βᴹ(1) = X⁰`, so the one-sided ideal generated by `(0, e)` meets `Q`;
* for `s ≠ 0` of order `a`, `X⁻ᵃ s_a⁻¹ · s = X⁰` and `s · X⁻ᵃ s_a⁻¹ = X⁰`.

Hence each singular ideal is the annihilator of `Q`, which is `{s₀ = 0} = J(R)` on both sides —
matching Dischinger–Müller's `soc(ₛE) = X⁰K = soc(E_S)` (p. 1225, (7)). -/

namespace R_115.Sub

open _root_.TrivSqZeroExt LeftSkewPowerSeries SkewInversePoly

variable {prm : R_115.Param.{u}}

local notation "Rg" => TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)

/-- The monomial `c Xᴹ`. -/
noncomputable def mono (M : ℕ) (c : R_115.Coeffs prm) : R_115.Series prm :=
  LeftSkewPowerSeries.ofCoeff fun d => if d = M then c else 0

theorem mul_inr' (x : Rg) (e : R_115.Cogen prm) : x * inr e = inr (leftAct x.fst e) := by
  ext <;> simp

theorem inr_mul' (e : R_115.Cogen prm) (x : Rg) : inr e * x = inr (rightAct e x.fst) := by
  ext <;> simp

theorem beta_iterate_one (M : ℕ) : (⇑(R_115.beta prm))^[M] 1 = 1 :=
  Function.iterate_fixed (R_115.beta_one prm) M

/-- `Xᴹ · e = X⁰ e_M` when `e` vanishes above `M`. -/
theorem leftAct_mono_top {e : R_115.Cogen prm} {M : ℕ} (hM : ∀ j, M < j → e.coeff j = 0) :
    leftAct (mono M 1) e = single 0 (e.coeff M) := by
  ext m
  rw [coeff_leftAct (N := M) _ hM m, Finset.sum_eq_single M]
  · simp only [mono, ite_true, _root_.iterate_map_one, one_mul, coeff_single]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [hM (m + M) (by omega), ite_eq_right (by omega)]
  · intro d _ hd
    simp [mono, hd]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- `e · (c Xᴹ) = X⁰ βᴹ(e_M c)` when `e` vanishes above `M`. -/
theorem rightAct_mono_top {e : R_115.Cogen prm} {M : ℕ} (hM : ∀ j, M < j → e.coeff j = 0)
    (c : R_115.Coeffs prm) :
    rightAct e (mono M c) = single 0 ((⇑(R_115.beta prm))^[M] (e.coeff M * c)) := by
  ext m
  rw [coeff_rightAct (N := M) _ hM m, Finset.sum_eq_single M]
  · simp only [mono, ite_true, coeff_single]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [hM (m + M) (by omega), ite_eq_right (by omega), zero_mul, AlphaSection.iterate_map_zero]
  · intro d _ hd
    simp [mono, hd]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- `s · X⁻ᵃc = X⁰ s_a c` when `s` has order `a`. -/
theorem leftAct_single_order {s : R_115.Series prm} {a : ℕ} (ha : ∀ i < a, s.coeff i = 0)
    (c : R_115.Coeffs prm) :
    leftAct s (single a c : R_115.Cogen prm) = single 0 (s.coeff a * c) := by
  ext m
  rw [coeff_leftAct_single, coeff_single]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · by_cases hma : m ≤ a
    · rw [ite_eq_left hma, ha (a - m) (by omega), _root_.iterate_map_zero, zero_mul, ite_eq_right (by omega)]
    · rw [ite_eq_right hma, ite_eq_right (by omega)]

/-- `X⁻ᵃc · s = X⁰ βᵃ(c s_a)` when `s` has order `a`. -/
theorem rightAct_single_order {s : R_115.Series prm} {a : ℕ} (ha : ∀ i < a, s.coeff i = 0)
    (c : R_115.Coeffs prm) :
    rightAct (single a c : R_115.Cogen prm) s =
      single 0 ((⇑(R_115.beta prm))^[a] (c * s.coeff a)) := by
  ext m
  rw [coeff_rightAct_single, coeff_single]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · by_cases hma : m ≤ a
    · rw [ite_eq_left hma, ha (a - m) (by omega), mul_zero, AlphaSection.iterate_map_zero,
        ite_eq_right (by omega)]
    · rw [ite_eq_right hma, ite_eq_right (by omega)]

theorem single_ne_zero {c : R_115.Coeffs prm} (hc : c ≠ 0) :
    (single 0 c : R_115.Cogen prm) ≠ 0 := fun h => hc (by
  have := congrArg (fun e : R_115.Cogen prm => e.coeff 0) h
  simpa using this)

theorem inr_single_ne_zero {c : R_115.Coeffs prm} (hc : c ≠ 0) :
    (inr (single 0 c) : Rg) ≠ 0 := fun h =>
  single_ne_zero hc (inr_injective (h.trans (inr_zero _).symm))

/-- The predicate cutting out `Q = 0 ⋉ X⁰K`. -/
def InQ (x : Rg) : Prop := x.fst = 0 ∧ ∀ i, i ≠ 0 → x.snd.coeff i = 0

theorem inQ_iff (x : Rg) : InQ x ↔ x = inr (single 0 (x.snd.coeff 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine TrivSqZeroExt.ext (by simpa using h1) (SkewInversePoly.ext fun i => ?_)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [h2 i hi.ne']; simp [show (0 : ℕ) ≠ i by omega]
  · intro h
    rw [h]
    refine ⟨rfl, fun i hi => ?_⟩
    simp [Ne.symm hi]

theorem inQ_inr_single (c : R_115.Coeffs prm) : InQ (inr (single 0 c) : Rg) :=
  ⟨rfl, fun i hi => by simp [Ne.symm hi]⟩

theorem X_coeff_zero : (LeftSkewPowerSeries.X : R_115.Series prm).coeff 0 = 0 := by simp

theorem X_ne_zero : (LeftSkewPowerSeries.X : R_115.Series prm) ≠ 0 := fun h => by
  have := congrArg (fun f : R_115.Series prm => f.coeff 1) h
  simp at this

/-- `X` has no left inverse: `(r X)₀ = r₀ X₀ = 0`. -/
theorem mul_X_ne_one (r : R_115.Series prm) : r * LeftSkewPowerSeries.X ≠ 1 := fun h => by
  have := congrArg (fun f : R_115.Series prm => f.coeff 0) h
  simp only [coeff_zero_mul, X_coeff_zero, mul_zero, coeff_one, ite_true] at this
  exact zero_ne_one this

/-- `X` has no right inverse: `(X r)₀ = X₀ r₀ = 0`. -/
theorem X_mul_ne_one (r : R_115.Series prm) : LeftSkewPowerSeries.X * r ≠ 1 := fun h => by
  have := congrArg (fun f : R_115.Series prm => f.coeff 0) h
  simp only [coeff_zero_mul, X_coeff_zero, zero_mul, coeff_one, ite_true] at this
  exact zero_ne_one this

theorem isAtom_span_inr_single {c : R_115.Coeffs prm} (hc : c ≠ 0) :
    IsAtom (Ideal.span {(inr (single 0 c) : Rg)}) := by
  refine ⟨by rw [Ne, Ideal.span_singleton_eq_bot]; exact inr_single_ne_zero hc, fun K hK => ?_⟩
  by_contra hK0
  obtain ⟨W, hWK, hW0⟩ := (Submodule.ne_bot_iff K).mp hK0
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hK.le hWK)
  rw [mul_inr', leftAct_single_zero] at hWK hW0
  set c' := r.fst.coeff 0 * c
  have hc' : c' ≠ 0 := fun h => hW0 (by rw [h, single_zero_right, inr_zero])
  have hgen : (inr (single 0 c) : Rg) ∈ K := by
    have := K.smul_mem (inl (LeftSkewPowerSeries.C (c * c'⁻¹))) hWK
    rwa [smul_eq_mul, mul_inr', leftAct_single_zero, fst_inl, coeff_C, ite_eq_left rfl, mul_assoc,
      inv_mul_cancel₀ hc', mul_one] at this
  exact hK.ne (le_antisymm hK.le ((Ideal.span_singleton_le_iff_mem _).mpr hgen))

theorem isAtom_span_op_inr_single {c : R_115.Coeffs prm} (hc : c ≠ 0) :
    IsAtom (Ideal.span {MulOpposite.op (inr (single 0 c) : Rg)}) := by
  refine ⟨by
    rw [Ne, Ideal.span_singleton_eq_bot, MulOpposite.op_eq_zero_iff]
    exact inr_single_ne_zero hc, fun K hK => ?_⟩
  by_contra hK0
  obtain ⟨W, hWK, hW0⟩ := (Submodule.ne_bot_iff K).mp hK0
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hK.le hWK)
  rw [← MulOpposite.op_unop r, ← MulOpposite.op_mul, inr_mul', rightAct_single_zero] at hWK hW0
  set c' := c * r.unop.fst.coeff 0
  have hc' : c' ≠ 0 := fun h => hW0 (by rw [h, single_zero_right, inr_zero, MulOpposite.op_zero])
  have hgen : MulOpposite.op (inr (single 0 c) : Rg) ∈ K := by
    have := K.smul_mem (MulOpposite.op (inl (LeftSkewPowerSeries.C (c'⁻¹ * c)))) hWK
    rwa [smul_eq_mul, ← MulOpposite.op_mul, inr_mul', rightAct_single_zero, fst_inl, coeff_C,
      ite_eq_left rfl, ← mul_assoc, mul_inv_cancel₀ hc', one_mul] at this
  exact hK.ne (le_antisymm hK.le ((Ideal.span_singleton_le_iff_mem _).mpr hgen))

theorem mem_socle_iff (x : Rg) : x ∈ Ring.socle Rg ↔ InQ x := by
  constructor
  · intro hx
    let L : Ideal Rg :=
      { carrier := {W | InQ W}
        zero_mem' := ⟨rfl, fun i _ => rfl⟩
        add_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun i hi => by
          simp [ha.2 i hi, hb.2 i hi]⟩
        smul_mem' := fun r W hW => by
          rw [Set.mem_ofPred_eq, inQ_iff] at hW
          rw [Set.mem_ofPred_eq, smul_eq_mul, hW, mul_inr', leftAct_single_zero]
          exact inQ_inr_single _ }
    suffices Ring.socle Rg ≤ L from this hx
    rw [socle_eq_sSup_atoms]
    refine sSup_le fun A hA W hWA => ?_
    change InQ W
    have hgen : ∀ V ∈ A, V ≠ 0 → ∃ r : Rg, r * V = W := fun V hV hV0 => by
      have hspan : Ideal.span {V} = A :=
        (hA.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hV)).resolve_left
          (by rwa [Ideal.span_singleton_eq_bot])
      rw [← hspan] at hWA
      exact Ideal.mem_span_singleton'.mp hWA
    by_cases hf : W.fst = 0
    · obtain ⟨e, rfl⟩ : ∃ e, W = inr e := ⟨W.snd, TrivSqZeroExt.ext hf rfl⟩
      by_cases he : e = 0
      · rw [he, inr_zero]
        exact ⟨rfl, fun i _ => rfl⟩
      obtain ⟨M, hM0, hM⟩ := exists_top he
      have hV : inl (mono M 1) * inr e = (inr (single 0 (e.coeff M)) : Rg) := by
        rw [mul_inr', fst_inl, leftAct_mono_top hM]
      have hVA : (inr (single 0 (e.coeff M)) : Rg) ∈ A := by
        rw [← hV]; exact A.mul_mem_left _ hWA
      obtain ⟨r, hr⟩ := hgen _ hVA (inr_single_ne_zero hM0)
      rw [← hr, mul_inr', leftAct_single_zero]
      exact inQ_inr_single _
    · exfalso
      have hV0 : inl LeftSkewPowerSeries.X * W ≠ 0 := fun h => by
        have := congrArg TrivSqZeroExt.fst h
        rw [fst_mul, fst_inl, fst_zero] at this
        exact (mul_ne_zero X_ne_zero hf) this
      obtain ⟨r, hr⟩ := hgen (inl LeftSkewPowerSeries.X * W) (A.mul_mem_left _ hWA) hV0
      have h1 := congrArg TrivSqZeroExt.fst hr
      rw [fst_mul, fst_mul, fst_inl, ← mul_assoc] at h1
      have h2 : (r.fst * LeftSkewPowerSeries.X - 1) * W.fst = 0 := by
        rw [sub_mul, h1, one_mul, sub_self]
      exact mul_X_ne_one r.fst (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hf))
  · intro hx
    rw [inQ_iff] at hx
    by_cases hc : x.snd.coeff 0 = 0
    · rw [hx, hc, single_zero_right, inr_zero]; exact zero_mem _
    · have hle : Ideal.span {(inr (single 0 (x.snd.coeff 0)) : Rg)} ≤ Ring.socle Rg := by
        rw [socle_eq_sSup_atoms]
        exact le_sSup (isAtom_span_inr_single hc)
      rw [hx]
      exact hle (Ideal.subset_span rfl)

theorem op_mem_socle_op_iff (x : Rg) : MulOpposite.op x ∈ Ring.socle Rgᵐᵒᵖ ↔ InQ x := by
  constructor
  · intro hx
    let L : Ideal Rgᵐᵒᵖ :=
      { carrier := {W | InQ W.unop}
        zero_mem' := ⟨rfl, fun i _ => rfl⟩
        add_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun i hi => by
          simp [ha.2 i hi, hb.2 i hi]⟩
        smul_mem' := fun r W hW => by
          rw [Set.mem_ofPred_eq, inQ_iff] at hW
          rw [Set.mem_ofPred_eq, smul_eq_mul, MulOpposite.unop_mul, hW, inr_mul',
            rightAct_single_zero]
          exact inQ_inr_single _ }
    suffices Ring.socle Rgᵐᵒᵖ ≤ L from this hx
    rw [socle_eq_sSup_atoms]
    refine sSup_le fun A hA W' hWA => ?_
    obtain ⟨W, rfl⟩ := MulOpposite.op_surjective W'
    change InQ W
    have hgen : ∀ V : Rg, MulOpposite.op V ∈ A → V ≠ 0 → ∃ r : Rg, V * r = W := fun V hV hV0 => by
      have hspan : Ideal.span {MulOpposite.op V} = A :=
        (hA.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hV)).resolve_left
          (by rwa [Ideal.span_singleton_eq_bot, MulOpposite.op_eq_zero_iff])
      rw [← hspan] at hWA
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hWA
      exact ⟨r.unop, by rw [← MulOpposite.op_inj, MulOpposite.op_mul, MulOpposite.op_unop, hr]⟩
    have hmem : ∀ t : Rg, MulOpposite.op (W * t) ∈ A := fun t => by
      rw [MulOpposite.op_mul]
      exact A.smul_mem _ hWA
    by_cases hf : W.fst = 0
    · obtain ⟨e, rfl⟩ : ∃ e, W = inr e := ⟨W.snd, TrivSqZeroExt.ext hf rfl⟩
      by_cases he : e = 0
      · rw [he, inr_zero]
        exact ⟨rfl, fun i _ => rfl⟩
      obtain ⟨M, hM0, hM⟩ := exists_top he
      have hV : inr e * inl (mono M (e.coeff M)⁻¹) = (inr (single 0 1) : Rg) := by
        rw [inr_mul', fst_inl, rightAct_mono_top hM, mul_inv_cancel₀ hM0, beta_iterate_one]
      have hVA : MulOpposite.op (inr (single 0 1) : Rg) ∈ A := by rw [← hV]; exact hmem _
      obtain ⟨r, hr⟩ := hgen _ hVA (inr_single_ne_zero one_ne_zero)
      rw [← hr, inr_mul', rightAct_single_zero]
      exact inQ_inr_single _
    · exfalso
      have hV0 : W * inl LeftSkewPowerSeries.X ≠ 0 := fun h => by
        have := congrArg TrivSqZeroExt.fst h
        rw [fst_mul, fst_inl, fst_zero] at this
        exact (mul_ne_zero hf X_ne_zero) this
      obtain ⟨r, hr⟩ := hgen (W * inl LeftSkewPowerSeries.X) (hmem _) hV0
      have h1 := congrArg TrivSqZeroExt.fst hr
      rw [fst_mul, fst_mul, fst_inl, mul_assoc] at h1
      have h2 : W.fst * (LeftSkewPowerSeries.X * r.fst - 1) = 0 := by
        rw [mul_sub, h1, mul_one, sub_self]
      exact X_mul_ne_one r.fst (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hf))
  · intro hx
    rw [inQ_iff] at hx
    by_cases hc : x.snd.coeff 0 = 0
    · rw [hx, hc, single_zero_right, inr_zero, MulOpposite.op_zero]; exact zero_mem _
    · have hle : Ideal.span {MulOpposite.op (inr (single 0 (x.snd.coeff 0)) : Rg)} ≤
          Ring.socle Rgᵐᵒᵖ := by
        rw [socle_eq_sSup_atoms]
        exact le_sSup (isAtom_span_op_inr_single hc)
      rw [hx]
      exact hle (Ideal.subset_span rfl)

theorem isEssential_socle : IsEssential (Ring.socle Rg) := by
  refine isEssential_of_forall_exists_smul fun y hy => ?_
  by_cases hf : y.fst = 0
  · obtain ⟨e, rfl⟩ : ∃ e, y = inr e := ⟨y.snd, TrivSqZeroExt.ext hf rfl⟩
    have he : e ≠ 0 := fun h => hy (by rw [h, inr_zero])
    obtain ⟨M, hM0, hM⟩ := exists_top he
    have hV : inl (mono M 1) * inr e = (inr (single 0 (e.coeff M)) : Rg) := by
      rw [mul_inr', fst_inl, leftAct_mono_top hM]
    refine ⟨inl (mono M 1), ?_, ?_⟩
    · rw [smul_eq_mul, hV]; exact inr_single_ne_zero hM0
    · rw [smul_eq_mul, hV, mem_socle_iff]; exact inQ_inr_single _
  · obtain ⟨a, ha0, ha⟩ := LeftSkewPowerSeries.exists_order hf
    have hV : inr (single a (y.fst.coeff a)⁻¹) * y = inr (single 0 1) := by
      rw [inr_mul', rightAct_single_order ha, inv_mul_cancel₀ ha0, beta_iterate_one]
    refine ⟨inr (single a (y.fst.coeff a)⁻¹), ?_, ?_⟩
    · rw [smul_eq_mul, hV]; exact inr_single_ne_zero one_ne_zero
    · rw [smul_eq_mul, hV, mem_socle_iff]; exact inQ_inr_single _

theorem isEssential_socle_op : IsEssential (Ring.socle Rgᵐᵒᵖ) := by
  refine isEssential_of_forall_exists_smul fun Y hY => ?_
  obtain ⟨y, rfl⟩ := MulOpposite.op_surjective Y
  have hy : y ≠ 0 := fun h => hY (by rw [h, MulOpposite.op_zero])
  have key : ∀ t : Rg, y * t = inr (single 0 1) →
      ∃ r : Rgᵐᵒᵖ, r • MulOpposite.op y ≠ 0 ∧ r • MulOpposite.op y ∈ Ring.socle Rgᵐᵒᵖ :=
    fun t ht => ⟨MulOpposite.op t, by
      rw [smul_eq_mul, ← MulOpposite.op_mul, ht, Ne, MulOpposite.op_eq_zero_iff]
      exact inr_single_ne_zero one_ne_zero, by
      rw [smul_eq_mul, ← MulOpposite.op_mul, ht, op_mem_socle_op_iff]
      exact inQ_inr_single _⟩
  by_cases hf : y.fst = 0
  · obtain ⟨e, rfl⟩ : ∃ e, y = inr e := ⟨y.snd, TrivSqZeroExt.ext hf rfl⟩
    have he : e ≠ 0 := fun h => hy (by rw [h, inr_zero])
    obtain ⟨M, hM0, hM⟩ := exists_top he
    refine key (inl (mono M (e.coeff M)⁻¹)) ?_
    rw [inr_mul', fst_inl, rightAct_mono_top hM, mul_inv_cancel₀ hM0, beta_iterate_one]
  · obtain ⟨a, ha0, ha⟩ := LeftSkewPowerSeries.exists_order hf
    refine key (inr (single a (y.fst.coeff a)⁻¹)) ?_
    rw [mul_inr', leftAct_single_order ha, mul_inv_cancel₀ ha0]

theorem mem_singularIdeal_iff (x : Rg) : x ∈ singularIdeal Rg ↔ x.fst.coeff 0 = 0 := by
  rw [mem_singularIdeal_iff_of_isEssential_socle isEssential_socle]
  constructor
  · intro h
    have := h _ ((mem_socle_iff _).mpr (inQ_inr_single 1))
    rw [inr_mul', rightAct_single_zero, one_mul] at this
    by_contra h0
    exact inr_single_ne_zero h0 this
  · intro h s hs
    rw [(inQ_iff s).mp ((mem_socle_iff s).mp hs), inr_mul', rightAct_single_zero, h, mul_zero,
      single_zero_right, inr_zero]

theorem op_mem_singularIdeal_op_iff (x : Rg) :
    MulOpposite.op x ∈ singularIdeal Rgᵐᵒᵖ ↔ x.fst.coeff 0 = 0 := by
  rw [mem_singularIdeal_iff_of_isEssential_socle isEssential_socle_op]
  constructor
  · intro h
    have := h _ ((op_mem_socle_op_iff _).mpr (inQ_inr_single 1))
    rw [← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff, mul_inr', leftAct_single_zero,
      mul_one] at this
    by_contra h0
    exact inr_single_ne_zero h0 this
  · intro h S hS
    obtain ⟨s, rfl⟩ := MulOpposite.op_surjective S
    rw [← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff,
      (inQ_iff s).mp ((op_mem_socle_op_iff s).mp hS), mul_inr', leftAct_single_zero, h, zero_mul,
      single_zero_right, inr_zero]

end R_115.Sub

/-- **`SUB_8` (left socle) for `RING_000115`**: `0 ⋉ X⁰K`, the elements `(0, e)` with `e`
concentrated in degree `X⁰`. -/
theorem R_115_mem_socle_iff (prm : R_115.Param.{u}) (x : R_115 prm) :
    x ∈ Ring.socle (R_115 prm) ↔
      TrivSqZeroExt.fst x = 0 ∧ ∀ i, i ≠ 0 → (TrivSqZeroExt.snd x : R_115.Cogen prm).coeff i = 0 :=
  R_115.Sub.mem_socle_iff (prm := prm) x

/-- `Ring.socle (R_115 prm)` as a set (`R_115_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_115_socle_eq (prm : R_115.Param.{u}) :
    (Ring.socle (R_115 prm) : Set (R_115 prm)) =
      {x : R_115 prm | TrivSqZeroExt.fst x = 0 ∧ ∀ i, i ≠ 0 →
        (TrivSqZeroExt.snd x : R_115.Cogen prm).coeff i = 0} :=
  Set.ext fun y => R_115_mem_socle_iff (x := y)

/-- **`SUB_7` (right socle) for `RING_000115`**: also `0 ⋉ X⁰K`. -/
theorem R_115_mem_socle_op_iff (prm : R_115.Param.{u}) (X : (R_115 prm)ᵐᵒᵖ) :
    X ∈ Ring.socle (R_115 prm)ᵐᵒᵖ ↔
      TrivSqZeroExt.fst X.unop = 0 ∧
        ∀ i, i ≠ 0 → (TrivSqZeroExt.snd X.unop : R_115.Cogen prm).coeff i = 0 :=
  R_115.Sub.op_mem_socle_op_iff (prm := prm) X.unop

/-- `Ring.socle (R_115 prm)ᵐᵒᵖ` as a set (`R_115_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_115_socle_op_eq (prm : R_115.Param.{u}) :
    (Ring.socle (R_115 prm)ᵐᵒᵖ : Set ((R_115 prm)ᵐᵒᵖ)) =
      {X : (R_115 prm)ᵐᵒᵖ | TrivSqZeroExt.fst X.unop = 0 ∧ ∀ i, i ≠ 0 →
        (TrivSqZeroExt.snd X.unop : R_115.Cogen prm).coeff i = 0} :=
  Set.ext fun y => R_115_mem_socle_op_iff (X := y)

/-- **`SUB_6` (left singular ideal) for `RING_000115`**: `J(R) = {s + e : s₀ = 0}`. -/
theorem R_115_mem_singularIdeal_iff (prm : R_115.Param.{u}) (x : R_115 prm) :
    x ∈ singularIdeal (R_115 prm) ↔ (TrivSqZeroExt.fst x : R_115.Series prm).coeff 0 = 0 :=
  R_115.Sub.mem_singularIdeal_iff (prm := prm) x

/-- `singularIdeal (R_115 prm)` as a set (`R_115_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_115_singularIdeal_eq (prm : R_115.Param.{u}) :
    (singularIdeal (R_115 prm) : Set (R_115 prm)) =
      {x : R_115 prm | (TrivSqZeroExt.fst x : R_115.Series prm).coeff 0 = 0} :=
  Set.ext fun y => R_115_mem_singularIdeal_iff (x := y)

/-- **`SUB_5` (right singular ideal) for `RING_000115`**: also `J(R) = {s + e : s₀ = 0}`. -/
theorem R_115_mem_singularIdeal_op_iff (prm : R_115.Param.{u}) (X : (R_115 prm)ᵐᵒᵖ) :
    X ∈ singularIdeal (R_115 prm)ᵐᵒᵖ ↔
      (TrivSqZeroExt.fst X.unop : R_115.Series prm).coeff 0 = 0 :=
  R_115.Sub.op_mem_singularIdeal_op_iff (prm := prm) X.unop

/-- `singularIdeal (R_115 prm)ᵐᵒᵖ` as a set (`R_115_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_115_singularIdeal_op_eq (prm : R_115.Param.{u}) :
    (singularIdeal (R_115 prm)ᵐᵒᵖ : Set ((R_115 prm)ᵐᵒᵖ)) =
      {X : (R_115 prm)ᵐᵒᵖ | (TrivSqZeroExt.fst X.unop : R_115.Series prm).coeff 0 = 0} :=
  Set.ext fun y => R_115_mem_singularIdeal_op_iff (X := y)

end DartLean
