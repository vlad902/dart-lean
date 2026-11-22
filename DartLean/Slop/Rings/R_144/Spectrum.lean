module

public import DartLean.Slop.Rings.R_144.Def

@[expose] public section

noncomputable section

namespace DartLean

variable {prm : R_144.Param}

open HahnSeries

/-! # The maximal spectrum of Osofsky's Type I ring

`R_144 = D₁ ∩ D₂` is the intersection of two valuation subrings of `F = ℂ((x^ℚ))`.  Everything
below is elementary — **no algebraic closedness of `F` is used**; only the *existence* of
`phi144` does, and that is already fixed in `Def.lean`.

* `M144` (in `Def.lean`) is `M₁ ∩ R_144`; `M144sec` below is `M₂ ∩ R_144`.
* **Every nonunit of `R_144` lies in `M144 ∪ M144sec`** (`mem_union_of_not_isUnit`): if `a` is a
  unit of both valuation rings then `a⁻¹` lies in their intersection.  Hence `R_144` has exactly
  the two maximal ideals `M144`, `M144sec` (`isMaximal_eq`).
* `z144 = x·(1−x)` has valuation `1` for **both** valuations and is fixed by `phi144.symm`, so
  for every nonzero `a` some power `z144 ^ n` is a multiple of `a`
  (`exists_pow_z144_eq_mul`).  Consequently no nonzero prime sits inside both maximal ideals
  (`not_le_and_le`), which is the uniqueness clause of `h`-locality.
-/

/-- `incl144` is injective, so it reflects `0`. -/
theorem incl144_ne_zero {a : R_144 prm} (ha : a ≠ 0) : incl144 prm a ≠ 0 :=
  fun h => ha (incl144_injective (by rw [h, map_zero]))

theorem v144_symm_nonneg (f : R_144 prm) : 0 ≤ v144 ((phi144 prm).symm (incl144 prm f)) :=
  incl144_mem_D144₂ f

/-- **The second maximal ideal** `ℳ₂ = M₂ ∩ R_144`: the elements of `R_144` whose image under
`φ⁻¹` has strictly positive valuation. -/
def M144sec (prm : R_144.Param) : Ideal (R_144 prm) where
  carrier := {f : R_144 prm | 0 < v144 ((phi144 prm).symm (incl144 prm f))}
  zero_mem' := by
    change (0 : WithTop ℚ) < v144 ((phi144 prm).symm (incl144 prm 0))
    rw [map_zero, map_zero, AddValuation.map_zero]
    exact zero_lt_top_144
  add_mem' := by
    intro a b ha hb
    change (0 : WithTop ℚ) < v144 ((phi144 prm).symm (incl144 prm (a + b)))
    rw [map_add, map_add]
    exact lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add _ _ _)
  smul_mem' := by
    intro c f hf
    change (0 : WithTop ℚ) < v144 ((phi144 prm).symm (incl144 prm (c • f)))
    rw [smul_eq_mul, map_mul, map_mul, AddValuation.map_mul]
    calc (0 : WithTop ℚ) < v144 ((phi144 prm).symm (incl144 prm f)) := hf
      _ ≤ v144 ((phi144 prm).symm (incl144 prm c)) + v144 ((phi144 prm).symm (incl144 prm f)) :=
          le_add_of_nonneg_left (v144_symm_nonneg c)

@[simp] theorem mem_M144sec (f : R_144 prm) : f ∈ M144sec prm ↔ 0 < v144 ((phi144 prm).symm
    (incl144 prm f)) := Iff.rfl

/-! ### The two ideals are proper, and separated by `x` and `1 − x` -/

theorem M144_ne_top : M144 prm ≠ ⊤ := by
  intro h
  have h1 : (1 : R_144 prm) ∈ M144 prm := h ▸ Submodule.mem_top
  rw [mem_M144, map_one, AddValuation.map_one] at h1
  exact lt_irrefl _ h1

theorem M144sec_ne_top : M144sec prm ≠ ⊤ := by
  intro h
  have h1 : (1 : R_144 prm) ∈ M144sec prm := h ▸ Submodule.mem_top
  rw [mem_M144sec, map_one, map_one, AddValuation.map_one] at h1
  exact lt_irrefl _ h1

@[simp] theorem incl144_y_R144 : incl144 prm (y_R144 prm) = 1 - x144 := rfl

theorem x_R144_notMem_M144sec : x_R144 prm ∉ M144sec prm := by
  rw [mem_M144sec, incl144_x_R144, phi144_symm_x144,
    HahnSeries.addVal_apply_of_ne one_sub_x144_ne_zero, one_sub_x144_order]
  exact lt_irrefl _

theorem y_R144_mem_M144sec : y_R144 prm ∈ M144sec prm := by
  rw [mem_M144sec, incl144_y_R144, phi144_symm_one_sub_x144, v144_x144]
  exact_mod_cast (zero_lt_one : (0 : ℚ) < 1)

theorem y_R144_notMem_M144 : y_R144 prm ∉ M144 prm := by
  rw [mem_M144, incl144_y_R144, HahnSeries.addVal_apply_of_ne one_sub_x144_ne_zero,
    one_sub_x144_order]
  exact lt_irrefl _

/-! ### Nonunits lie in `M144 ∪ M144sec` -/

theorem ne_zero_of_notMem_M144 {a : R_144 prm} (h : a ∉ M144 prm) : a ≠ 0 := by
  rintro rfl
  exact h (by rw [mem_M144, map_zero, AddValuation.map_zero]; exact zero_lt_top_144)

theorem order_eq_zero_of_notMem_M144 {a : R_144 prm} (h : a ∉ M144 prm) : (incl144 prm a).order =
    0 := by
  have hne : incl144 prm a ≠ 0 := incl144_ne_zero (ne_zero_of_notMem_M144 h)
  have h0 : 0 ≤ v144 (incl144 prm a) := v144_nonneg_of_mem a
  rw [mem_M144] at h
  replace h := not_lt.mp h
  rw [HahnSeries.addVal_apply_of_ne hne] at h h0
  have h1 : ((incl144 prm a).order : ℚ) ≤ 0 := by exact_mod_cast h
  have h2 : (0 : ℚ) ≤ (incl144 prm a).order := by exact_mod_cast h0
  linarith

theorem order_symm_eq_zero_of_notMem_M144sec {a : R_144 prm} (ha : a ≠ 0) (h : a ∉ M144sec prm) :
    ((phi144 prm).symm (incl144 prm a)).order = 0 := by
  have hne : (phi144 prm).symm (incl144 prm a) ≠ 0 := by
    simpa using incl144_ne_zero ha
  have h0 : 0 ≤ v144 ((phi144 prm).symm (incl144 prm a)) := v144_symm_nonneg a
  rw [mem_M144sec] at h
  replace h := not_lt.mp h
  rw [HahnSeries.addVal_apply_of_ne hne] at h h0
  have h1 : (((phi144 prm).symm (incl144 prm a)).order : ℚ) ≤ 0 := by exact_mod_cast h
  have h2 : (0 : ℚ) ≤ ((phi144 prm).symm (incl144 prm a)).order := by exact_mod_cast h0
  linarith

/-- **A nonunit of `R_144` lies in `M144` or in `M144sec`.**  If `a` is outside both then it is a
unit of `D₁` and of `D₂`, so `a⁻¹ ∈ D₁ ∩ D₂ = R_144`. -/
theorem isUnit_of_notMem {a : R_144 prm} (h1 : a ∉ M144 prm) (h2 : a ∉ M144sec prm) : IsUnit a := by
  have ha : a ≠ 0 := ne_zero_of_notMem_M144 h1
  have hne : incl144 prm a ≠ 0 := incl144_ne_zero ha
  have hsne : (phi144 prm).symm (incl144 prm a) ≠ 0 := by simpa using hne
  have hinv : (incl144 prm a)⁻¹ ≠ 0 := inv_ne_zero hne
  have hsinv : ((phi144 prm).symm (incl144 prm a))⁻¹ ≠ 0 := inv_ne_zero hsne
  have ho1 : (incl144 prm a).order = 0 := order_eq_zero_of_notMem_M144 h1
  have ho2 : ((phi144 prm).symm (incl144 prm a)).order = 0 := order_symm_eq_zero_of_notMem_M144sec
      ha h2
  have hoi1 : ((incl144 prm a)⁻¹).order = 0 := by
    have := HahnSeries.order_mul hne hinv
    rw [mul_inv_cancel₀ hne, HahnSeries.order_one, ho1, zero_add] at this
    exact this.symm
  have hoi2 : (((phi144 prm).symm (incl144 prm a))⁻¹).order = 0 := by
    have := HahnSeries.order_mul hsne hsinv
    rw [mul_inv_cancel₀ hsne, HahnSeries.order_one, ho2, zero_add] at this
    exact this.symm
  have hmem1 : (incl144 prm a)⁻¹ ∈ D144₁ := by
    rw [mem_D144₁, HahnSeries.addVal_apply_of_ne hinv, hoi1]
    exact le_rfl
  have hmem2 : (incl144 prm a)⁻¹ ∈ D144₂ prm := by
    rw [mem_D144₂, mem_D144₁, map_inv₀, HahnSeries.addVal_apply_of_ne hsinv, hoi2]
    exact le_rfl
  refine isUnit_iff_exists_inv.mpr ⟨⟨(incl144 prm a)⁻¹, ⟨hmem1, hmem2⟩⟩, ?_⟩
  apply incl144_injective
  rw [map_mul, map_one]
  exact mul_inv_cancel₀ hne

/-- **`R_144` has exactly two maximal ideals.** -/
theorem isMaximal_eq {m : Ideal (R_144 prm)} (hm : m.IsMaximal) : m = M144 prm ∨ m = M144sec prm :=
    by
  have hsub : (m : Set (R_144 prm)) ⊆ (M144 prm : Set (R_144 prm)) ∪ (M144sec prm : Set
      (R_144 prm)) := by
    intro a ha
    by_contra hcon
    simp only [Set.mem_union, SetLike.mem_coe, not_or] at hcon
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m ha (isUnit_of_notMem hcon.1 hcon.2))
  rcases Ideal.subset_union.mp hsub with h | h
  · exact Or.inl (hm.eq_of_le M144_ne_top h)
  · exact Or.inr (hm.eq_of_le M144sec_ne_top h)

/-! ### `z = x(1−x)`: valuation one for both valuations, and `φ⁻¹`-invariant -/

/-- `z = x·(1 − x)`. -/
def z144 (prm : R_144.Param) : R_144 prm := x_R144 prm * y_R144 prm

@[simp] theorem incl144_z144 : incl144 prm (z144 prm) = x144 * (1 - x144) := by
  rw [z144, map_mul, incl144_x_R144, incl144_y_R144]

theorem incl144_z144_ne_zero : incl144 prm (z144 prm) ≠ 0 := by
  rw [incl144_z144]
  exact mul_ne_zero x144_ne_zero one_sub_x144_ne_zero

theorem order_incl144_z144 : (incl144 prm (z144 prm)).order = 1 := by
  rw [incl144_z144, HahnSeries.order_mul x144_ne_zero one_sub_x144_ne_zero,
    one_sub_x144_order, add_zero, x144, HahnSeries.order_single one_ne_zero]

/-- `φ⁻¹` swaps `x` and `1 − x`, hence fixes `z = x(1−x)`. -/
theorem phi144_symm_incl144_z144 : (phi144 prm).symm (incl144 prm (z144 prm)) = incl144 prm
    (z144 prm) := by
  rw [incl144_z144, map_mul, phi144_symm_x144, map_sub, map_one, phi144_symm_x144]
  ring

/-- **Every nonzero element of `R_144` divides a power of `z`.**  For `n` at least both
valuations of `a`, the quotient `zⁿ / a` has nonnegative valuation for both valuations, hence
lies in `D₁ ∩ D₂ = R_144`. -/
theorem exists_pow_z144_eq_mul {a : R_144 prm} (ha : a ≠ 0) : ∃ (n : ℕ) (c : R_144 prm),
    z144 prm ^ n = a * c := by
  have hne : incl144 prm a ≠ 0 := incl144_ne_zero ha
  have hsne : (phi144 prm).symm (incl144 prm a) ≠ 0 := by simpa using hne
  set α : ℚ := (incl144 prm a).order with hα
  set β : ℚ := ((phi144 prm).symm (incl144 prm a)).order with hβ
  obtain ⟨n, hn⟩ := exists_nat_ge (max α β)
  have hnα : α ≤ (n : ℚ) := le_trans (le_max_left _ _) hn
  have hnβ : β ≤ (n : ℚ) := le_trans (le_max_right _ _) hn
  -- the quotient in the ambient field
  set cF : F144 := (incl144 prm (z144 prm)) ^ n * (incl144 prm a)⁻¹ with hcF
  have hzn : (incl144 prm (z144 prm)) ^ n ≠ 0 := pow_ne_zero _ incl144_z144_ne_zero
  have hinv : (incl144 prm a)⁻¹ ≠ 0 := inv_ne_zero hne
  have hcFne : cF ≠ 0 := mul_ne_zero hzn hinv
  have hoi : ((incl144 prm a)⁻¹).order = -α := by
    have := HahnSeries.order_mul hne hinv
    rw [mul_inv_cancel₀ hne, HahnSeries.order_one, ← hα] at this
    linarith [this]
  have hozn : ((incl144 prm (z144 prm)) ^ n).order = (n : ℚ) := by
    rw [order_pow_of_ne_zero incl144_z144_ne_zero, order_incl144_z144, nsmul_eq_mul, mul_one]
  have hocF : cF.order = (n : ℚ) - α := by
    rw [hcF, HahnSeries.order_mul hzn hinv, hozn, hoi]
    ring
  -- the same computation after applying `φ⁻¹`
  have hscF : (phi144 prm).symm cF = (incl144 prm (z144 prm)) ^ n * ((phi144 prm).symm (incl144 prm
      a))⁻¹ := by
    rw [hcF, map_mul, map_pow, phi144_symm_incl144_z144, map_inv₀]
  have hsinv : ((phi144 prm).symm (incl144 prm a))⁻¹ ≠ 0 := inv_ne_zero hsne
  have hsoi : (((phi144 prm).symm (incl144 prm a))⁻¹).order = -β := by
    have := HahnSeries.order_mul hsne hsinv
    rw [mul_inv_cancel₀ hsne, HahnSeries.order_one, ← hβ] at this
    linarith [this]
  have hoscF : ((phi144 prm).symm cF).order = (n : ℚ) - β := by
    rw [hscF, HahnSeries.order_mul hzn hsinv, hozn, hsoi]
    ring
  have hsne' : (phi144 prm).symm cF ≠ 0 := by simpa using hcFne
  have hmem1 : cF ∈ D144₁ := by
    rw [mem_D144₁, HahnSeries.addVal_apply_of_ne hcFne, hocF]
    have : (0 : ℚ) ≤ (n : ℚ) - α := by linarith
    exact_mod_cast this
  have hmem2 : cF ∈ D144₂ prm := by
    rw [mem_D144₂, mem_D144₁, HahnSeries.addVal_apply_of_ne hsne', hoscF]
    have : (0 : ℚ) ≤ (n : ℚ) - β := by linarith
    exact_mod_cast this
  refine ⟨n, ⟨cF, ⟨hmem1, hmem2⟩⟩, ?_⟩
  apply incl144_injective
  rw [map_pow, map_mul]
  change (incl144 prm (z144 prm)) ^ n = incl144 prm a * cF
  rw [hcF, ← mul_assoc, mul_comm (incl144 prm a), mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- **No nonzero prime of `R_144` lies inside both maximal ideals.**  A nonzero `a` in such a
prime `P` divides some `zⁿ = (x(1−x))ⁿ`, so `x(1−x) ∈ P`, so `x ∈ P ⊆ M144sec` or
`1 − x ∈ P ⊆ M144` — both false. -/
theorem not_le_and_le {P : Ideal (R_144 prm)} (hP : P.IsPrime) (hbot : P ≠ ⊥)
    (h1 : P ≤ M144 prm) (h2 : P ≤ M144sec prm) : False := by
  obtain ⟨a, haP, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨n, c, hnc⟩ := exists_pow_z144_eq_mul ha
  have hz : z144 prm ∈ P := hP.mem_of_pow_mem n (hnc ▸ P.mul_mem_right c haP)
  rcases hP.mem_or_mem hz with hx | hy
  · exact x_R144_notMem_M144sec (h2 hx)
  · exact y_R144_notMem_M144 (h1 hy)

/-! ### Swapping the two valuation rings: `φ ↦ φ⁻¹`

`φ⁻¹` carries `R_144 prm = D₁ ∩ φ(D₁)` onto `φ⁻¹(D₁) ∩ D₁ = R_144 prm.symm`, exchanging the two
maximal ideals.  So "the maximal ideal coming from `D₂`" of one member of the family is "the
maximal ideal coming from `D₁`" of another member; this is why `R_145` (DaRT: "*a* maximal ideal")
may localize at `M144` for every parameter without losing any member. -/

/-- `φ⁻¹ : R_144 q ≃+* R_144 q.symm`. -/
def R_144.swapEquiv (q : R_144.Param) : R_144 q ≃+* R_144 q.symm where
  toFun a := ⟨q.φ.symm (incl144 q a), incl144_mem_D144₂ a, by
    change q.φ.symm.symm (q.φ.symm (incl144 q a)) ∈ D144₁
    rw [RingEquiv.symm_symm, RingEquiv.apply_symm_apply]
    exact incl144_mem_D144₁ a⟩
  invFun b := ⟨q.φ (incl144 q.symm b), incl144_mem_D144₂ b, by
    change q.φ.symm (q.φ (incl144 q.symm b)) ∈ D144₁
    rw [RingEquiv.symm_apply_apply]
    exact incl144_mem_D144₁ b⟩
  left_inv a := Subtype.ext (q.φ.apply_symm_apply (incl144 q a))
  right_inv b := Subtype.ext (q.φ.symm_apply_apply (incl144 q.symm b))
  map_mul' a b := Subtype.ext (by
    change q.φ.symm (incl144 q (a * b)) = q.φ.symm (incl144 q a) * q.φ.symm (incl144 q b)
    rw [map_mul, map_mul])
  map_add' a b := Subtype.ext (by
    change q.φ.symm (incl144 q (a + b)) = q.φ.symm (incl144 q a) + q.φ.symm (incl144 q b)
    rw [map_add, map_add])

@[simp] theorem incl144_swapEquiv (a : R_144 prm) :
    incl144 prm.symm (R_144.swapEquiv prm a) = (phi144 prm).symm (incl144 prm a) := rfl

/-- `φ⁻¹` carries the `D₂`-maximal ideal of `R_144 prm` to the `D₁`-maximal ideal of
`R_144 prm.symm`. -/
theorem mem_M144sec_iff_swapEquiv (a : R_144 prm) :
    a ∈ M144sec prm ↔ R_144.swapEquiv prm a ∈ M144 prm.symm := Iff.rfl

/-- … and the `D₁`-maximal ideal of `R_144 prm` to the `D₂`-maximal ideal of `R_144 prm.symm`. -/
theorem mem_M144_iff_swapEquiv (a : R_144 prm) :
    a ∈ M144 prm ↔ R_144.swapEquiv prm a ∈ M144sec prm.symm := by
  rw [mem_M144, mem_M144sec, incl144_swapEquiv]
  change _ ↔ 0 < v144 (prm.φ.symm.symm (prm.φ.symm (incl144 prm a)))
  rw [RingEquiv.symm_symm, RingEquiv.apply_symm_apply]

theorem M144sec_map_swapEquiv :
    (M144sec prm).map (R_144.swapEquiv prm) = M144 prm.symm := by
  ext b
  rw [Ideal.mem_map_of_equiv]
  refine ⟨fun ⟨a, ha, hab⟩ => hab ▸ (mem_M144sec_iff_swapEquiv a).mp ha, fun hb => ?_⟩
  refine ⟨(R_144.swapEquiv prm).symm b, ?_, RingEquiv.apply_symm_apply _ _⟩
  rw [mem_M144sec_iff_swapEquiv, RingEquiv.apply_symm_apply]
  exact hb

end DartLean
