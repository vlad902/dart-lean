module

public import Mathlib.Data.NNRat.Floor
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Slop.RingTheorems.T_327
public import DartLean.Slop.Framework.RingRelation

@[expose] public section

/-! # An ACCP domain with a non-atomic localization

J. Coykendall and F. Gotti, *Atomicity in integral domains*, arXiv:2406.02503, §6.1, Example 8
(with `p = 2`).  Let `M = {0} ∪ ℚ_{≥1} ⊆ ℚ≥0` and `R = 𝔽₂[M]`.

* `R` satisfies ACCP: along a proper divisor `g = f·h` (`h` a nonunit) the top exponent grows by
  `deg h ∈ M ∖ {0}`, i.e. by at least `1`, because an element of top exponent `0` is a nonzero
  constant.  So `⌊deg⌋` is a strictly monotone `ℕ`-valued measure (`WfDvdMonoid R`).
* `T = R[x^{-m} : m ∈ M]` (really `𝔽₂[ℚ]`) is **perfect**: `r·x² = u²` in `R` by Frobenius since
  `(m + 2)/2 ∈ M`, so every `r/x^m = (u/x^{(m+2)/2})²`.  A perfect domain has no irreducibles, and
  `1 + x ∈ T` is a nonzero nonunit (it dies under the augmentation `x^q ↦ 1`), so `T` is not
  atomic, hence not ACCP (`T_327`).
-/

namespace DartLean.R_100178

/-- The Puiseux monoid `M = {0} ∪ ℚ_{≥1}`. -/
def M : AddSubmonoid ℚ≥0 where
  carrier := {q | q = 0 ∨ 1 ≤ q}
  add_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · simp
    · simp [hb]
    · simp [ha]
    · exact Or.inr (le_add_right ha)
  zero_mem' := Or.inl rfl

/-- `R = 𝔽₂[M]`. -/
abbrev R := AddMonoidAlgebra (ZMod 2) M

instance : UniqueSums M := UniqueSums.of_injective_addHom M.subtype.toAddHom Subtype.val_injective inferInstance

example : IsDomain R := inferInstance

/-- The exponent map `M → ℚ≥0`. -/
abbrev D : M → ℚ≥0 := fun m => (m : ℚ≥0)

theorem D_inj : Function.Injective D := Subtype.val_injective

theorem D_add (a b : M) : D (a + b) = D a + D b := rfl

/-- The top exponent of `f` (`0` for `f = 0`). -/
noncomputable abbrev deg (f : R) : ℚ≥0 := f.supDegree D

theorem deg_mul {f g : R} (hf : f ≠ 0) (hg : g ≠ 0) : deg (f * g) = deg f + deg g :=
  AddMonoidAlgebra.supDegree_mul D_inj D_add (by
    apply mul_ne_zero <;> rwa [Ne, AddMonoidAlgebra.leadingCoeff_eq_zero D_inj]) hf hg

/-- An element of top exponent `< 1` is a nonzero constant, hence a unit. -/
theorem isUnit_of_deg_lt_one {g : R} (hg : g ≠ 0) (hdeg : deg g < 1) : IsUnit g := by
  have hsupp : ∀ a ∈ g.coeff.support, a = 0 := by
    intro a ha
    have hle : D a ≤ deg g := Finset.le_sup (f := D) ha
    rcases a.property with h | h
    · exact Subtype.ext h
    · exact absurd (h.trans hle) (not_le.mpr hdeg)
  have hg' : g = AddMonoidAlgebra.single 0 (g.coeff 0) := by
    ext a
    by_cases ha : a = 0
    · subst ha; simp
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne ha]
      by_contra hne
      exact ha (hsupp a (Finsupp.mem_support_iff.mpr hne))
  have hc : g.coeff 0 = 1 := by
    have hc0 : g.coeff 0 ≠ 0 := fun h => hg (by rw [hg', h]; simp)
    have key : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
    exact key _ hc0
  rw [hg', hc, ← AddMonoidAlgebra.one_def]
  exact isUnit_one

open Classical in
/-- The measure: `⊤` at `0`, `⌊deg f⌋` otherwise. -/
noncomputable def meas (f : R) : WithTop ℕ := if f = 0 then ⊤ else (⌊deg f⌋₊ : ℕ)

theorem meas_lt_of_dvdNotUnit {a b : R} (h : DvdNotUnit a b) : meas a < meas b := by
  obtain ⟨ha, x, hx, rfl⟩ := h
  have hma : meas a = (⌊deg a⌋₊ : ℕ) := by simp only [meas, ha, ↓reduceIte]
  by_cases hx0 : x = 0
  · have : meas (a * x) = ⊤ := by simp only [meas, hx0, mul_zero, ↓reduceIte]
    rw [hma, this]
    exact WithTop.coe_lt_top _
  have hab : a * x ≠ 0 := mul_ne_zero ha hx0
  have h1 : 1 ≤ deg x := not_lt.mp fun hlt => hx (isUnit_of_deg_lt_one hx0 hlt)
  have hmb : meas (a * x) = (⌊deg (a * x)⌋₊ : ℕ) := by simp only [meas, hab, ↓reduceIte]
  rw [hma, hmb, deg_mul ha hx0]
  refine WithTop.coe_lt_coe.mpr ?_
  calc ⌊deg a⌋₊ < ⌊deg a⌋₊ + 1 := Nat.lt_succ_self _
    _ = ⌊deg a + 1⌋₊ := (Nat.floor_add_one (by positivity)).symm
    _ ≤ ⌊deg a + deg x⌋₊ := Nat.floor_le_floor (add_le_add le_rfl h1)

instance : WfDvdMonoid R :=
  RelHomClass.wellFounded
    (⟨meas, fun {_ _} h => meas_lt_of_dvdNotUnit h⟩ :
      DvdNotUnit →r ((· < ·) : WithTop ℕ → _ → Prop)) wellFounded_lt

/-! ### The localization `T = 𝔽₂[M][x^{-M}]` -/

/-- The monomials `x^m`, `m ∈ M`. -/
def S : Submonoid R where
  carrier := {x | ∃ m : M, x = AddMonoidAlgebra.single m 1}
  one_mem' := ⟨0, AddMonoidAlgebra.one_def⟩
  mul_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, by rw [AddMonoidAlgebra.single_mul_single, mul_one]⟩

/-- `T = S⁻¹R`, the group algebra `𝔽₂[ℚ]` in disguise. -/
abbrev T := Localization S

theorem single_mem_S (m : M) : AddMonoidAlgebra.single m (1 : ZMod 2) ∈ S := ⟨m, rfl⟩

theorem S_le : S ≤ nonZeroDivisors R := by
  rintro _ ⟨m, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  simp

instance : IsDomain T := IsLocalization.isDomain_localization S_le

theorem two_eq_zero_R : (2 : R) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc (2 : R) = algebraMap (ZMod 2) R 2 := (map_ofNat _ 2).symm
    _ = 0 := by rw [h2, map_zero]

theorem sq_add_R (u v : R) : (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
  rw [add_sq, mul_assoc, two_eq_zero_R, zero_mul, add_zero]

/-- `2 ∈ M`. -/
def two : M := ⟨2, Or.inr (by norm_num)⟩

/-- `(m + 2)/2 ∈ M` for `m ∈ M`. -/
def half (m : M) : M := ⟨((m : ℚ≥0) + 2) / 2, Or.inr (by
  rw [le_div_iff₀ (by norm_num), one_mul]
  exact le_add_self)⟩

theorem half_add_half (m : M) : half m + half m = m + two := by
  apply Subtype.ext
  simp only [AddSubmonoid.coe_add, half, two]
  exact add_halves _

/-- Every `r · x²` is a square in `R` (Frobenius, char 2). -/
theorem exists_sq (r : R) : ∃ u : R, r * AddMonoidAlgebra.single two 1 = u ^ 2 := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [add_mul, hu, hv, sq_add_R]⟩
  | single m c =>
    refine ⟨AddMonoidAlgebra.single (half m) c, ?_⟩
    have hc : c * c = c := by
      have key : ∀ c : ZMod 2, c * c = c := by decide
      exact key c
    rw [sq, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      half_add_half, hc, mul_one]

/-- `T` is perfect of characteristic `2`: every element is a square. -/
theorem T_isSquare (t : T) : ∃ c : T, t = c * c := by
  induction t using Localization.induction_on with
  | H p =>
    obtain ⟨r, ⟨_, ⟨m, rfl⟩⟩⟩ := p
    obtain ⟨u, hu⟩ := exists_sq r
    refine ⟨Localization.mk u ⟨_, single_mem_S (half m)⟩, ?_⟩
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_mul, OneMemClass.coe_one, one_mul]
    rw [← sq u, ← hu, AddMonoidAlgebra.single_mul_single, half_add_half,
      ← one_mul (1 : ZMod 2), ← AddMonoidAlgebra.single_mul_single]
    ring

/-- The augmentation `R → 𝔽₂`, `x^m ↦ 1`. -/
noncomputable def aug : R →+* ZMod 2 :=
  (AddMonoidAlgebra.lift (ZMod 2) (ZMod 2) M 1).toRingHom

theorem aug_single (m : M) (c : ZMod 2) : aug (AddMonoidAlgebra.single m c) = c := by
  simp [aug, AddMonoidAlgebra.lift_single]

/-- The augmentation extended to `T`. -/
noncomputable def augT : T →+* ZMod 2 :=
  IsLocalization.lift (M := S) (g := aug) (by
    rintro ⟨_, ⟨m, rfl⟩⟩
    rw [aug_single]
    exact isUnit_one)

instance : Nontrivial T := augT.domain_nontrivial

/-- `1 ∈ M`. -/
def one : M := ⟨1, Or.inr le_rfl⟩

/-- The witness `1 + x ∈ T`: nonzero, and a nonunit since it dies under the augmentation. -/
noncomputable def a : T := algebraMap R T (1 + AddMonoidAlgebra.single one 1)

theorem a_ne_zero : a ≠ 0 := by
  intro h
  have hinj := IsLocalization.injective T S_le
  have h0 : (1 + AddMonoidAlgebra.single one (1 : ZMod 2) : R) = 0 :=
    hinj (by rw [map_zero]; exact h)
  have hc := congrArg (fun f : R => f.coeff 0) h0
  have hne : (0 : M) ≠ one := fun h => by
    have := congrArg Subtype.val h
    simp [one] at this
  simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    hne.symm] at hc

theorem a_not_isUnit : ¬ IsUnit a := by
  intro h
  have h' := h.map augT
  have : augT a = 0 := by
    simp only [a, augT, IsLocalization.lift_eq, map_add, map_one, aug_single]
    rfl
  rw [this] at h'
  exact not_isUnit_zero h'

/-! ### The property facts -/

/-- `R = 𝔽₂[{0} ∪ ℚ_{≥1}]` satisfies ACCP. -/
theorem P_88_left_R : P_88.left R := Ideal.setOfPred_isPrincipal_wellFoundedOn_gt

/-- `R` is an atomic domain (ACCP domain, `T_327`). -/
theorem P_124_R : P_124 R := T_327 ⟨Or.inl P_88_left_R, (inferInstance : IsMulCommutative R), (inferInstance : IsDomain R)⟩

/-- `T = S⁻¹R` is **not** atomic: it is a perfect domain of characteristic `2`, so it has no
irreducibles at all, yet `1 + x` is a nonzero nonunit. -/
theorem not_P_124_T : ¬ P_124 T := by
  rintro ⟨_hc, _hd, hatomic⟩
  obtain ⟨f, hirr, hprod⟩ := hatomic a a_ne_zero a_not_isUnit
  cases f with
  | nil => exact a_not_isUnit (by rw [← hprod]; exact isUnit_one)
  | cons b f =>
    have hb := hirr b List.mem_cons_self
    obtain ⟨c, rfl⟩ := T_isSquare b
    have hc : IsUnit c := (hb.isUnit_or_isUnit rfl).elim id id
    exact hb.not_isUnit (hc.mul hc)

/-- `T` does not satisfy ACCP (it would be atomic by `T_327`). -/
theorem not_P_88_left_T : ¬ P_88.left T := fun h =>
  not_P_124_T (T_327 ⟨Or.inl h, (inferInstance : IsMulCommutative T), (inferInstance : IsDomain T)⟩)

theorem localizationOf_T_R : LocalizationOf T R := ⟨S, ⟨RingEquiv.refl _⟩⟩

end DartLean.R_100178
