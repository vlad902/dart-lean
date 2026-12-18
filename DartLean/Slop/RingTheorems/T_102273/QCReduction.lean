module

public import DartLean.RingProperties.P_69.Def
public import DartLean.Slop.Annihilators.CentralCover
public import DartLean.Slop.CSContinuous.QuasiContinuousIC
public import DartLean.Slop.CSContinuous.QuasiContinuousNonsingularSplit
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Localization.HereditaryOre
public import DartLean.Slop.Regular.GoodearlBergmanRegular
public import DartLean.Slop.RingProperties.P_70.Meta
public import DartLean.Slop.RingProperties.P_176.SemiNoetherian
public import DartLean.Slop.RingTheorems.T_101421
public import DartLean.Slop.RingTheorems.T_157

@[expose] public section

/-! # `T_102273`: reduction from quasi-continuous rings to Ore domains

`T_102273` says that a left hereditary, right quasi-continuous ring is right semi-Noetherian.
This file reduces it to the domain case: a left hereditary right Ore domain is right
semi-Noetherian. That statement is a hypothesis `hR1`. Everything is stated in the opposite ring
`A := Rᵐᵒᵖ`, so right ideals of `R` are Mathlib's left ideals of `A`:

    Domain case (A-form):  P_70.right D → P_69.left D → P_176.left D.

**Proof of the reduction** (`P_176_left_of_qc`). Let `A` be right hereditary and left
quasi-continuous.

1. `T_157` makes `A` left CS. `T_101421_mirror` then makes `A` left nonsingular with finite left
   uniform dimension, so `A` is orthogonally finite
   (`orthogonallyFinite_of_hasFiniteUniformDimension_self`).
2. `QCNonsingular.exists_isQCSplit` gives a central idempotent `h` such that every idempotent
   under `h` is central and every element of `A (1 - h)` is von Neumann regular.
3. The ring maps `x ↦ e x` onto the corners `e A e` separate the points of `A`, where `e` runs
   over `1 - h` and the nonzero central idempotents with no idempotent strictly between `0` and
   `e`. For `x` with `x (1 - h) = 0`, pick among the idempotents `f ≤ h` with `x f ≠ 0` a
   minimal one (`exists_minimal_of_orthogonallyFinite`). It is central, and every idempotent
   `g ≤ f` is `0` or `f`: else `g` or `f - g` is a smaller choice.
4. The corner at `1 - h` is von Neumann regular, so its Jacobson radical is `0` and it is
   semi-Noetherian (`P_176_of_jacobson_eq_bot`).
5. Let `e` be a nonzero central idempotent with only the trivial idempotents below it. CS makes
   every nonzero left ideal `L ≤ A e` essential in `A e`: if `L` is essential in the summand
   `A f`, then `f e ≤ e` is `0` or `e`, and `L ≠ 0` forces `A e ≤ A f`. So for `a, b ∈ A e` with
   `a ≠ 0` and `a b = 0`, the left annihilator of `b` contains `A (1 - e)` and a left ideal
   essential in `A e`. It is essential, so `b = 0` by nonsingularity. So `e A e` is a domain.
   Two nonzero principal left ideals of `A e` meet, which is the left Ore condition. The corner
   is right hereditary by `MP_7_P_70` (applied in `Aᵐᵒᵖ`). Now `hR1` applies.
6. `P_176_of_surjective_family` assembles the pieces.

No published source for `T_102273` is known; the proof is this project's own.
-/

universe u

namespace DartLean.HeredOre

section Corner

variable {A : Type u} [Ring A]

theorem corner_val_mul_right {e : A} (he : IsIdempotentElem e) (c : he.Corner) :
    c.val * e = c.val :=
  ((Subsemigroup.mem_corner_iff he).mp c.property).2

/-- A corner of a ring in which `x (1 - h)` is always regular, at the idempotent `1 - h`, is
semi-Noetherian: it is von Neumann regular, so its Jacobson radical is `0`. -/
theorem corner_P_176_of_regular {e : A} (he : IsIdempotentElem e) (hc : ∀ y : A, e * y = y * e)
    (hreg : ∀ x : A, x * e = x → ∃ y : A, x = x * y * x) : P_176.left he.Corner := by
  refine P_176_of_jacobson_eq_bot (jacobson_eq_bot_of_isVonNeumannRegular fun c => ?_)
  obtain ⟨y, hy⟩ := hreg c.val (corner_val_mul_right he c)
  refine ⟨cornerHom he hc y, Subtype.ext ?_⟩
  change c.val = c.val * (e * y) * c.val
  rw [← mul_assoc, corner_val_mul_right he c]
  exact hy

end Corner

section Domain

variable {A : Type u} [Ring A]

/-- `e` has no idempotents strictly between `0` and `e` (for central `e`: `e A` is
indecomposable as a ring). -/
def IsPrimIdem (e : A) : Prop :=
  ∀ g : A, IsIdempotentElem g → g * e = g → g = 0 ∨ g = e

/-- In a left CS ring, for a central idempotent `e` with only trivial idempotents below it, two
nonzero elements `a, z` of `A e` have a nonzero common left multiple `u a = v z`. -/
theorem exists_common_left_multiple (hcs : IsCSRing A) {e : A} (he : IsIdempotentElem e)
    (hc : ∀ y : A, e * y = y * e) (hprim : IsPrimIdem e) {a z : A} (ha : a * e = a)
    (ha0 : a ≠ 0) (hz : z * e = z) (hz0 : z ≠ 0) :
    ∃ u v : A, u * a = v * z ∧ u * a ≠ 0 := by
  obtain ⟨D, ⟨D', hDD'⟩, hLD, hess⟩ := hcs (Ideal.span {a})
  obtain ⟨f, hf, hDf⟩ := exists_isIdempotentElem_mem_iff_of_isCompl hDD'
  have haf : a * f = a := (hDf a).mp (hLD (Ideal.mem_span_singleton_self a))
  -- `f e` is an idempotent under `e`, and it is not `0`, so it is `e`.
  have hfe : IsIdempotentElem (f * e) := by
    change f * e * (f * e) = f * e
    calc f * e * (f * e) = f * (e * f) * e := by simp only [mul_assoc]
      _ = f * (f * e) * e := by rw [hc f]
      _ = f * e := by rw [← mul_assoc, hf.eq, mul_assoc, he.eq]
  have hfee : f * e * e = f * e := by rw [mul_assoc, he.eq]
  have hfe_eq : f * e = e := by
    rcases hprim _ hfe hfee with h0 | h1
    · exact absurd (by rw [← ha, ← haf, mul_assoc, h0, mul_zero]) ha0
    · exact h1
  have hzD : Ideal.span {z} ≤ D := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, hDf]
    calc z * f = z * e * f := by rw [hz]
      _ = z * (f * e) := by rw [mul_assoc, hc f]
      _ = z := by rw [hfe_eq, hz]
  have hzne : Ideal.span {z} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hzD hzne)
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hw.1
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hw.2
  exact ⟨u, v, hv.symm, hw0⟩

/-- In a left nonsingular left CS ring, for a central idempotent `e` with only trivial
idempotents below it, `A e` has no zero divisors. -/
theorem eq_zero_of_mul_eq_zero (hcs : IsCSRing A) (hns : IsLeftNonsingular A) {e : A}
    (he : IsIdempotentElem e) (hc : ∀ y : A, e * y = y * e) (hprim : IsPrimIdem e) {a b : A}
    (ha : a * e = a) (hb : b * e = b) (hab : a * b = 0) (hb0 : b ≠ 0) : a = 0 := by
  by_contra ha0
  refine hb0 (hns b fun K hK => ?_)
  obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  by_cases hke : k * e = 0
  · refine Submodule.ne_bot_iff _ |>.mpr ⟨k, ⟨?_, hkK⟩, hk0⟩
    rw [SetLike.mem_coe, mem_leftAnnihilator_singleton]
    calc k * b = k * (e * b) := by rw [hc b, hb]
      _ = k * e * b := (mul_assoc ..).symm
      _ = 0 := by rw [hke, zero_mul]
  · have hkeK : k * e ∈ K := by
      rw [← hc k]
      exact K.smul_mem e hkK
    obtain ⟨u, v, huv, hu0⟩ := exists_common_left_multiple hcs he hc hprim ha ha0
      (by rw [mul_assoc, he.eq]) hke
    refine Submodule.ne_bot_iff _ |>.mpr ⟨u * a, ⟨?_, ?_⟩, hu0⟩
    · rw [SetLike.mem_coe, mem_leftAnnihilator_singleton, mul_assoc, hab, mul_zero]
    · rw [huv]
      exact K.smul_mem v hkeK

/-- The corner at a nonzero central idempotent with only trivial idempotents below it, in a
left nonsingular left CS ring, is a left Ore domain. -/
theorem corner_P_69_left (hcs : IsCSRing A) (hns : IsLeftNonsingular A) {e : A}
    (he : IsIdempotentElem e) (hc : ∀ y : A, e * y = y * e) (he0 : e ≠ 0)
    (hprim : IsPrimIdem e) : P_69.left he.Corner := by
  have hnzd : NoZeroDivisors he.Corner := by
    refine ⟨fun {x y} hxy => or_iff_not_imp_right.mpr fun hy => Subtype.ext ?_⟩
    have hy' : y.val ≠ 0 := fun h => hy (Subtype.ext h)
    exact eq_zero_of_mul_eq_zero hcs hns he hc hprim (corner_val_mul_right he x)
      (corner_val_mul_right he y) (congrArg Subtype.val hxy) hy'
  have hnt : Nontrivial he.Corner := ⟨⟨1, 0, fun h => he0 (congrArg Subtype.val h)⟩⟩
  refine ⟨NoZeroDivisors.to_isDomain _, ?_⟩
  refine OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr fun r s => ?_
  by_cases hr : r = 0
  · exact ⟨0, 1, by rw [hr, mul_zero, zero_mul]⟩
  have hr' : r.val ≠ 0 := fun h => hr (Subtype.ext h)
  have hs' : s.val.val ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero s (Subtype.ext h)
  obtain ⟨u, v, huv, hu0⟩ := exists_common_left_multiple hcs he hc hprim
    (corner_val_mul_right he r) hr' (corner_val_mul_right he s.val) hs'
  have her : e * r.val = r.val := ((Subsemigroup.mem_corner_iff he).mp r.property).1
  have hes : e * s.val.val = s.val.val :=
    ((Subsemigroup.mem_corner_iff he).mp s.val.property).1
  have hkey : (cornerHom he hc u).val * r.val = u * r.val := by
    rw [cornerHom_val, hc u, mul_assoc, her]
  have hne : cornerHom he hc u ≠ 0 := fun h => hu0 (by
    rw [← hkey, h]
    exact zero_mul _)
  refine ⟨cornerHom he hc v, ⟨_, mem_nonZeroDivisors_of_ne_zero hne⟩, Subtype.ext ?_⟩
  change (cornerHom he hc u).val * r.val = (cornerHom he hc v).val * s.val.val
  rw [hkey, cornerHom_val, hc v, mul_assoc, hes, huv]

end Domain

section Separation

variable {A : Type u} [Ring A]

/-- Below a central idempotent `h` all of whose sub-idempotents are central, in an orthogonally
finite ring: if `x h ≠ 0`, some nonzero central idempotent `e` with only trivial idempotents
below it has `x e ≠ 0`. -/
theorem exists_primIdem (horth : OrthogonallyFinite A) {h : A} (hh : IsIdempotentElem h)
    (hab : IsAbelianAt h) {x : A} (hx : x * h ≠ 0) :
    ∃ e : A, IsIdempotentElem e ∧ (∀ y : A, e * y = y * e) ∧ IsPrimIdem e ∧ x * e ≠ 0 := by
  have hcen : ∀ f : A, IsIdempotentElem f → f * h = f → ∀ y : A, f * y = y * f :=
    fun f hf hfh y => (Semigroup.mem_center_iff.mp (hab f hf hfh) y).symm
  -- the candidates `f`, recorded as `1 - f`, so that a minimal annihilator gives a minimal `f`
  obtain ⟨_, ⟨f₀, hf₀, hf₀h, hxf₀, rfl⟩, hmin⟩ := exists_minimal_of_orthogonallyFinite horth
    (𝒮 := {g | ∃ f : A, IsIdempotentElem f ∧ f * h = f ∧ x * f ≠ 0 ∧ g = 1 - f})
    (by rintro _ ⟨f, hf, -, -, rfl⟩; exact hf.one_sub) ⟨1 - h, h, hh, hh.eq, hx, rfl⟩
  have hc₀ := hcen f₀ hf₀ hf₀h
  -- `f₀` is minimal among the candidates
  have key : ∀ f : A, IsIdempotentElem f → f * h = f → x * f ≠ 0 → f * f₀ = f → f = f₀ := by
    intro f hf hfh hxf hff₀
    have hcomm : f₀ * f = f := by rw [hc₀ f, hff₀]
    have := hmin (1 - f) ⟨f, hf, hfh, hxf, rfl⟩ (fun y hy => by
      rw [sub_mul, one_mul, sub_eq_zero] at hy ⊢
      rw [hy, ← mul_assoc, hcomm]) f₀ (by rw [sub_mul, one_mul, hf₀.eq, sub_self])
    rw [sub_mul, one_mul, sub_eq_zero] at this
    rw [this]
    exact hff₀.symm
  refine ⟨f₀, hf₀, hc₀, fun g hg hgf => ?_, hxf₀⟩
  have hgh : g * h = g := by rw [← hgf, mul_assoc, hf₀h]
  have hgc := hcen g hg hgh
  by_cases hxg : x * g = 0
  · left
    have hf₀g : f₀ * g = g := by rw [← hgc f₀, hgf]
    have hidem : IsIdempotentElem (f₀ - g) := by
      change (f₀ - g) * (f₀ - g) = f₀ - g
      rw [sub_mul, mul_sub, mul_sub, hf₀.eq, hg.eq, hgf, hf₀g]
      abel
    have h1 := key (f₀ - g) hidem (by rw [sub_mul, hf₀h, hgh])
      (by rw [mul_sub, hxg, sub_zero]; exact hxf₀) (by rw [sub_mul, hf₀.eq, hgf])
    rwa [sub_eq_self] at h1
  · exact Or.inr (key g hg hgh hxg hgf)

end Separation

/-- **The quasi-continuous reduction, A-form.** If every right hereditary left Ore domain is left
semi-Noetherian (`hR1`, A-form), then so is every right hereditary left
quasi-continuous ring. -/
theorem P_176_left_of_qc
    (hR1 : ∀ (D : Type u) [Ring D], P_70.right D → P_69.left D → P_176.left D)
    {A : Type u} [Ring A] (h70 : P_70.right A) (h109 : P_109.left A) : P_176.left A := by
  obtain ⟨hns, h86⟩ := T_101421_mirror ⟨h70, T_157 h109⟩
  have horth : OrthogonallyFinite A := orthogonallyFinite_of_hasFiniteUniformDimension_self h86.1
  have hcs : IsCSRing A := h109.1
  obtain ⟨h, hh, hhc, hab, hreg⟩ :=
    QCNonsingular.exists_isQCSplit (QuasiContIC.isQC_of_P_109 h109) hns
  have hc1 : ∀ y : A, (1 - h) * y = y * (1 - h) := fun y =>
    (Semigroup.mem_center_iff.mp (one_sub_mem_center hhc) y).symm
  -- the index set: `1 - h`, and the nonzero central idempotents with trivial idempotents below
  let ι := {e : A // IsIdempotentElem e ∧ (∀ y : A, e * y = y * e) ∧
    ((e ≠ 0 ∧ IsPrimIdem e) ∨ e = 1 - h)}
  refine P_176_of_surjective_family (ι := ι) (S := fun e => e.property.1.Corner)
    (fun e => cornerHom e.property.1 e.property.2.1)
    (fun e => cornerHom_surjective e.property.1 e.property.2.1)
    (fun x hx => ?_) (fun e => ?_)
  · by_cases hx1 : x * (1 - h) = 0
    · have hxh : x * h ≠ 0 := by
        rw [mul_sub, mul_one, sub_eq_zero] at hx1
        rwa [← hx1]
      obtain ⟨e, he, hc, hprim, hxe⟩ := exists_primIdem horth hh hab hxh
      have he0 : e ≠ 0 := fun h0 => hxe (by rw [h0, mul_zero])
      refine ⟨⟨e, he, hc, Or.inl ⟨he0, hprim⟩⟩, fun h0 => hxe ?_⟩
      have := congrArg Subtype.val h0
      rw [cornerHom_val, hc x] at this
      exact this
    · refine ⟨⟨1 - h, hh.one_sub, hc1, Or.inr rfl⟩, fun h0 => hx1 ?_⟩
      have := congrArg Subtype.val h0
      rw [cornerHom_val, hc1 x] at this
      exact this
  · obtain ⟨e, he, hc, ⟨he0, hprim⟩ | rfl⟩ := e
    · exact hR1 _ (RingProperty.right_corner_of_MP_7 MP_7_P_70 he h70)
        (corner_P_69_left hcs hns he hc he0 hprim)
    · exact corner_P_176_of_regular he hc fun x hx => hreg x hx

/-- **`T_102273` from the domain case**: a left hereditary, right quasi-continuous ring is right
semi-Noetherian, given `hR1` (in A-form). -/
theorem T_102273_of_R1
    (hR1 : ∀ (D : Type u) [Ring D], P_70.right D → P_69.left D → P_176.left D)
    {R : Type u} [Ring R] : P_70.left R ∧ P_109.right R → P_176.right R := fun ⟨h70, h109⟩ =>
  P_176_left_of_qc hR1 (A := Rᵐᵒᵖ) ((RingProperty.left_iff_right_op R).mp h70) h109

/-- **`T_102273` from the domain case, mirror**: a right hereditary, left quasi-continuous ring is
left semi-Noetherian. -/
theorem T_102273_mirror_of_R1
    (hR1 : ∀ (D : Type u) [Ring D], P_70.right D → P_69.left D → P_176.left D)
    {R : Type u} [Ring R] : P_70.right R ∧ P_109.left R → P_176.left R := fun ⟨h70, h109⟩ =>
  P_176_left_of_qc hR1 h70 h109

end DartLean.HeredOre
