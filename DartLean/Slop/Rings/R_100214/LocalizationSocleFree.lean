module

public import Mathlib.Tactic.LinearCombination
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Framework.RingRelation
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

/-! # A socle-free ring whose localization has a two-dimensional socle

`R = ℤ ⋉ ℤ²` (trivial extension) has **no simple ideals**, so it is simple-injective (`P_107`)
vacuously.  Inverting the nonzero integers `S = ℤ ∖ 0` (all nonzerodivisors of `R`) gives
`R_S ≅ ℚ ⋉ ℚ²`, local with `𝔪² = 0` and `soc = 𝔪` two-dimensional; the map `λx ↦ λy` from
`R_S x` has simple image `R_S y` and does not extend.  So `MP_9 P_107` fails.

This is the "adjoin a transcendental and localize at the nilradical" mechanism of
`not_MP_9_P_107` (`P_107/MetaRefutations.lean`), with `ℤ` in place of `k[z]`.
-/

noncomputable section

namespace DartLean

open TrivSqZeroExt IdealHomExtension

/-- **Vacuity**: a commutative ring in which every nonzero `w` has a multiple `r w ≠ 0` not
generating `w` back has no simple ideals, hence is simple-injective. -/
theorem P_107_left_of_no_simple_ideal {R : Type*} [CommRing R]
    (hw : ∀ w : R, w ≠ 0 → ∃ r : R, r * w ≠ 0 ∧ ∀ c : R, c * (r * w) ≠ w) : P_107.left R := by
  intro T f hs
  exfalso
  rw [isSimpleModule_iff_isAtom] at hs
  obtain ⟨w, hwN, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs.1
  obtain ⟨r, hr0, hc⟩ := hw w hw0
  have hle : Submodule.span R {r * w} ≤ LinearMap.range f :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.smul_mem _ r hwN)
  have hne : Submodule.span R {r * w} ≠ ⊥ := by
    simpa [Submodule.span_singleton_eq_bot] using hr0
  have heq : Submodule.span R {r * w} = LinearMap.range f := by
    by_contra h
    exact hne (hs.2 _ (lt_of_le_of_ne hle h))
  rw [← heq] at hwN
  obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hwN
  exact hc c hc'

/-- **The socle-of-dimension-two failure**: if `ann x = ann y` is maximal and `y ∉ R x`, the map
`a x ↦ a y` on `R x` has simple image `R y` and does not extend, so `R` is not simple-injective. -/
theorem not_P_107_left_of_socle_pair {L : Type*} [CommRing L] (x y : L)
    (hann : ∀ a : L, a * x = 0 ↔ a * y = 0)
    (hmax : (Ideal.torsionOf L L y).IsMaximal)
    (hne : ∀ c : L, c * x ≠ y) : ¬ P_107.left L := by
  intro h
  have heq : Ideal.torsionOf L L x = Ideal.torsionOf L L y := by
    ext a
    simp only [Ideal.mem_torsionOf_iff, smul_eq_mul, hann]
  let e1 := (Ideal.quotTorsionOfEquivSpanSingleton L L x).symm
  let e2 := Submodule.quotEquivOfEq _ _ heq
  let e3 := Ideal.quotTorsionOfEquivSpanSingleton L L y
  let f : (Ideal.span {x} : Ideal L) →ₗ[L] L :=
    (Submodule.span L {y}).subtype ∘ₗ e3.toLinearMap ∘ₗ e2.toLinearMap ∘ₗ e1.toLinearMap
  have hrange : LinearMap.range f = Submodule.span L {y} := by
    simp only [f, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      Submodule.range_subtype]
  have hsimple : IsSimpleModule L (LinearMap.range f) := by
    rw [isSimpleModule_iff_isAtom, hrange, ← isSimpleModule_iff_isAtom]
    have : IsSimpleModule L (L ⧸ Ideal.torsionOf L L y) :=
      isSimpleModule_iff_isCoatom.mpr ((Ideal.isMaximal_def).mp hmax)
    exact IsSimpleModule.congr e3.symm
  obtain ⟨g, hg⟩ := h (Ideal.span {x}) f hsimple
  have hx : x ∈ (Ideal.span {x} : Ideal L) := Ideal.mem_span_singleton_self x
  have hfx : f ⟨x, hx⟩ = y := by
    have h1 : e1 ⟨x, hx⟩ = Submodule.Quotient.mk 1 := by
      rw [LinearEquiv.symm_apply_eq, Ideal.quotTorsionOfEquivSpanSingleton_apply_mk, one_smul]
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1, Submodule.subtype_apply]
    rw [show e2 (Submodule.Quotient.mk 1) = Submodule.Quotient.mk 1 from rfl,
      Ideal.quotTorsionOfEquivSpanSingleton_apply_mk, one_smul]
  have := hg x hx
  rw [hfx, show x = x • (1 : L) from (mul_one x).symm, LinearMap.map_smul, smul_eq_mul,
    mul_comm] at this
  exact hne _ this

namespace R_100214.LocSocleFree


/-- `ℤ ⋉ ℤ²`. -/
abbrev SF : Type := TrivSqZeroExt ℤ (ℤ × ℤ)

theorem int_eq_zero_of_mul_two {a b : ℤ} (h : a * (2 * b) = b) : b = 0 := by
  have : b * (2 * a - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with hb | hb
  · exact hb
  · omega

/-- `ℤ ⋉ ℤ²` has no simple ideals. -/
theorem P_107_left_SF : P_107.left SF := by
  refine P_107_left_of_no_simple_ideal fun w hw => ⟨inl 2, fun h => hw ?_, fun c hc => hw ?_⟩
  · have h1 := congrArg TrivSqZeroExt.fst h
    have h2 := congrArg (fun z : SF => z.snd.1) h
    have h3 := congrArg (fun z : SF => z.snd.2) h
    simp only [fst_mul, fst_inl, fst_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, snd_mul,
      zsmul_eq_mul, Int.cast_ofNat, snd_inl, smul_zero, add_zero, Prod.fst_mul, Prod.fst_ofNat,
      snd_zero, Prod.fst_zero, Prod.snd_mul, Prod.snd_ofNat, Prod.snd_zero] at h1 h2 h3
    exact TrivSqZeroExt.ext h1 (Prod.ext h2 h3)
  · have h1 := congrArg TrivSqZeroExt.fst hc
    have h2 := congrArg (fun z : SF => z.snd.1) hc
    have h3 := congrArg (fun z : SF => z.snd.2) hc
    simp only [fst_mul, fst_inl, snd_mul, zsmul_eq_mul, Int.cast_ofNat, snd_inl, smul_zero,
      add_zero, MulOpposite.op_mul, MulOpposite.op_ofNat, Prod.fst_add, Prod.fst_mul,
      Prod.fst_intCast, Int.cast_eq, Prod.fst_ofNat, Prod.smul_fst, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_mul, MulOpposite.unop_ofNat, MulOpposite.unop_op, Prod.snd_add,
      Prod.snd_mul, Prod.snd_intCast, Prod.snd_ofNat, Prod.smul_snd] at h1 h2 h3
    have hw1 : w.fst = 0 := int_eq_zero_of_mul_two h1
    simp only [hw1, mul_zero, add_zero] at h2 h3
    exact TrivSqZeroExt.ext hw1 (Prod.ext (int_eq_zero_of_mul_two h2)
      (int_eq_zero_of_mul_two h3))

/-- `S = inl (ℤ ∖ 0)`. -/
def S : Submonoid SF := (nonZeroDivisors ℤ).map (inlHom ℤ (ℤ × ℤ))

theorem fst_ne_zero_of_mem_S {s : SF} (hs : s ∈ S) : s.fst ≠ 0 := by
  obtain ⟨n, hn, rfl⟩ := Submonoid.mem_map.mp hs
  simpa using nonZeroDivisors.ne_zero hn

theorem S_le : S ≤ nonZeroDivisors SF := by
  intro s hs
  obtain ⟨n, hn, rfl⟩ := Submonoid.mem_map.mp hs
  have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
  refine mem_nonZeroDivisors_iff.mpr ⟨fun z hz => ?_, fun z hz => ?_⟩
  all_goals
    have h1 := congrArg TrivSqZeroExt.fst hz
    have h2 := congrArg (fun z : SF => z.snd.1) hz
    have h3 := congrArg (fun z : SF => z.snd.2) hz
    simp only [eq_intCast, fst_mul, fst_intCast, Int.cast_eq, fst_zero, mul_eq_zero, hn0,
      false_or, or_false, snd_mul, snd_intCast, smul_zero, op_smul_eq_smul, zsmul_eq_mul, zero_add,
      add_zero, Prod.fst_mul, Prod.fst_intCast, snd_zero, Prod.fst_zero, Prod.snd_mul,
      Prod.snd_intCast, Prod.snd_zero] at h1 h2 h3
    exact TrivSqZeroExt.ext h1 (Prod.ext (by simpa [h1, hn0] using h2) (by simpa [h1, hn0] using h3))

/-- `ℚ ⋉ ℚ² = (ℤ ⋉ ℤ²)[S⁻¹]`. -/
abbrev L : Type := Localization S

theorem injective_algebraMap : Function.Injective (algebraMap SF L) :=
  IsLocalization.injective L S_le

instance : Nontrivial L := (injective_algebraMap).nontrivial

theorem mul_inr_10 (r : SF) : r * inr (1, 0) = inr (r.fst, 0) := by
  ext <;> simp

theorem mul_inr_01 (r : SF) : r * inr (0, 1) = inr (0, r.fst) := by
  ext <;> simp

/-- `x = (0, (1, 0))`, `y = (0, (0, 1))` in `L`. -/
def x : L := algebraMap SF L (inr (1, 0))
def y : L := algebraMap SF L (inr (0, 1))

theorem mul_x_eq_zero_iff (r : SF) : algebraMap SF L r * x = 0 ↔ r.fst = 0 := by
  rw [x, ← map_mul, mul_inr_10, ← map_zero (algebraMap SF L), injective_algebraMap.eq_iff]
  constructor
  · intro h; simpa using congrArg (fun z : SF => z.snd.1) h
  · intro h; rw [h]; exact TrivSqZeroExt.inr_zero _

theorem mul_y_eq_zero_iff (r : SF) : algebraMap SF L r * y = 0 ↔ r.fst = 0 := by
  rw [y, ← map_mul, mul_inr_01, ← map_zero (algebraMap SF L), injective_algebraMap.eq_iff]
  constructor
  · intro h; simpa using congrArg (fun z : SF => z.snd.2) h
  · intro h; rw [h]; exact TrivSqZeroExt.inr_zero _

theorem mul_eq_zero_iff_of_spec {a : L} {r : SF} {s : S} (h : a * algebraMap SF L s = algebraMap SF L r)
    (z : L) : a * z = 0 ↔ algebraMap SF L r * z = 0 := by
  rw [← h, mul_assoc, mul_comm (algebraMap SF L s) z, ← mul_assoc,
    IsUnit.mul_left_eq_zero (IsLocalization.map_units L s)]

theorem hann (a : L) : a * x = 0 ↔ a * y = 0 := by
  obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj S a
  rw [mul_eq_zero_iff_of_spec h, mul_eq_zero_iff_of_spec h, mul_x_eq_zero_iff, mul_y_eq_zero_iff]

theorem hne (c : L) : c * x ≠ y := by
  intro hc
  obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj S c
  have : algebraMap SF L (r * inr (1, 0)) = algebraMap SF L ((s : SF) * inr (0, 1)) := by
    rw [map_mul, map_mul, ← h, ← x, ← y, ← hc]; ring
  rw [injective_algebraMap.eq_iff, mul_inr_10, mul_inr_01] at this
  exact fst_ne_zero_of_mem_S s.property (by simpa using (congrArg (fun z : SF => z.snd.2) this).symm)

/-- `fst : L → ℚ`. -/
def φ : L →+* ℚ :=
  @IsLocalization.lift SF _ S L _ _ ℚ _ _
    ((Int.castRingHom ℚ).comp (fstHom ℤ ℤ (ℤ × ℤ)).toRingHom)
    (fun s => by
      simpa [isUnit_iff_ne_zero] using fst_ne_zero_of_mem_S s.property)

theorem φ_algebraMap (r : SF) : φ (algebraMap SF L r) = r.fst := by
  rw [φ, IsLocalization.lift_eq]
  rfl

theorem φ_surjective : Function.Surjective φ := by
  intro q
  have hd : (inl (q.den : ℤ) : SF) ∈ S :=
    Submonoid.mem_map.mpr ⟨q.den, mem_nonZeroDivisors_of_ne_zero (by simp), rfl⟩
  let u := (IsLocalization.map_units L (⟨_, hd⟩ : S)).unit
  refine ⟨algebraMap SF L (inl q.num) * ↑u⁻¹, ?_⟩
  rw [map_mul, map_units_inv, IsUnit.unit_spec, φ_algebraMap, φ_algebraMap]
  rw [← div_eq_mul_inv]; exact_mod_cast Rat.num_div_den q

theorem hmax : (Ideal.torsionOf L L y).IsMaximal := by
  have : Ideal.torsionOf L L y = RingHom.ker φ := by
    ext a
    rw [Ideal.mem_torsionOf_iff, smul_eq_mul, RingHom.mem_ker]
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj S a
    rw [mul_eq_zero_iff_of_spec h, mul_y_eq_zero_iff]
    have h' := congrArg φ h
    rw [map_mul, φ_algebraMap, φ_algebraMap] at h'
    have hs : ((s : SF).fst : ℚ) ≠ 0 := by exact_mod_cast fst_ne_zero_of_mem_S s.property
    constructor
    · intro hr; rw [hr, Int.cast_zero] at h'; exact (mul_eq_zero.mp h').resolve_right hs
    · intro ha; rw [ha, zero_mul] at h'; exact_mod_cast h'.symm
  rw [this]
  refine Ideal.isMaximal_iff.mpr ⟨?_, fun J x hJ hx hxJ => ?_⟩
  · rw [RingHom.mem_ker, map_one]
    exact one_ne_zero
  · have hφx : φ x ≠ 0 := fun h => hx (by rw [RingHom.mem_ker]; exact h)
    obtain ⟨y, hy⟩ := φ_surjective (φ x)⁻¹
    have hyx : φ (y * x) = 1 := by
      rw [map_mul, hy, inv_mul_cancel₀ hφx]
    have h1x : 1 - y * x ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_one, hyx, sub_self]
    have : 1 - y * x ∈ J := hJ h1x
    have hyxJ : y * x ∈ J := J.mul_mem_left y hxJ
    have hsum := J.add_mem this hyxJ
    simpa using hsum

theorem not_P_107_left_L : ¬ P_107.left L := not_P_107_left_of_socle_pair x y hann hmax hne

theorem localizationOf : LocalizationOf L SF := ⟨S, ⟨RingEquiv.refl _⟩⟩

end R_100214.LocSocleFree

end DartLean
