module

public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Rings.R_151.Coordinates
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import Mathlib.Tactic.Linter.Style

@[expose] public section

open NumberField IsDedekindDomain

namespace DartLean


namespace R_151

/-! # DART's socle rows for `RING_000151`, the adele ring `𝔸_ℚ`

DART records both `SUBSET_000007` (right socle) and `SUBSET_000008` (left socle) as
`ℝ ⊕ (⊕_p ℚ_p)`.  `𝔸_ℚ` is **commutative**, so the two sides coincide and one proof serves both.

In `Coordinates.lean`'s product model `AB = 𝔸_∞ × 𝔸_f`, DART's set is exactly

`FS = {x | x's finite part has only finitely many nonzero coordinates}`

— the infinite factor is unconstrained because `ℚ` has only finitely many infinite places (one),
so `𝔸_∞ = ℝ` is entirely inside the socle.

Both inclusions use `Coordinates.lean`:

* `socle ≤ FS`.  Every atom of the ideal lattice **is** a coordinate ideal: a nonzero `z` in an
  atom `p` can be multiplied into a coordinate idempotent `e` (`exists_mul_eq_coordIdem`), so
  `span {e} ≤ p` with both atoms, hence `p = span {e}`; and `span {e}` visibly sits inside `FS`.
* `FS ≤ socle`.  If the finite part of `x` is supported on the finite set `F`, then
  `x = ∑_{v ∈ F} x·e_v + ∑_{w | ∞} x·e_w`, a finite sum of elements of the coordinate ideals,
  each of which is in the socle (`finIdem_mem_socle`, `infIdem_mem_socle`). -/

/-- The finite part of a product is the product of the finite parts, coordinatewise. -/
theorem snd_mul_apply (x y : AB) (v : HeightOneSpectrum ℤ) :
    (x * y).2 v = x.2 v * y.2 v := rfl

/-- DART's `ℝ ⊕ (⊕_p ℚ_p)`: the adeles whose finite part has finite support. -/
noncomputable def FS : Ideal AB where
  carrier := {x : AB | {v : HeightOneSpectrum ℤ | x.2 v ≠ 0}.Finite}
  zero_mem' := by
    refine Set.Finite.subset (Set.finite_empty) fun v hv => ?_
    exact absurd (rfl : (0 : AB).2 v = 0) hv
  add_mem' {a b} ha hb := by
    refine Set.Finite.subset (ha.union hb) fun v hv => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    refine hv ?_
    change (a + b).2 v = 0
    change a.2 v + b.2 v = 0
    rw [hc.1, hc.2, add_zero]
  smul_mem' c x hx := by
    refine Set.Finite.subset hx fun v hv => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_not] at hc
    refine hv ?_
    change (c * x).2 v = 0
    rw [snd_mul_apply, hc, mul_zero]

theorem mem_FS {x : AB} : x ∈ FS ↔ {v : HeightOneSpectrum ℤ | x.2 v ≠ 0}.Finite := Iff.rfl

/-! ### `socle ≤ FS` -/

theorem span_finIdem_le_FS (v : HeightOneSpectrum ℤ) :
    (Ideal.span {finIdem v} : Ideal AB) ≤ FS := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  refine Set.Finite.subset (Set.finite_singleton v) fun w hw => ?_
  by_contra hc
  refine hw ?_
  show (finIdem v).2 w = 0
  rw [finIdem_snd]
  exact fsingle_of_ne (fun h => hc (by rw [h]; rfl)) 1

theorem span_infIdem_le_FS (v : InfinitePlace ℚ) :
    (Ideal.span {infIdem v} : Ideal AB) ≤ FS := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  refine Set.Finite.subset (Set.finite_empty) fun w hw => ?_
  refine absurd ?_ hw
  show (infIdem v).2 w = 0
  rw [infIdem_snd]
  rfl

/-- **Every atom of the ideal lattice of `𝔸_ℚ` is a coordinate ideal**, hence lies in `FS`. -/
theorem isAtom_le_FS {p : Ideal AB} (hp : IsAtom p) : p ≤ FS := by
  obtain ⟨z, hzp, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp.1
  rcases exists_mul_eq_coordIdem hz0 with ⟨v, y, hy⟩ | ⟨v, y, hy⟩
  · have hmem : finIdem v ∈ p := hy ▸ Ideal.mul_mem_right y p hzp
    have hle : (Ideal.span {finIdem v} : Ideal AB) ≤ p :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    have heq : (Ideal.span {finIdem v} : Ideal AB) = p :=
      ((hp.le_iff.mp hle).resolve_left (isAtom_span_finIdem v).1)
    exact heq ▸ span_finIdem_le_FS v
  · have hmem : infIdem v ∈ p := hy ▸ Ideal.mul_mem_right y p hzp
    have hle : (Ideal.span {infIdem v} : Ideal AB) ≤ p :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    have heq : (Ideal.span {infIdem v} : Ideal AB) = p :=
      ((hp.le_iff.mp hle).resolve_left (isAtom_span_infIdem v).1)
    exact heq ▸ span_infIdem_le_FS v

theorem socle_le_FS : Ring.socle AB ≤ FS := by
  rw [socle_eq_sSup_atoms]
  exact sSup_le fun p hp => isAtom_le_FS hp

/-! ### `FS ≤ socle` -/

/-- The infinite part of `x` is recovered by summing `x · e_w` over the (finitely many) infinite
places, since `∑_w Pi.single w 1 = 1`. -/
theorem sum_infIdem_fst (x : AB) :
    (∑ w : InfinitePlace ℚ, x * infIdem w).1 = x.1 := by
  have h1 : (∑ w : InfinitePlace ℚ, x * infIdem w).1
      = ∑ w : InfinitePlace ℚ, x.1 * (infIdem w).1 := by
    rw [Prod.fst_sum]
    exact Finset.sum_congr rfl fun w _ => prod_mul_fst x (infIdem w)
  rw [h1, ← Finset.mul_sum]
  have h2 : (∑ w : InfinitePlace ℚ, (infIdem w).1) = 1 := by
    have := Finset.univ_sum_single (1 : ∀ w : InfinitePlace ℚ, w.Completion)
    simpa [infIdem] using this
  rw [h2, mul_one]

theorem sum_infIdem_snd (x : AB) :
    (∑ w : InfinitePlace ℚ, x * infIdem w).2 = 0 := by
  rw [Prod.snd_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [prod_mul_snd, infIdem_snd, mul_zero]

theorem sum_finIdem_fst (x : AB) (F : Finset (HeightOneSpectrum ℤ)) :
    (∑ v ∈ F, x * finIdem v).1 = 0 := by
  rw [Prod.fst_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [prod_mul_fst, finIdem_fst, mul_zero]

open scoped Classical in
theorem sum_finIdem_snd_apply (x : AB) (F : Finset (HeightOneSpectrum ℤ))
    (u : HeightOneSpectrum ℤ) :
    (∑ v ∈ F, x * finIdem v).2 u = if u ∈ F then x.2 u else 0 := by
  have hcoe : (∑ v ∈ F, x * finIdem v).2 = ∑ v ∈ F, (x * finIdem v).2 := by
    rw [Prod.snd_sum]
  rw [hcoe]
  rw [show (∑ v ∈ F, (x * finIdem v).2) u
      = ∑ v ∈ F, ((x * finIdem v).2) u from
    map_sum (RestrictedProduct.evalRingHom
      (fun w : HeightOneSpectrum ℤ => w.adicCompletion ℚ) u) _ F]
  have hterm : ∀ v ∈ F, ((x * finIdem v).2) u = if u = v then x.2 u else 0 := by
    intro v _
    rw [prod_mul_snd, finIdem_snd, mul_fsingle, mul_one]
    rcases eq_or_ne u v with rfl | h
    · rw [fsingle_same, ite_eq_left rfl]
    · rw [fsingle_of_ne h, ite_eq_right h]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_ite_eq F u (fun _ => x.2 u)]

theorem FS_le_socle : FS ≤ Ring.socle AB := by
  intro x hx
  obtain hfin := mem_FS.mp hx
  set F : Finset (HeightOneSpectrum ℤ) := hfin.toFinset with hF
  have hdecomp : x = (∑ v ∈ F, x * finIdem v) + ∑ w : InfinitePlace ℚ, x * infIdem w := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, sum_finIdem_fst, sum_infIdem_fst, zero_add]
    · rw [Prod.snd_add, sum_infIdem_snd, add_zero]
      refine DFunLike.coe_injective (funext fun u => ?_)
      rw [sum_finIdem_snd_apply]
      by_cases hu : u ∈ F
      · rw [ite_eq_left hu]
      · rw [ite_eq_right hu]
        by_contra hc
        exact hu (by rw [hF, Set.Finite.mem_toFinset]; exact hc)
  rw [hdecomp]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun v _ => ?_)
    (Submodule.sum_mem _ fun w _ => ?_)
  · exact Ideal.mul_mem_left _ _ (finIdem_mem_socle v)
  · exact Ideal.mul_mem_left _ _ (infIdem_mem_socle w)

/-- **DART's `SUBSET_000007` / `SUBSET_000008` for `RING_000151`**: the socle of `𝔸_ℚ` is
`ℝ ⊕ (⊕_p ℚ_p)`, the adeles whose finite part has finite support.  `𝔸_ℚ` is commutative, so this
is simultaneously DART's left socle and its right socle. -/
theorem socle_eq_FS : Ring.socle AB = FS :=
  le_antisymm socle_le_FS FS_le_socle

@[dart_ring_fact]
theorem R_151_socle_eq : Ring.socle R_151 = FS := socle_eq_FS

/-- **DART's `SUBSET_000007` for `RING_000151`**: the *right* socle of `𝔸_ℚ`.  `𝔸_ℚ` is
commutative, so `op` is a ring isomorphism `AB ≃+* ABᵐᵒᵖ` and the right socle is the `op`-image
of `FS` (`socle_op_eq_map_toOpposite`, `DartLean/Slop/Socle/SubsetsOpposite.lean`). -/
theorem socle_op_eq_map_FS :
    Ring.socle ABᵐᵒᵖ = FS.map (RingEquiv.toOpposite AB : AB →+* ABᵐᵒᵖ) := by
  rw [socle_op_eq_map_toOpposite, socle_eq_FS]

@[dart_ring_fact]
theorem R_151_socle_op_eq :
    Ring.socle R_151ᵐᵒᵖ = FS.map (RingEquiv.toOpposite AB : AB →+* ABᵐᵒᵖ) := socle_op_eq_map_FS

end R_151

-- `𝔸_ℚ = InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ` is reduced because both factors are: each
-- element of the (Pi-type) `InfiniteAdeleRing ℚ` or the (restricted-product) `FiniteAdeleRing ℤ
-- ℚ` embeds injectively, pointwise, into a product of *fields* (`v.Completion` /
-- `v.adicCompletion ℚ`), and fields have no nonzero nilpotents.
@[dart_ring_fact]
theorem R_151_nilpotents_eq : nilpotents R_151 = {0} := by
  dsimp [R_151, nilpotents]
  have h1 : IsReduced (InfiniteAdeleRing ℚ) := by
    constructor
    intro x hx
    funext v
    obtain ⟨n, hn⟩ := hx
    have h : (x ^ n) v = (0 : InfiniteAdeleRing ℚ) v := congrFun hn v
    rw [Pi.pow_apply, Pi.zero_apply] at h
    exact isNilpotent_iff_eq_zero.mp ⟨n, h⟩
  have h2 : IsReduced (FiniteAdeleRing ℤ ℚ) := by
    constructor
    intro x hx
    apply DFunLike.coe_injective
    funext v
    have hnil :=
      hx.map (RestrictedProduct.evalRingHom (fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ) v)
    change IsNilpotent (x v) at hnil
    rw [isNilpotent_iff_eq_zero.mp hnil]
    rfl
  have hred : IsReduced (InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ) := inferInstance
  ext x
  exact isNilpotent_iff_eq_zero (R := InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ)

-- DART lists the Jacobson radical of `𝔸_ℚ` as `{0}`. Via `Ring.mem_jacobson_iff` it suffices,
-- for `x = (x∞, x_f) ≠ 0`, to produce `y` with `x * y + 1` a non-unit. If some infinite
-- coordinate `x∞ v ≠ 0`, take `y = (Pi.single v (-(x∞ v)⁻¹), 0)`; if some finite coordinate
-- `x_f v ≠ 0`, take `y = (0, RestrictedProduct.single _ v (-(x_f v)⁻¹))`. In either case the
-- `v`-coordinate of `x * y + 1` is `0`, which is not a unit in the (field) completion, and
-- unit-ness is inherited coordinatewise (`Prod.isUnit_iff`, `Pi.isUnit_iff`, and
-- `RestrictedProduct.evalRingHom` for the restricted-product factor).
@[dart_ring_fact]
theorem R_151_jacobson_eq : Ring.jacobson R_151 = ⊥ := by
  classical
  change Ring.jacobson (InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ) = ⊥
  rw [← Ideal.jacobson_bot]
  refine le_antisymm (fun x hx => ?_) bot_le
  rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff] at hx
  rw [Submodule.mem_bot]
  refine Prod.ext_iff.mpr ⟨?_, ?_⟩
  · by_contra h1
    obtain ⟨v, hv⟩ : ∃ v, x.1 v ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact h1 (funext h)
    set t : InfiniteAdeleRing ℚ := Pi.single v (-(x.1 v)⁻¹) with ht
    have hu := hx (t, 0)
    have h2 : IsUnit ((x.1 * t + 1) v) := Pi.isUnit_iff.mp (Prod.isUnit_iff.mp hu).1 v
    rw [show (x.1 * t + 1) v = 0 by
      change x.1 v * Pi.single v (-(x.1 v)⁻¹) v + 1 = 0
      rw [Pi.single_eq_same, mul_neg, mul_inv_cancel₀ hv, neg_add_cancel]] at h2
    exact not_isUnit_zero h2
  · by_contra h2
    obtain ⟨v, hv⟩ : ∃ v, x.2 v ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact h2 (DFunLike.coe_injective (funext fun w => h w))
    let s : FiniteAdeleRing ℤ ℚ := R_151.fsingle v (-(x.2 v)⁻¹)
    have hu := hx (0, s)
    have h3 : IsUnit ((x.2 * s + 1) v) :=
      ((Prod.isUnit_iff.mp hu).2).map
        (RestrictedProduct.evalRingHom (fun w : HeightOneSpectrum ℤ => w.adicCompletion ℚ) v)
    rw [show (x.2 * s + 1) v = 0 by
      change x.2 v * s v + 1 = 0
      rw [R_151.fsingle_same, mul_neg, mul_inv_cancel₀ hv, neg_add_cancel]] at h3
    exact not_isUnit_zero h3

/-- **Zero divisors** of the adele ring `𝔸_ℚ`: the adeles with a vanishing coordinate (at the
infinite place or at some prime).  Such an adele is killed by the corresponding coordinate
idempotent; one with no vanishing coordinate is regular because every completion is a field. -/
theorem R_151_mem_zeroDivisors_iff (x : R_151) :
    x ∈ zeroDivisors R_151 ↔
      (∃ w, (show R_151.AB from x).1 w = 0) ∨ ∃ v, (show R_151.AB from x).2 v = 0 := by
  change (show R_151.AB from x) ∈ zeroDivisors R_151.AB ↔ _
  generalize (show R_151.AB from x) = z
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨y, hy, hyz⟩
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    apply hy
    refine Prod.ext (funext fun w => ?_) (DFunLike.coe_injective (funext fun v => ?_))
    · have := congrFun (congrArg Prod.fst hyz) w
      rw [R_151.prod_mul_fst, R_151.inf_mul_apply] at this
      exact (mul_eq_zero.mp this).resolve_right (h1 w)
    · have : (y * z).2 v = (0 : R_151.AB).2 v := by rw [hyz]
      rw [R_151.snd_mul_apply] at this
      exact (mul_eq_zero.mp (this.trans rfl)).resolve_right (h2 v)
  · rintro (⟨w, hw⟩ | ⟨v, hv⟩)
    · refine ⟨R_151.infIdem w, R_151.infIdem_ne_zero w, Prod.ext (funext fun u => ?_) ?_⟩
      · rw [R_151.prod_mul_fst, R_151.inf_mul_apply, R_151.infIdem_fst]
        rcases eq_or_ne u w with rfl | h
        · rw [hw, mul_zero]; rfl
        · rw [Pi.single_eq_of_ne h, zero_mul]; rfl
      · rw [R_151.prod_mul_snd, R_151.infIdem_snd, zero_mul]; rfl
    · refine ⟨R_151.finIdem v, R_151.finIdem_ne_zero v, Prod.ext ?_ ?_⟩
      · rw [R_151.prod_mul_fst, R_151.finIdem_fst, zero_mul]; rfl
      · rw [R_151.prod_mul_snd, R_151.finIdem_snd, mul_comm, R_151.mul_fsingle, hv, zero_mul]
        exact R_151.fsingle_eq_zero_iff.mpr rfl

/-- `zeroDivisors R_151` as a set (`R_151_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_151_zeroDivisors_eq :
    (zeroDivisors R_151 : Set R_151) =
      {x : R_151 | (∃ w, (show R_151.AB from x).1 w = 0) ∨ ∃ v, (show R_151.AB from x).2 v = 0} :=
  Set.ext fun y => R_151_mem_zeroDivisors_iff (x := y)

/-- **Idempotents** of the adele ring `𝔸_ℚ`: the adeles all of whose coordinates are `0` or `1`. -/
theorem R_151_mem_idempotents_iff (x : R_151) :
    x ∈ idempotents R_151 ↔
      (∀ w, (show R_151.AB from x).1 w = 0 ∨ (show R_151.AB from x).1 w = 1) ∧
        ∀ v, (show R_151.AB from x).2 v = 0 ∨ (show R_151.AB from x).2 v = 1 := by
  change IsIdempotentElem (show R_151.AB from x) ↔ _
  generalize (show R_151.AB from x) = z
  constructor
  · intro hz
    refine ⟨fun w => ?_, fun v => ?_⟩
    · have := congrFun (congrArg Prod.fst hz.eq) w
      rw [R_151.prod_mul_fst, R_151.inf_mul_apply] at this
      exact IsIdempotentElem.iff_eq_zero_or_one.mp this
    · have : (z * z).2 v = z.2 v := by rw [hz.eq]
      rw [R_151.snd_mul_apply] at this
      exact IsIdempotentElem.iff_eq_zero_or_one.mp this
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun w => ?_) (DFunLike.coe_injective (funext fun v => ?_))
    · rw [R_151.prod_mul_fst, R_151.inf_mul_apply]
      rcases h1 w with h | h <;> rw [h] <;> simp
    · rw [R_151.snd_mul_apply]
      rcases h2 v with h | h <;> rw [h] <;> simp

/-- `idempotents R_151` as a set (`R_151_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_151_idempotents_eq :
    (idempotents R_151 : Set R_151) =
      {x : R_151 | (∀ w, (show R_151.AB from x).1 w = 0 ∨ (show R_151.AB from x).1 w = 1) ∧ ∀ v,
        (show R_151.AB from x).2 v = 0 ∨ (show R_151.AB from x).2 v = 1} :=
  Set.ext fun y => R_151_mem_idempotents_iff (x := y)

/-- **Units** of the adele ring `𝔸_ℚ`: the adeles with every coordinate nonzero and only finitely
many finite coordinates of valuation `≠ 1` (i.e. almost all finite coordinates are `p`-adic units).
This is `RestrictedProduct.isUnit_iff` for the finite part, with `IsUnit` in `ℤ_p` read off the
valuation (`adicCompletionIntegers.isUnit_iff_valued_eq_one`). -/
theorem R_151_mem_units_iff (x : R_151) :
    x ∈ units R_151 ↔
      (∀ w, (show R_151.AB from x).1 w ≠ 0) ∧ (∀ v, (show R_151.AB from x).2 v ≠ 0) ∧
        {v | Valued.v ((show R_151.AB from x).2 v) ≠ 1}.Finite := by
  change IsUnit (show R_151.AB from x) ↔ _
  generalize (show R_151.AB from x) = z
  have h1 : IsUnit z.1 ↔ ∀ w, z.1 w ≠ 0 := by
    change IsUnit (show ∀ w : InfinitePlace ℚ, w.Completion from z.1) ↔ _
    rw [Pi.isUnit_iff]
    simp only [isUnit_iff_ne_zero]
  rw [Prod.isUnit_iff, h1, show IsUnit z.2 ↔ _ from RestrictedProduct.isUnit_iff]
  simp only [isUnit_iff_ne_zero, Filter.eventually_cofinite]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine Iff.of_eq (congrArg _ (Set.ext fun v => ?_))
  simp only [Set.mem_ofPred_eq, not_iff_not]
  have hmem : Valued.v (z.2 v) = 1 → z.2 v ∈ HeightOneSpectrum.adicCompletionIntegers ℚ v :=
    fun h1 => (HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ v).mpr h1.le
  constructor
  · rintro ⟨h, hu⟩
    exact (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one
      (a := ⟨z.2 v, h⟩)).mp hu
  · intro h1
    exact ⟨hmem h1, (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one
      (a := ⟨z.2 v, hmem h1⟩)).mpr h1⟩

/-- `units R_151` as a set (`R_151_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_151_units_eq :
    (units R_151 : Set R_151) =
      {x : R_151 | (∀ w, (show R_151.AB from x).1 w ≠ 0) ∧ (∀ v, (show R_151.AB from x).2 v ≠ 0) ∧
        {v | Valued.v ((show R_151.AB from x).2 v) ≠ 1}.Finite} :=
  Set.ext fun y => R_151_mem_units_iff (x := y)

end DartLean
