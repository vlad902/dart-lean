module

public import DartLean.Slop.Rings.R_224.P_87
public import DartLean.Slop.Rings.R_224.Properties
public import DartLean.Slop.Rings.R_125.Dimension
public import DartLean.Slop.Dimension.GlazGlobalDimTwo
public import DartLean.Slop.Dimension.WeakGlobalDimFGIdeals
public import DartLean.Slop.Dimension.WeakGlobalDimSymmetric
public import DartLean.Slop.Modules.FlatKernelNoncomm
public import DartLean.Slop.Rings.R_224.Dimension
public import DartLean.Slop.Dimension.OsofskyExact
public import DartLean.Slop.Rings.R_177.Def
import DartLean.Slop.Rings.R_224.Properties
import DartLean.Slop.Rings.R_177.Dimension
import DartLean.Slop.Rings.R_224.KoszulDual

@[expose] public section

/-! # Global and weak global dimension of the Herbera–Menal restricted product

Each coordinate row kernel is projective over its coefficient ring, since the coefficient
ring has global dimension at most two. Using uniformly many kernel generators lets us
assemble the coordinate splittings over the restricted product. The resulting projective
second syzygies give the upper bound. Coherence and failure of semiheredity give the lower
bound.
-/

open CategoryTheory Filter

namespace DartLean

namespace R_224

private noncomputable def combine {B : Type} [Ring B] {ι κ : Type} [Fintype ι]
    (g : ι → κ → B) : (ι → B) →ₗ[B] (κ → B) :=
  LinearMap.pi fun j => row fun k => g k j

private theorem combine_apply {B : Type} [Ring B] {ι κ : Type} [Fintype ι]
    (g : ι → κ → B) (x : ι → B) (j : κ) :
    combine g x j = ∑ k, x k * g k j := rfl

private theorem combine_single {B : Type} [Ring B] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → κ → B) (k : ι) : combine g (Pi.single k 1) = g k := by
  ext j
  simp [combine_apply, Pi.single_apply]

private theorem map_combine {B C : Type} [Ring B] [Ring C] {ι κ : Type} [Fintype ι]
    (f : B →+* C) (g : ι → κ → B) (x : ι → B) :
    f ∘ combine g x = combine (fun k => f ∘ g k) (f ∘ x) := by
  ext j
  simp [combine_apply, Function.comp_def, map_sum]

private theorem exists_split_matrix {B : Type} [Ring B] {n : ℕ} {ι : Type} [Fintype ι]
    (a : Fin n → B) (hgd : globalDimension.{0} B ≤ 2) (g : ι → Fin n → B)
    (hg : ∀ k, row a (g k) = 0)
    (hgen : ∀ x, row a x = 0 → ∃ c : ι → B, ∑ k, c k • g k = x) :
    ∃ b : ι → ι → B, (∀ k, combine g (b k) = g k) ∧
      ∀ x, combine g x = 0 → combine b x = 0 := by
  classical
  have hp : ∀ x, row a (combine g x) = 0 := by
    intro x
    have he : combine g x = ∑ k, x k • g k := by ext j; simp [combine_apply, smul_eq_mul]
    rw [he, map_sum]
    simp [hg]
  let p := (combine g).codRestrict (LinearMap.ker (row a))
    (fun x => LinearMap.mem_ker.mpr (hp x))
  have hsurj : Function.Surjective p := by
    rintro ⟨x, hx⟩
    obtain ⟨c, hc⟩ := hgen x (LinearMap.mem_ker.mp hx)
    refine ⟨c, Subtype.ext ?_⟩
    funext j
    simpa [p, combine_apply, smul_eq_mul] using congrFun hc j
  have hK := GlazDimTwo.projective_ker_of_globalDimension_le_two hgd
    (LinearMap.range (row a)) (row a).rangeRestrict (row a).surjective_rangeRestrict
  have : Module.Projective B (LinearMap.ker (row a)) := by
    rw [← LinearMap.ker_rangeRestrict]
    exact hK
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hsurj
  let b (k : ι) := s (p (Pi.single k 1))
  have hb (x : ι → B) : combine b x = s (p x) := by
    have he : x = ∑ k, x k • Pi.single k (1 : B) := by
      ext j
      simp [Pi.single_apply, smul_eq_mul]
    conv_rhs => rw [he]
    funext j
    simp [b, combine_apply, smul_eq_mul]
  refine ⟨b, fun k => ?_, fun x hx => ?_⟩
  · have h := congrArg (fun f : LinearMap.ker (row a) →ₗ[B] LinearMap.ker (row a) =>
      (f (p (Pi.single k 1)) : Fin n → B)) hs
    simpa [b, p, combine_single] using h
  · rw [hb, show p x = 0 by exact Subtype.ext hx, map_zero]

private theorem coordinate_split {n : ℕ} (a : Fin n → R_125.Frac) :
    ∃ (g : Slots n → Fin n → R_125.Frac) (b : Slots n → Slots n → R_125.Frac),
      (∀ k, row a (g k) = 0) ∧
      (∀ k, combine g (b k) = g k) ∧
      (∀ x, combine g x = 0 → combine b x = 0) ∧
      (∀ x, row a x = 0 → ∃ c : Slots n → R_125.Frac, ∑ k, c k • g k = x) ∧
      ((∀ j, a j ∈ coefficientRing) →
        (∀ k j, g k j ∈ coefficientRing) ∧ (∀ k l, b k l ∈ coefficientRing) ∧
        ∀ x, row a x = 0 → (∀ j, x j ∈ coefficientRing) →
          ∃ c : Slots n → R_125.Frac, (∀ k, c k ∈ coefficientRing) ∧
            ∑ k, c k • g k = x) := by
  classical
  obtain ⟨g, hg, hgen, hcoeff⟩ := coordinate_generators a
  by_cases ha : ∀ j, a j ∈ coefficientRing
  · obtain ⟨hgc, hcoefgen⟩ := hcoeff ha
    let a' : Fin n → coefficientRing := fun j => ⟨a j, ha j⟩
    let g' (k : Slots n) (j : Fin n) : coefficientRing := ⟨g k j, hgc k j⟩
    let f := coefficientRing.subtype
    have hgd : globalDimension.{0} coefficientRing ≤ 2 :=
      (globalDimension_eq_of_ringEquiv coefficientEquiv).ge.trans R_125.globalDimension_le_two
    obtain ⟨b, hb, hzero⟩ := exists_split_matrix a' hgd g' (fun k => by
      apply coefficientRing.subtype_injective
      rw [map_row, map_zero]
      exact hg k) (fun x hx => by
      have hx' : row a (f ∘ x) = 0 := by
        change row (f ∘ a') (f ∘ x) = 0
        rw [← map_row, hx, map_zero]
      obtain ⟨c, hc, he⟩ := hcoefgen (f ∘ x) hx'
        (fun j => (x j).property)
      refine ⟨fun k => ⟨c k, hc k⟩, ?_⟩
      funext j
      apply coefficientRing.subtype_injective
      simpa [f, g', Finset.sum_apply, smul_eq_mul, map_sum] using congrFun he j)
    let B (k : Slots n) := f ∘ b k
    refine ⟨g, B, hg, fun k => ?_, fun x hx => ?_, hgen,
      fun _ => ⟨hgc, fun k l => (b k l).property, hcoefgen⟩⟩
    · change combine (fun k => f ∘ g' k) (f ∘ b k) = g k
      rw [← map_combine f g' (b k), hb]
      rfl
    · -- Check the splitting on a relation over the fractions by clearing its denominators.
      obtain ⟨d, hd, hdx⟩ := exists_left_denominator x
      let x' (k : Slots n) : coefficientRing := ⟨(d : R_125.Frac) * x k, hdx k⟩
      have hx' : combine g' x' = 0 := by
        funext j
        apply coefficientRing.subtype_injective
        have h := congrFun (map_combine f g' x') j
        change f (combine g' x' j) = combine g ((d : R_125.Frac) • x) j at h
        rw [h, map_smul, hx, smul_zero]
        rfl
      have h := map_combine f b x'
      rw [hzero _ hx'] at h
      change f ∘ (0 : Slots n → coefficientRing) = combine B ((d : R_125.Frac) • x) at h
      rw [map_smul] at h
      have hd' : (d : R_125.Frac) ≠ 0 := fun h => hd (Subtype.ext h)
      ext k
      exact (mul_eq_zero.mp ((congrFun h k).symm.trans (map_zero f))).resolve_left hd'
  · have hgd : globalDimension.{0} R_125.Frac ≤ 2 := by
      have hh : globalDimension.{0} R_125.Frac ≤ 0 :=
        (globalDimension_le_zero_iff _).mpr fun _ => inferInstance
      exact hh.trans (by norm_num)
    obtain ⟨b, hb, hzero⟩ := exists_split_matrix a hgd g hg hgen
    exact ⟨g, b, hg, hb, hzero, hgen, fun h => (ha h).elim⟩

private theorem projective_ker_row {n : ℕ} (a : Fin n → R_224) :
    Module.Projective R_224 (LinearMap.ker (row a)) := by
  classical
  choose g b hg hb hzero hgen hcoeff using fun i => coordinate_split (eval i ∘ a)
  have ha : ∀ᶠ i in cofinite, ∀ j, eval i (a j) ∈ coefficientRing :=
    eventually_all.mpr fun j => (a j).property
  let G (k : Slots n) (j : Fin n) : R_224 :=
    RestrictedProduct.mk (fun i => g i k j) (ha.mono fun i hi => (hcoeff i hi).1 k j)
  let B (k l : Slots n) : R_224 :=
    RestrictedProduct.mk (fun i => b i k l) (ha.mono fun i hi => (hcoeff i hi).2.1 k l)
  have hspan := span_assembled_kernel a g hg hgen
    (fun i hi => ⟨(hcoeff i hi).1, (hcoeff i hi).2.2⟩) G (fun _ _ _ => rfl)
  let p := (combine G).codRestrict (LinearMap.ker (row a)) (fun x => by
    rw [← hspan]
    refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨x, ?_⟩
    ext j
    simp [combine_apply, smul_eq_mul])
  have hp : Function.Surjective p := by
    rintro ⟨x, hx⟩
    rw [← hspan] at hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
    refine ⟨c, Subtype.ext ?_⟩
    funext j
    simpa [p, combine_apply, smul_eq_mul] using congrFun hc j
  have hpb : ∀ x, p (combine B x) = p x := by
    suffices h : p.comp (combine B) = p from fun x => LinearMap.congr_fun h x
    apply (Pi.basisFun R_224 (Slots n)).ext
    intro k
    change p (combine B (Pi.single k 1)) = p (Pi.single k 1)
    rw [combine_single]
    apply Subtype.ext
    change combine G (B k) = combine G (Pi.single k 1)
    rw [combine_single]
    funext j
    apply R_224.ext
    intro i
    exact (congrFun (map_combine (eval i) G (B k)) j).trans (congrFun (hb i k) j)
  have hker : LinearMap.ker p ≤ LinearMap.ker (combine B) := by
    intro x hx
    have hx' : combine G x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    apply LinearMap.mem_ker.mpr
    funext k
    apply R_224.ext
    intro i
    have he : combine (g i) (eval i ∘ x) = 0 := by
      have hh := map_combine (eval i) G x
      rw [hx'] at hh
      exact hh.symm.trans (funext fun _ => map_zero _)
    exact (congrFun (map_combine (eval i) B x) k).trans
      ((congrFun (hzero i _ he) k).trans (map_zero _).symm)
  let e := LinearMap.quotKerEquivOfSurjective p hp
  let s := ((LinearMap.ker p).liftQ (combine B) hker).comp e.symm.toLinearMap
  refine Module.Projective.of_split s p ?_
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := hp x
  change p (((LinearMap.ker p).liftQ (combine B) hker) (e.symm (p y))) = p y
  rw [show e.symm (p y) = (LinearMap.ker p).mkQ y from
    e.symm_apply_eq.mpr (LinearMap.quotKerEquivOfSurjective_apply_mk p hp y)]
  exact hpb y

private theorem pd_quotient_le_two (I : Ideal R_224) (hI : I.FG) :
    HasProjectiveDimensionLE (ModuleCat.of R_224 (R_224 ⧸ I)) 2 := by
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hrange : LinearMap.range (row a) = I := by
    rw [← ha]
    ext x
    exact LinearMap.mem_range.trans (Submodule.mem_span_range_iff_exists_fun _).symm
  let p := (row a).rangeRestrict
  have : Module.Projective R_224 (LinearMap.ker p) := by
    change Module.Projective R_224 (LinearMap.ker (row a).rangeRestrict)
    rw [LinearMap.ker_rangeRestrict]
    exact projective_ker_row a
  have h := hasProjectiveDimensionLE_one_of_exact (LinearMap.ker p).subtype p
    (LinearMap.exact_subtype_ker_map p) Subtype.val_injective (row a).surjective_rangeRestrict
  exact hasProjectiveDimensionLE_quotient_succ I 1 (hrange ▸ h)

end R_224

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The weak global dimension is two. -/
@[dart_ring_fact]
theorem R_224_weakGlobalDim_eq : weakGlobalDim R_224 = 2 := by
  let : StarRing R_224 := Classical.choice P_163_R_224
  let e := starRingEquiv (R := R_224)
  refine le_antisymm ?_ (two_le_of_not_le_one fun h => not_P_71_right_R_224 ?_)
  · refine WeakGlobalDimFG.weakGlobalDim_le_of_fg 2 fun J hJ => ?_
    let I : Ideal R_224 := J.comap e
    have hI : I.FG := by
      rw [show I = J.map e.symm from (Ideal.map_symm e).symm]
      exact Ideal.FG.map hJ (e.symm : R_224ᵐᵒᵖ →+* R_224)
    have hmap : Submodule.map (e.toSemilinearEquiv : R_224 →ₛₗ[(e : R_224 →+* R_224ᵐᵒᵖ)] R_224ᵐᵒᵖ)
        (I : Submodule R_224 R_224) = (J : Submodule R_224ᵐᵒᵖ R_224ᵐᵒᵖ) := by
      ext x
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        refine ⟨e.symm x, ?_, by simp⟩
        change e (e.symm x) ∈ J
        simpa using hx
    let eq : (ModuleCat.of R_224 (R_224 ⧸ I)) ≃ₛₗ[RingHomClass.toRingHom e]
        (ModuleCat.of R_224ᵐᵒᵖ (R_224ᵐᵒᵖ ⧸ J)) := Submodule.Quotient.equiv (I : Submodule R_224 R_224)
      (J : Submodule R_224ᵐᵒᵖ R_224ᵐᵒᵖ) e.toSemilinearEquiv hmap
    have := R_224.pd_quotient_le_two I hI
    exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e eq 2
  · apply P_71.well_defined e
    intro I hI
    have : Module.FinitePresentation R_224 I := P_87_left_R_224 I hI
    exact projective_of_isFlat_of_finitePresentation (isFlat_ideal_of_weakGlobalDim_le_one h I)

end DartLean

/-! ## Cardinality bounds for the global dimensions of the Herbera–Menal restricted product -/

namespace DartLean.R_224

open _root_.Cardinal

private noncomputable def indicator (L : Set ℕ) : R_224 := by
  classical
  exact RestrictedProduct.mk (piIndicator (fun _ : ℕ ↦ R_125.Frac) L)
    (.of_forall fun i ↦ by
      by_cases h : i ∈ L <;> simp [piIndicator, h])

private theorem eval_indicator (L : Set ℕ) (i : ℕ) :
    eval i (indicator L) = piIndicator (fun _ : ℕ ↦ R_125.Frac) L i := rfl

private theorem niceFamily :
    IsNiceFamily (fun L : Set ℕ ↦ indicator (indepSet L)) := by
  apply IsNiceFamily.of_boolean
  · intro L M
    ext i
    rw [map_mul, eval_indicator, eval_indicator, eval_indicator, piIndicator_inter]
    rfl
  · ext i
    rw [eval_indicator, map_zero, piIndicator_empty]
    rfl
  · intro i h
    apply piIndicator_singleton_ne_zero (fun _ : ℕ ↦ R_125.Frac) i
    funext j
    rw [← eval_indicator, h, map_zero]
    rfl

/-- The continuum-sized independent family of indicator idempotents gives Osofsky's
lower bound for left global dimension. -/
theorem globalDimension_ge_alephIndex :
    ((alephIndexENat Cardinal.continuum.{0} + 1 : ℕ∞) : WithBot ℕ∞) ≤ globalDimension.{0} R_224 := by
  have hcard : Cardinal.mk (Set ℕ) = Cardinal.continuum := by
    rw [mk_set, mk_nat, two_power_aleph0]
  simpa only [Nat.cast_zero, add_zero] using
    (alephIndexENat_add_le_globalDimension_of_hasExactPD (S := R_224) 0 aleph_one_le_continuum
      fun n hn h ↦ by
        simpa only [add_zero] using niceFamily.hasExactPD_of_le hn (h.trans_eq hcard.symm))

/-- Osofsky's bound from cardinality and weak global dimension, on the left. -/
theorem globalDimension_le_alephIndex_add_three :
    globalDimension.{0} R_224 ≤ ((alephIndexENat Cardinal.continuum.{0} + 1 + 2 : ℕ∞) : WithBot ℕ∞) := by
  refine Osofsky.globalDimension_le_weakGlobalDim_add_alephIndex.trans_eq ?_
  rw [R_224_weakGlobalDim_eq, R_224_card_eq]
  change ((2 : ℕ∞) : WithBot ℕ∞) + _ + ((1 : ℕ∞) : WithBot ℕ∞) = _
  rw [← WithBot.coe_add, ← WithBot.coe_add]
  congr 1
  ac_rfl

/-- A two-degree comparison with the countable product of rational fields sharpens the
global dimension bounds to an equality. -/
theorem globalDimension_eq_of_row_scalars_le
    (h : ∀ n : ℕ, globalDimension.{0} R_224 ≤ ((n + 2 : ℕ) : WithBot ℕ∞) →
      globalDimension.{0} R_177 ≤ (n : WithBot ℕ∞)) :
    globalDimension.{0} R_224 =
      ((alephIndexENat Cardinal.continuum.{0} + 1 + 2 : ℕ∞) : WithBot ℕ∞) := by
  refine le_antisymm globalDimension_le_alephIndex_add_three ?_
  by_cases htop : alephIndexENat Cardinal.continuum.{0} = ⊤
  · simpa [htop] using globalDimension_ge_alephIndex
  let n := (alephIndexENat Cardinal.continuum.{0}).toNat
  have hindex : alephIndexENat Cardinal.continuum.{0} = (n : ℕ∞) :=
    (ENat.natCast_toNat htop).symm
  have hlower : ((n + 2 + 1 : ℕ) : WithBot ℕ∞) ≤ globalDimension.{0} R_224 := by
    by_contra! hlt
    have hle : globalDimension.{0} R_224 ≤ ((n + 2 : ℕ) : WithBot ℕ∞) := by
      apply ENat.WithBot.lt_add_one_iff.mp
      exact_mod_cast hlt
    have hbase := h n hle
    rw [R_177_globalDimension_eq, hindex] at hbase
    have : n + 1 ≤ n := by exact_mod_cast hbase
    omega
  rw [hindex]
  have heq : (((n : ℕ∞) + 1 + 2 : ℕ∞) : WithBot ℕ∞) = ((n + 2 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [show n + 2 + 1 = n + 1 + 2 by omega]
    push_cast
    norm_num
  rwa [heq]

end DartLean.R_224

namespace DartLean

/-- The left global dimension of the restricted product is the continuum's aleph index
plus three, with the value infinite at and above the limit cardinal. -/
@[dart_ring_fact]
theorem R_224_globalDimension_eq :
    globalDimension.{0} R_224 =
      ((alephIndexENat Cardinal.continuum.{0} + 1 + 2 : ℕ∞) : WithBot ℕ∞) :=
  R_224.globalDimension_eq_of_row_scalars_le R_224.rowScalars_globalDimension_le_of_le_add_two

/-- The involution gives the same global dimension on the right. -/
@[dart_ring_fact]
theorem R_224_globalDimension_op_eq :
    globalDimension.{0} R_224ᵐᵒᵖ =
      ((alephIndexENat Cardinal.continuum.{0} + 1 + 2 : ℕ∞) : WithBot ℕ∞) := by
  rw [← globalDimension_eq_of_ringEquiv R_224.opEquiv, R_224_globalDimension_eq]

end DartLean
