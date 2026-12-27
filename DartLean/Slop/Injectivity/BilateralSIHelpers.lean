module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Injectivity.SimpleInjective
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.Injectivity.MininjectiveHelpers
public import Mathlib.LinearAlgebra.LinearPMap

@[expose] public section

universe u

namespace DartLean
namespace BilateralSI

open MulOpposite IdealHomExtension

variable {R : Type u} [Ring R]

/-- If `A ≃ B` is an isomorphism of left ideals with `B` simple, then the image of any
`x ∈ A` is `x` times a right multiplier.  This uses only left simple-injectivity. -/
theorem exists_mul_eq_of_equiv_isAtom (h107 : P_107.left R)
    {A B : Ideal R} (hB : IsAtom B) (e : A ≃ₗ[R] B) {x : R} (hx : x ∈ A) :
    ∃ a : R, (e ⟨x, hx⟩ : R) = x * a := by
  let f : A →ₗ[R] R := B.subtype ∘ₗ e.toLinearMap
  have hrange : LinearMap.range f = B := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact (e y).property
    · intro y hy
      obtain ⟨z, hz⟩ := e.surjective ⟨y, hy⟩
      refine ⟨z, ?_⟩
      simp [f, hz]
  have hsimple : IsSimpleModule R (LinearMap.range f) := by
    rw [hrange]
    exact isSimpleModule_iff_isAtom.mpr hB
  obtain ⟨a, ha⟩ := (P_107_left_iff R).mp h107 A f hsimple
  refine ⟨a, ?_⟩
  simpa [f] using ha x hx

private theorem mkSpanSingleton'_apply_mul {R : Type u} [Ring R] (x y : R)
    (H : ∀ c : R, c • x = 0 → c • y = 0) (c : R) :
    (LinearPMap.mkSpanSingleton' (σ := RingHom.id R) x y H)
        ⟨c • x, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩ = c • y :=
  LinearPMap.mkSpanSingleton'_apply (σ := RingHom.id R) x y H c _

/-- **Bilateral simple-injective finite multiplicity.**  If `R` is left and right
simple-injective and `W` is a simple left ideal, then no isotypic component of the form
`L ≅ ⊕_ι W` can have infinite `ι`. -/
theorem finite_of_bilateral (hL : P_107.left R) (hR : P_107.right R)
    {W L : Ideal R} [hW : IsSimpleModule R W]
    {ι : Type u} (e : L ≃ₗ[R] (ι →₀ W)) : Finite ι := by
  classical
  by_contra hnotfin
  have hinf : Infinite ι := not_finite_iff_infinite.mp hnotfin
  let ν : ℕ → ι := Infinite.natEmbedding ι
  have hν : Function.Injective ν := (Infinite.natEmbedding ι).injective
  have hmi : P_179.left R := MinInjKasch.P_179_left_of_P_107 hL
  have hWne : W ≠ ⊥ := (isSimpleModule_iff_isAtom.mp hW).1
  obtain ⟨w0, hw0W, hw0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  let w : W := ⟨w0, hw0W⟩
  have hw0 : w ≠ 0 := fun h => hw0ne (congrArg Subtype.val h)
  -- The chosen generators `x n` of copies of `W` inside `L`.
  let x : ℕ → R := fun n => ((e.symm (Finsupp.single (ν n) w) : L) : R)
  have hxL : ∀ n, x n ∈ L := fun n => (e.symm (Finsupp.single (ν n) w)).property
  have hxe : ∀ n, e ⟨x n, hxL n⟩ = Finsupp.single (ν n) w := fun n => by
    change e (e.symm (Finsupp.single (ν n) w)) = _
    exact e.apply_symm_apply _
  have hx0 : ∀ n, x n ≠ 0 := by
    intro n h0
    have hne : Finsupp.single (ν n) w ≠ 0 := Finsupp.single_ne_zero.mpr hw0
    apply hne
    rw [← hxe n]
    have hz : (⟨x n, hxL n⟩ : L) = 0 := Subtype.ext h0
    rw [hz, map_zero]
  -- Coordinate embeddings `W → R`.
  let φ : (n : ℕ) → (W →ₗ[R] R) := fun n =>
    L.subtype ∘ₗ e.symm.toLinearMap ∘ₗ (Finsupp.lsingle (ν n) : W →ₗ[R] (ι →₀ W))
  have hφw : ∀ n, φ n w = x n := fun n => by
    simp [φ, x]
  have hφinj : ∀ n, Function.Injective (φ n) := by
    intro n a b hab
    have hval : (e.symm (Finsupp.single (ν n) a) : L) =
        e.symm (Finsupp.single (ν n) b) := Subtype.ext hab
    have hsingle : Finsupp.single (ν n) a = Finsupp.single (ν n) b :=
      e.symm.injective hval
    exact Finsupp.single_injective (ν n) hsingle
  let eW : (n : ℕ) → (W ≃ₗ[R] LinearMap.range (φ n)) := fun n =>
    LinearEquiv.ofInjective (φ n) (hφinj n)
  have hRangeSimple : ∀ n, IsSimpleModule R (LinearMap.range (φ n)) := fun n =>
    IsSimpleModule.congr (eW n).symm
  have hRangeAtom : ∀ n, IsAtom (LinearMap.range (φ n)) := fun n =>
    isSimpleModule_iff_isAtom.mp (hRangeSimple n)
  have hxRange : ∀ n, x n ∈ LinearMap.range (φ n) := fun n =>
    ⟨w, by rw [hφw n]⟩
  have hspanAtom₁ : IsAtom (Ideal.span ({x 1} : Set R)) :=
    MinInjHelpers.isAtom_span_of_mem (hRangeAtom 1) (hxRange 1) (hx0 1)
  -- Each copy generator is a right multiple of `x 1`.
  have hxa : ∀ n, ∃ a : R, x 1 * a = x n := by
    intro n
    let eθ : LinearMap.range (φ 1) ≃ₗ[R] LinearMap.range (φ n) :=
      (eW 1).symm.trans (eW n)
    have hθx : ((eθ ⟨x 1, hxRange 1⟩ : LinearMap.range (φ n)) : R) = x n := by
      change ((eW n ((eW 1).symm ⟨x 1, hxRange 1⟩) : LinearMap.range (φ n)) : R) = x n
      have h1 : (eW 1).symm ⟨x 1, hxRange 1⟩ = w := by
        apply (eW 1).injective
        rw [LinearEquiv.apply_symm_apply]
        exact Subtype.ext (by
          change ((eW 1 w : LinearMap.range (φ 1)) : R) = x 1
          rw [show ((eW 1 w : LinearMap.range (φ 1)) : R) = φ 1 w from rfl, hφw 1])
      rw [h1]
      change φ n w = x n
      rw [hφw n]
    obtain ⟨a, ha⟩ := exists_mul_eq_of_equiv_isAtom hL (hRangeAtom n) eθ (x := x 1)
      (hxRange 1)
    refine ⟨a, ?_⟩
    rw [← ha, hθx]
  choose a ha using hxa
  -- Coordinate projection `gm` from `L` onto the `m`-th copy.
  have hgm : ∀ m : ℕ, ∃ ε : R, (∀ z (hz : z ∈ L),
      z * ε = φ 1 ((FunLike.evalLinearMap R (ι →₀ W) (ν m) : (ι →₀ W) →ₗ[R] W)
        (e ⟨z, hz⟩))) := by
    intro m
    let πm : (ι →₀ W) →ₗ[R] W := FunLike.evalLinearMap R (ι →₀ W) (ν m)
    let gm : L →ₗ[R] R := (φ 1).comp (πm.comp e.toLinearMap)
    have hsurj : Function.Surjective (πm.comp e.toLinearMap) := by
      intro u
      obtain ⟨l, hl⟩ := e.surjective (Finsupp.single (ν m) u)
      refine ⟨l, ?_⟩
      change (FunLike.evalLinearMap R (ι →₀ W) (ν m) : (ι →₀ W) →ₗ[R] W) (e l) = u
      rw [hl, FunLike.evalLinearMap_apply, Finsupp.single_eq_same]
    have hgmrange : LinearMap.range gm = LinearMap.range (φ 1) := by
      change LinearMap.range ((φ 1) ∘ₗ (πm.comp e.toLinearMap)) = _
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
    have hgmsimple : IsSimpleModule R (LinearMap.range gm) := by
      rw [hgmrange]
      exact hRangeSimple 1
    obtain ⟨ε, hε⟩ := (P_107_left_iff R).mp hL L gm hgmsimple
    refine ⟨ε, fun z hz => ?_⟩
    rw [← hε z hz]
    rfl
  choose ε hε using hgm
  have hεx : ∀ m n, x n * ε m = if n = m then x 1 else 0 := by
    intro m n
    rw [hε m (x n) (hxL n), hxe n]
    rw [FunLike.evalLinearMap_apply, Finsupp.single_apply]
    by_cases hnm : n = m
    · subst hnm
      simp [hφw 1]
    · have hne : ν m ≠ ν n := fun h => hnm (hν h).symm
      simp [hnm, hne]
  -- The right ideal of elements making all but finitely many `x n * r` vanish.
  let supp : R → Set ℕ := fun r => Function.support (fun n => x n * r)
  have hsmul_unop : ∀ (c z : Rᵐᵒᵖ), (c • z).unop = z.unop * c.unop := by
    intro c z
    change (c * z).unop = _
    simp [MulOpposite.unop_mul]
  let I : Ideal Rᵐᵒᵖ :=
    { carrier := {z : Rᵐᵒᵖ | (supp z.unop).Finite}
      zero_mem' := by
        change (supp (0 : R)).Finite
        refine Set.finite_empty.subset ?_
        intro n hn
        simp [supp] at hn
      add_mem' := by
        intro y z hy hz
        change (supp (y.unop + z.unop)).Finite
        refine (hy.union hz).subset ?_
        intro n hn
        by_contra hcon
        rw [Set.mem_union, not_or] at hcon
        apply hn
        change x n * (y.unop + z.unop) = 0
        rw [mul_add]
        have hy0 : x n * y.unop = 0 := by
          by_contra h
          exact hcon.1 (show n ∈ supp y.unop from h)
        have hz0 : x n * z.unop = 0 := by
          by_contra h
          exact hcon.2 (show n ∈ supp z.unop from h)
        rw [hy0, hz0, add_zero]
      smul_mem' := by
        intro c z hz
        change (supp (c • z).unop).Finite
        rw [hsmul_unop c z]
        refine hz.subset ?_
        intro n hn
        by_contra hcon
        apply hn
        change x n * (z.unop * c.unop) = 0
        have hz0 : x n * z.unop = 0 := by
          by_contra h
          exact hcon (show n ∈ supp z.unop from h)
        rw [← mul_assoc, hz0, zero_mul] }
  have hfin : ∀ z : I, (supp z.val.unop).Finite := fun z => z.property
  let f : I →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    { toFun := fun z => op (∑ n ∈ (hfin z).toFinset, x n * z.val.unop)
      map_add' := by
        intro y z
        let A := (hfin y).toFinset
        let B := (hfin z).toFinset
        let T := (hfin (y + z)).toFinset
        let S := A ∪ B
        apply MulOpposite.unop_injective
        simp only [unop_op, unop_add]
        have hTS : T ⊆ S := by
          intro n hnT
          by_contra hnS
          have hny : n ∉ A := fun h => hnS (Finset.mem_union_left B h)
          have hnz : n ∉ B := fun h => hnS (Finset.mem_union_right A h)
          have hy0 : x n * y.val.unop = 0 := by
            by_contra h
            exact hny ((hfin y).mem_toFinset.mpr h)
          have hz0 : x n * z.val.unop = 0 := by
            by_contra h
            exact hnz ((hfin z).mem_toFinset.mpr h)
          have hT0 : x n * (y + z).val.unop = 0 := by
            change x n * (y.val.unop + z.val.unop) = 0
            rw [mul_add, hy0, hz0, add_zero]
          exact ((hfin (y + z)).mem_toFinset.mp hnT) hT0
        have hzeroS : ∀ n ∈ S, n ∉ T → x n * (y + z).val.unop = 0 := by
          intro n _ hnT
          by_contra h
          exact hnT ((hfin (y + z)).mem_toFinset.mpr h)
        have hzeroYA : ∀ n ∈ S, n ∉ A → x n * y.val.unop = 0 := by
          intro n _ hnA
          by_contra h
          exact hnA ((hfin y).mem_toFinset.mpr h)
        have hzeroZB : ∀ n ∈ S, n ∉ B → x n * z.val.unop = 0 := by
          intro n _ hnB
          by_contra h
          exact hnB ((hfin z).mem_toFinset.mpr h)
        calc
          (∑ n ∈ T, x n * (y + z).val.unop)
              = ∑ n ∈ T, (x n * y.val.unop + x n * z.val.unop) := by
                refine Finset.sum_congr rfl fun n _ => ?_
                change x n * (y.val.unop + z.val.unop) = _
                rw [mul_add]
          _ = ∑ n ∈ S, (x n * y.val.unop + x n * z.val.unop) :=
                Finset.sum_subset hTS (fun n hnS hnT => by
                  have h0 : x n * (y + z).val.unop = 0 := hzeroS n hnS hnT
                  change x n * (y.val.unop + z.val.unop) = 0 at h0
                  rwa [mul_add] at h0)
          _ = ∑ n ∈ S, x n * y.val.unop + ∑ n ∈ S, x n * z.val.unop :=
                Finset.sum_add_distrib
          _ = ∑ n ∈ A, x n * y.val.unop + ∑ n ∈ B, x n * z.val.unop := by
                rw [Finset.sum_subset Finset.subset_union_left (fun n hnS hnA => hzeroYA n hnS hnA),
                  Finset.sum_subset Finset.subset_union_right (fun n hnS hnB => hzeroZB n hnS hnB)]
      map_smul' := by
        intro c z
        let A := (hfin z).toFinset
        let T := (hfin (c • z)).toFinset
        have hval : (c • z).val.unop = z.val.unop * c.unop := hsmul_unop c z.val
        apply MulOpposite.unop_injective
        simp only [unop_op, smul_eq_mul, MulOpposite.unop_mul, unop_op]
        have hTsub : supp (c • z).val.unop ⊆ supp z.val.unop := by
          intro n hn
          rw [hval] at hn
          intro hz0
          apply hn
          change x n * (z.val.unop * c.unop) = 0
          change x n * z.val.unop = 0 at hz0
          rw [← mul_assoc, hz0, zero_mul]
        have hTA : T ⊆ A := by
          intro n hnT
          exact (hfin z).mem_toFinset.mpr
            (hTsub ((hfin (c • z)).mem_toFinset.mp hnT))
        have hzeroTA : ∀ n ∈ A, n ∉ T → x n * (c • z).val.unop = 0 := by
          intro n _ hnT
          by_contra h
          exact hnT ((hfin (c • z)).mem_toFinset.mpr h)
        calc
          (∑ n ∈ T, x n * (c • z).val.unop)
              = ∑ n ∈ T, (x n * z.val.unop) * c.unop := by
                refine Finset.sum_congr rfl fun n _ => ?_
                rw [hval]
                rw [mul_assoc]
          _ = ∑ n ∈ A, (x n * z.val.unop) * c.unop :=
                Finset.sum_subset hTA (fun n hnA hnT => by
                  have h0 : x n * (c • z).val.unop = 0 := hzeroTA n hnA hnT
                  rw [hval] at h0
                  simpa only [mul_assoc] using h0)
          _ = (∑ n ∈ A, x n * z.val.unop) * c.unop :=
                (Finset.sum_mul _ _ _).symm }
  -- Range of `f` is the simple right ideal generated by `x 1`.
  let I1op : Ideal Rᵐᵒᵖ := Ideal.span ({op (x 1)} : Set Rᵐᵒᵖ)
  have hI1opAtom : IsAtom I1op := MinInjKasch.isAtom_op hmi hspanAtom₁
  have hterm_mem : ∀ (n : ℕ) (r : R), op (x n * r) ∈ I1op := by
    intro n r
    refine Ideal.mem_span_singleton'.mpr ⟨op (a n * r), ?_⟩
    rw [← ha n]
    simp only [MulOpposite.op_mul, mul_assoc]
  have hrange_le : LinearMap.range f ≤ I1op := by
    rintro _ ⟨z, rfl⟩
    change op (∑ n ∈ (hfin z).toFinset, x n * z.val.unop) ∈ I1op
    rw [Finset.op_sum]
    exact Submodule.sum_mem _ fun n _ => hterm_mem n z.val.unop
  have hεI : ∀ m : ℕ, op (ε m) ∈ I := by
    intro m
    change (supp (ε m)).Finite
    refine (Set.finite_singleton m).subset ?_
    intro n hn
    by_contra hnm
    have hnm' : n ≠ m := by simpa using hnm
    apply hn
    change x n * ε m = 0
    simp [hεx m n, hnm']
  have hsumε : ∀ m : ℕ, (∑ n ∈ (hfin ⟨op (ε m), hεI m⟩).toFinset, x n * ε m) = x 1 := by
    intro m
    have hmem : m ∈ (hfin ⟨op (ε m), hεI m⟩).toFinset := by
      apply (hfin ⟨op (ε m), hεI m⟩).mem_toFinset.mpr
      change x m * ε m ≠ 0
      rw [hεx m m]
      simpa using hx0 1
    have hsum : (∑ n ∈ (hfin ⟨op (ε m), hεI m⟩).toFinset, x n * ε m) = x m * ε m := by
      refine Finset.sum_eq_single m ?_ ?_
      · intro n _ hn
        simp [hεx m n, hn]
      · intro hnot
        exact absurd hmem hnot
    rw [hsum, hεx m m]
    simp
  have hx1_range : op (x 1) ∈ LinearMap.range f := by
    refine ⟨⟨op (ε 1), hεI 1⟩, ?_⟩
    change op (∑ n ∈ (hfin ⟨op (ε 1), hεI 1⟩).toFinset, x n * ε 1) = op (x 1)
    rw [hsumε 1]
  have hrange_eq : LinearMap.range f = I1op := by
    apply le_antisymm hrange_le
    change I1op ≤ LinearMap.range f
    rw [show I1op = Ideal.span ({op (x 1)} : Set Rᵐᵒᵖ) from rfl]
    exact (Ideal.span_singleton_le_iff_mem (LinearMap.range f)).mpr hx1_range
  have hrange_simple : IsSimpleModule Rᵐᵒᵖ (LinearMap.range f) := by
    rw [hrange_eq]
    exact isSimpleModule_iff_isAtom.mpr hI1opAtom
  -- Extend `f` by right simple-injectivity: left multiplication by `y`.
  have hR' : P_107.left Rᵐᵒᵖ := hR
  obtain ⟨c0, hc0⟩ := (P_107_left_iff Rᵐᵒᵖ).mp hR' I f hrange_simple
  let y : R := c0.unop
  have hc0op : c0 = op y := by simp [y]
  have hf_eval : ∀ (r : R) (hr : op r ∈ I), f ⟨op r, hr⟩ = op (y * r) := by
    intro r hr
    have h := hc0 (op r) hr
    rw [hc0op] at h
    simpa only [← MulOpposite.op_mul] using h
  have hsumε_op : ∀ m : ℕ, f ⟨op (ε m), hεI m⟩ = op (x 1) := by
    intro m
    change op (∑ n ∈ (hfin ⟨op (ε m), hεI m⟩).toFinset, x n * (op (ε m)).unop)
        = op (x 1)
    simp only [unop_op]
    rw [hsumε m]
  have hyε : ∀ m : ℕ, y * ε m = x 1 := by
    intro m
    have h := hf_eval (ε m) (hεI m)
    rw [hsumε_op m] at h
    exact (MulOpposite.op_injective h).symm
  -- Left annihilator of `x 1`, and the submodule `M y`.
  have hrangeSpan₁ : Ideal.span ({x 1} : Set R) = LinearMap.range (φ 1) := by
    rcases (hRangeAtom 1).le_iff.mp
      (Submodule.span_le.mpr fun y hy => by
        rw [Set.mem_singleton_iff] at hy
        exact hy ▸ hxRange 1) with hbot | heq
    · have hmem : x 1 ∈ (⊥ : Ideal R) := by
        rw [← hbot]
        exact Ideal.mem_span_singleton_self (x 1)
      exact absurd (by simpa using hmem) (hx0 1)
    · exact heq
  let M : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R (x 1))
  have hMmem : ∀ r : R, r ∈ M ↔ r * x 1 = 0 := by
    intro r
    simp [M, LinearMap.toSpanSingleton_apply]
  have hMmax : M.IsMaximal := by
    let f0 := LinearMap.toSpanSingleton R R (x 1)
    have hrange : LinearMap.range f0 = LinearMap.range (φ 1) := by
      rw [show LinearMap.range f0 = Ideal.span ({x 1} : Set R) from
        (LinearMap.span_singleton_eq_range R R (x 1)).symm, hrangeSpan₁]
    have hsimple : IsSimpleModule R (LinearMap.range f0) := by
      rw [hrange]; exact hRangeSimple 1
    have hqsimple : IsSimpleModule R (R ⧸ M) := by
      change IsSimpleModule R (R ⧸ LinearMap.ker f0)
      exact IsSimpleModule.congr (LinearMap.quotKerEquivRange f0)
    exact Ideal.isMaximal_def.mpr (isSimpleModule_iff_isCoatom.mp hqsimple)
  let My : Submodule R R := Submodule.map (LinearMap.toSpanSingleton R R y) M
  have hy_not : y ∉ L ⊔ My := by
    intro hy
    obtain ⟨h, hhL, my, hmy, hyeq⟩ := Submodule.mem_sup.mp hy
    have hmy' : my ∈ Submodule.map (LinearMap.toSpanSingleton R R y) M := by
      simpa [My] using hmy
    obtain ⟨m, hmM, hmyeq⟩ := Submodule.mem_map.mp hmy'
    have hmyval : my = m * y := by
      rw [← hmyeq]
      simp [LinearMap.toSpanSingleton_apply]
    have hyeq' : y = h + m * y := by rw [← hmyval, hyeq]
    let eh : ι →₀ W := e ⟨h, hhL⟩
    let s : Finset ι := eh.support
    let pre : Finset ℕ := s.preimage ν hν.injOn
    let N : ℕ := pre.sup id + 1
    have hNnot : ν N ∉ s := by
      intro hmem
      have hNpre : N ∈ pre := Finset.mem_preimage.mpr hmem
      have hle : N ≤ pre.sup id := Finset.le_sup (f := id) hNpre
      omega
    have hevalN : eh (ν N) = 0 := by
      simpa only [eh, s] using Finsupp.notMem_support_iff.mp hNnot
    have hhε : h * ε N = 0 := by
      rw [hε N h hhL]
      change φ 1 (eh (ν N)) = 0
      rw [hevalN, map_zero]
    have hyεN : y * ε N = x 1 := hyε N
    have hmy : m * (y * ε N) = 0 := by
      rw [hyεN]
      exact (hMmem m).mp hmM
    have hzero : y * ε N = 0 := by
      calc
        y * ε N = (h + m * y) * ε N := congrArg (fun t => t * ε N) hyeq'
        _ = h * ε N + (m * y) * ε N := by rw [add_mul]
        _ = 0 + m * (y * ε N) := by rw [hhε, mul_assoc]
        _ = 0 := by rw [hmy, add_zero]
    rw [hyεN] at hzero
    exact hx0 1 hzero
  have hsp : (L ⊔ My : Submodule R R) = L ⊔ My := rfl
  have hmemM_of_mul_mem : ∀ c : R, c * y ∈ L ⊔ My → c ∈ M := by
    intro c hc
    by_contra hcM
    obtain ⟨t, i, hiM, hti⟩ := hMmax.exists_inv hcM
    have hiy : i * y ∈ L ⊔ My := by
      refine Submodule.mem_sup_right ?_
      have hmemmap : i * y ∈ Submodule.map (LinearMap.toSpanSingleton R R y) M := by
        refine Submodule.mem_map.mpr ⟨i, hiM, ?_⟩
        simp [LinearMap.toSpanSingleton_apply]
      simpa [My] using hmemmap
    have hty : t * (c * y) ∈ L ⊔ My := by
      have hsm := (L ⊔ My : Submodule R R).smul_mem t hc
      simpa [smul_eq_mul] using hsm
    have hy1 : y = i * y + t * (c * y) := by
      calc
        y = (1 : R) * y := by rw [one_mul]
        _ = (t * c + i) * y := by rw [hti]
        _ = t * (c * y) + i * y := by rw [add_mul, mul_assoc]
        _ = i * y + t * (c * y) := by rw [add_comm]
    exact hy_not (hy1 ▸ add_mem hiy hty)
  have hann_y : ∀ c : R, c • y = 0 → c • x 1 = 0 := by
    intro c hc
    have hcy : c * y = 0 := by simpa [smul_eq_mul] using hc
    have hcM : c ∈ M := hmemM_of_mul_mem c (by rw [hcy]; exact Submodule.zero_mem _)
    have hcx : c * x 1 = 0 := (hMmem c).mp hcM
    simpa [smul_eq_mul] using hcx
  let f0 : R →ₗ.[R] R := ⟨L, 0⟩
  let f1 : R →ₗ.[R] R := LinearPMap.mkSpanSingleton' y (x 1) hann_y
  have H_agree : ∀ (x0 : f0.domain) (z0 : f1.domain), (x0 : R) = z0 → f0 x0 = f1 z0 := by
    intro x0 z0 hxz
    change (0 : R) = f1 z0
    symm
    have hz0span : (z0 : R) ∈ Ideal.span ({y} : Set R) := z0.property
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hz0span
    have hcyL : c * y ∈ L := by
      have hz0L : (z0 : R) ∈ L := by
        have := x0.property
        simpa [hxz] using this
      simpa [hc] using hz0L
    have hcM : c ∈ M := hmemM_of_mul_mem c (Submodule.mem_sup_left hcyL)
    have hz0eq : (z0 : R) = c • y := by
      rw [smul_eq_mul]
      exact hc.symm
    have hmemf1 : c • y ∈ f1.domain := by
      change c • y ∈ Ideal.span ({y} : Set R)
      exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    have hz0sub : z0 = ⟨c • y, hmemf1⟩ := Subtype.ext hz0eq
    rw [hz0sub]
    change LinearPMap.mkSpanSingleton' y (x 1) hann_y ⟨c • y, hmemf1⟩ = 0
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp [smul_eq_mul, (hMmem c).mp hcM]
  let gpm : R →ₗ.[R] R := f0.sup f1 H_agree
  have hy_dom : y ∈ gpm.domain := by
    change y ∈ L ⊔ f1.domain
    refine Submodule.mem_sup_right ?_
    change y ∈ Ideal.span ({y} : Set R)
    exact Ideal.mem_span_singleton_self y
  have hg_L : ∀ h (hh : h ∈ L), gpm ⟨h, by
      change h ∈ L ⊔ f1.domain; exact Submodule.mem_sup_left hh⟩ = 0 := by
    intro h hh
    let e0 : f0.domain := ⟨h, hh⟩
    let e : (f0.sup f1 H_agree).domain := ⟨h, by
      change h ∈ L ⊔ f1.domain
      exact Submodule.mem_sup_left hh⟩
    have hsup := LinearPMap.sup_apply H_agree
      (f := f0) (g := f1) e0 (0 : f1.domain) e (by
        change (e0 : R) + (0 : R) = (e : R)
        simp [e0, e])
    change (f0.sup f1 H_agree) e = 0
    rw [hsup]
    change (0 : R) + f1 0 = 0
    simp
  have hg_y : gpm ⟨y, hy_dom⟩ = x 1 := by
    let z1 : f1.domain := ⟨y, by
      change y ∈ Ideal.span ({y} : Set R)
      exact Ideal.mem_span_singleton_self y⟩
    let e : (f0.sup f1 H_agree).domain := ⟨y, by
      change y ∈ L ⊔ f1.domain
      exact Submodule.mem_sup_right (by
        change y ∈ Ideal.span ({y} : Set R)
        exact Ideal.mem_span_singleton_self y)⟩
    have hsup := LinearPMap.sup_apply H_agree
      (f := f0) (g := f1) (0 : f0.domain) z1 e
      (by
        change (0 : R) + (z1 : R) = (e : R)
        simp [z1, e])
    change (f0.sup f1 H_agree) e = x 1
    rw [hsup]
    change (0 : R) + f1 z1 = x 1
    have hf1z1 : f1 z1 = x 1 := by
      change (LinearPMap.mkSpanSingleton' y (x 1) hann_y) z1 = x 1
      have h := mkSpanSingleton'_apply_mul y (x 1) hann_y (1 : R)
      simpa only [z1, one_smul] using h
    rw [hf1z1]
    simp
  have hg_range_le : LinearMap.range gpm.toFun ≤ LinearMap.range (φ 1) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨h, hhL, z2, hz2, hsum⟩ := Submodule.mem_sup.mp (show (z : R) ∈ L ⊔ f1.domain from z.property)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (show (z2 : R) ∈ Ideal.span ({y} : Set R) from hz2)
    have hgz : gpm z = gpm.toFun z := rfl
    have hsup := LinearPMap.sup_apply H_agree
      (f := f0) (g := f1) ⟨h, hhL⟩ ⟨z2, hz2⟩ z hsum
    have hz2eqval : z2 = c * y := hc.symm
    have hval : gpm.toFun z = c * x 1 := by
      have hstep : gpm.toFun z = (f0.sup f1 H_agree) z := rfl
      rw [hstep, hsup]
      change (0 : R) + f1 ⟨z2, hz2⟩ = c * x 1
      have hmem : c • y ∈ f1.domain :=
        Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
      have hsub : (⟨z2, hz2⟩ : f1.domain) = ⟨c • y, hmem⟩ :=
        Subtype.ext (by change z2 = c • y; rw [hz2eqval, smul_eq_mul])
      have h1 : f1 ⟨z2, hz2⟩ = f1 ⟨c • y, hmem⟩ :=
        congrArg (fun x : f1.domain => f1 x) hsub
      rw [h1]
      change (0 : R) + (LinearPMap.mkSpanSingleton' y (x 1) hann_y) ⟨c • y, hmem⟩ = c * x 1
      rw [LinearPMap.mkSpanSingleton'_apply]
      simp [smul_eq_mul]
    rw [hval]
    exact ⟨c • w, by rw [map_smul, smul_eq_mul, hφw 1]⟩
  have hx1_mem_g : x 1 ∈ LinearMap.range gpm.toFun := by
    refine ⟨⟨y, hy_dom⟩, ?_⟩
    simpa using hg_y
  have hrange_g_eq : LinearMap.range gpm.toFun = LinearMap.range (φ 1) := by
    apply le_antisymm hg_range_le
    have hle : LinearMap.range gpm.toFun ≤ LinearMap.range (φ 1) := hg_range_le
    rcases (hRangeAtom 1).le_iff.mp hle with hbot | heq
    · have : x 1 ∈ (⊥ : Submodule R R) := by
        rw [← hbot]; exact hx1_mem_g
      exact absurd this (by simpa using hx0 1)
    · exact heq.ge
  have hrange_g_simple : IsSimpleModule R (LinearMap.range gpm.toFun) := by
    rw [hrange_g_eq]
    exact hRangeSimple 1
  obtain ⟨c, hc⟩ := (P_107_left_iff R).mp hL gpm.domain gpm.toFun hrange_g_simple
  have hLc : ∀ z (hz : z ∈ L), z * c = 0 := by
    intro z hz
    have hzdom : z ∈ gpm.domain := by
      change z ∈ L ⊔ f1.domain
      exact Submodule.mem_sup_left hz
    have h := hc z hzdom
    rw [← h]
    change gpm.toFun ⟨z, hzdom⟩ = 0
    exact hg_L z hz
  have hyc : y * c = x 1 := by
    have h := hc y hy_dom
    rw [← h]
    exact hg_y
  have hxc : ∀ n, x n * c = 0 := fun n => hLc (x n) (hxL n)
  have hcop : op c ∈ I := by
    change (supp (op c).unop).Finite
    simp only [unop_op]
    have hempty : supp c = ∅ := by
      ext n
      simp [supp, Function.mem_support, hxc n]
    rw [hempty]
    exact Set.finite_empty
  have hf_c_zero : f ⟨op c, hcop⟩ = 0 := by
    change op (∑ n ∈ (hfin ⟨op c, hcop⟩).toFinset, x n * (op c).unop) = 0
    simp only [unop_op]
    have hsum0 : (∑ n ∈ (hfin ⟨op c, hcop⟩).toFinset, x n * c) = 0 :=
      Finset.sum_eq_zero fun n _ => hxc n
    rw [hsum0, op_zero]
  have hf_c_y : f ⟨op c, hcop⟩ = op (x 1) := by
    rw [hf_eval c hcop, hyc]
  rw [hf_c_zero] at hf_c_y
  have hopx1 : op (x 1) = (0 : Rᵐᵒᵖ) := hf_c_y.symm
  exact hx0 1 (MulOpposite.op_injective (by simpa using hopx1))

end BilateralSI
end DartLean
