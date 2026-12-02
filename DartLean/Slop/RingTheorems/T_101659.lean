module

public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Injectivity.MininjectiveHelpers
public import DartLean.Slop.Injectivity.FIHullUGP

@[expose] public section

namespace DartLean

/-! # FI-injectivity, opposite-side simple-injectivity and essential socle give UGP

A proper split self-embedding of the injective hull would produce independent
copies of a minimal ideal. FI-injectivity extends the coordinate projections and
the map summing the identifications of the copies. An opposite-side simple-image
extension then contradicts the defining relations of the projections. No
published source for this rule is known. The directly finite hull
also proves stable finiteness, strengthening the UGP conclusion. -/

namespace FISimpleHull

open QuasiContIC MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem no_repeated_simple (hFI : P_108.left R) (hSI : P_107.right R)
    (I : ℕ → Ideal R) (hind : iSupIndep I) (h0 : IsAtom (I 0))
    (e : ∀ n, I n ≃ₗ[R] I 0) : False := by
  classical
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0.ne_bot
  let L : Ideal R := ⨆ n, I n
  let sum := DFinsupp.lsum ℕ fun n => (I n).subtype
  let φ : (Π₀ n, I n) ≃ₗ[R] L :=
    (LinearEquiv.ofInjective sum hind.dfinsupp_lsum_injective).trans
      (LinearEquiv.ofEq _ _ (Submodule.iSup_eq_range_dfinsupp_lsum I).symm)
  have hφ (n : ℕ) (y : I n) :
      φ.symm ⟨y, Submodule.mem_iSup_of_mem n y.property⟩ = DFinsupp.single n y := by
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    change (y : R) = sum (DFinsupp.single n y)
    simp [sum]
  have hfg (n : ℕ) : (I n).FG := by
    let : IsSimpleModule R (I 0) := isSimpleModule_iff_isAtom.mpr h0
    exact FIInjective.fg_of_isSimpleModule (IsSimpleModule.congr (e n))
  have hex (n : ℕ) : ∃ c : R, (∀ y ∈ I n, y * c = y) ∧
      ∀ m ≠ n, ∀ y ∈ I m, y * c = 0 := by
    obtain ⟨c, hc, hcn⟩ := FIInjective.exists_mul_of_disjoint hFI (hind n).symm (hfg n)
    exact ⟨c, hcn, fun m hm y hy => hc _ (Submodule.mem_iSup_of_mem m
      (Submodule.mem_iSup_of_mem hm hy))⟩
  choose c hc hcz using hex
  let K : Ideal R := ⨅ n, LinearMap.ker (LinearMap.mulRight R (c n))
  have hK (y : R) : y ∈ K ↔ ∀ n, y * c n = 0 := by simp [K]
  have hKL : Disjoint K L := by
    rw [Submodule.disjoint_def]
    intro y hyK hyL
    let p : Π₀ n, I n := φ.symm ⟨y, hyL⟩
    have hsum : sum p = y := congrArg Subtype.val (φ.apply_symm_apply ⟨y, hyL⟩)
    have hcoord (n : ℕ) : sum p * c n = p n := by
      have hh : (LinearMap.mulRight R (c n)) ∘ₗ sum =
          (I n).subtype ∘ₗ DFinsupp.lapply n := by
        apply DFinsupp.lhom_ext
        intro m z
        change sum (DFinsupp.single m z) * c n = (DFinsupp.single (β := fun j => I j) m z n : I n)
        rw [DFinsupp.lsum_single]
        by_cases he : m = n
        · subst m
          simpa using hc n z z.property
        · rw [DFinsupp.single_eq_of_ne (Ne.symm he)]
          exact hcz n m he z z.property
      exact LinearMap.congr_fun hh p
    have hp : p = 0 := by
      ext n
      change (p n : R) = 0
      rw [← hcoord, hsum]
      exact (hK y).mp hyK n
    rw [← hsum, hp, map_zero]
  let F : L →ₗ[R] I 0 :=
    (DFinsupp.lsum ℕ fun n => (e n).toLinearMap) ∘ₗ φ.symm.toLinearMap
  have hF (n : ℕ) (y : I n) :
      F ⟨y, Submodule.mem_iSup_of_mem n y.property⟩ = e n y := by
    change DFinsupp.lsum ℕ (fun n => (e n).toLinearMap)
      (φ.symm ⟨y, _⟩) = e n y
    rw [hφ, DFinsupp.lsum_single]
    rfl
  -- A partial linear map on the disjoint sum kills the common kernel and folds the copies.
  let f0 : R →ₗ.[R] R := ⟨K, 0⟩
  let f1 : R →ₗ.[R] R := ⟨L, (I 0).subtype ∘ₗ F⟩
  have H (k : f0.domain) (l : f1.domain) (hkl : (k : R) = l) : f0 k = f1 l := by
    have hzero := Submodule.disjoint_def.mp hKL k k.property (hkl ▸ l.property)
    have hl : l = 0 := Subtype.ext (hkl.symm.trans hzero)
    rw [hl]
    change 0 = ((I 0).subtype ∘ₗ F) 0
    rw [map_zero]
  let f := f0.sup f1 H
  have hf (k l : R) (hk : k ∈ K) (hl : l ∈ L) :
      f ⟨k + l, Submodule.add_mem _ (Submodule.mem_sup_left hk)
        (Submodule.mem_sup_right hl)⟩ = F ⟨l, hl⟩ := by
    calc
      _ = f0 ⟨k, hk⟩ + f1 ⟨l, hl⟩ := LinearPMap.sup_apply H ⟨k, hk⟩ ⟨l, hl⟩ _ rfl
      _ = _ := zero_add _
  have hfold (n : ℕ) (y : I n) :
      f ⟨y, Submodule.mem_sup_right (Submodule.mem_iSup_of_mem n y.property)⟩ = e n y := by
    simpa only [zero_add, hF] using hf 0 y K.zero_mem
      (Submodule.mem_iSup_of_mem n y.property)
  have hfr : LinearMap.range f.toFun = I 0 := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.mp hy
      rw [LinearPMap.toFun_eq_coe, hf k l hk hl]
      exact (F ⟨l, hl⟩).property
    · intro y hy
      let z := (e 0).symm ⟨y, hy⟩
      exact ⟨⟨z, Submodule.mem_sup_right (Submodule.mem_iSup_of_mem 0 z.property)⟩,
        by rw [LinearPMap.toFun_eq_coe, hfold, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨p, hp⟩ := (FIInjective.extends_iff_exists_mul _).mp
    (hFI _ f.toFun (hfr.symm ▸ hfg 0))
  have hpK (y : R) (hy : y ∈ K) : y * p = 0 := by
    rw [← hp y (Submodule.mem_sup_left hy), LinearPMap.toFun_eq_coe]
    have hh : (⟨(0 : R), L.zero_mem⟩ : L) = 0 := rfl
    simpa only [add_zero, hh, map_zero, ZeroMemClass.coe_zero] using hf y 0 hy L.zero_mem
  let y (n : ℕ) : I n := (e n).symm ⟨x, hx⟩
  have hyp (n : ℕ) : (y n : R) * p = x := by
    rw [← hp _ (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem n (y n).property)),
      LinearPMap.toFun_eq_coe, hfold]
    exact congrArg Subtype.val ((e n).apply_symm_apply ⟨x, hx⟩)
  let J : Ideal Rᵐᵒᵖ := ⨆ n, Ideal.span {op (c n)}
  have hJ (z : Rᵐᵒᵖ) (hz : z ∈ J) : ∃ N : ℕ, ∀ n ≥ N, (y n : R) * z.unop = 0 := by
    refine Submodule.iSup_induction (motive := fun z : Rᵐᵒᵖ =>
      ∃ N : ℕ, ∀ n ≥ N, (y n : R) * z.unop = 0) _ hz ?_ ?_ ?_
    · intro i z hz
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      exact ⟨i + 1, fun n hn => by
        change (y n : R) * (c i * r.unop) = 0
        rw [← mul_assoc, hcz i n (by omega) _ (y n).property, zero_mul]⟩
    · exact ⟨0, by simp⟩
    · intro z z' hz hz'
      obtain ⟨N, hN⟩ := hz
      obtain ⟨N', hN'⟩ := hz'
      exact ⟨max N N', fun n hn => by
        rw [unop_add, mul_add, hN n (le_trans (le_max_left _ _) hn),
          hN' n (le_trans (le_max_right _ _) hn), add_zero]⟩
  have hpJ (t : Rᵐᵒᵖ) (ht : t * op p ∈ J) : t * op x = 0 := by
    obtain ⟨N, hN⟩ := hJ _ ht
    apply unop_injective
    change x * t.unop = 0
    simpa only [unop_mul, unop_op, ← mul_assoc, hyp] using hN N le_rfl
  let π := (LinearMap.mulRight Rᵐᵒᵖ (op p)) ∘ₗ LinearMap.fst Rᵐᵒᵖ Rᵐᵒᵖ J +
    J.subtype ∘ₗ LinearMap.snd Rᵐᵒᵖ Rᵐᵒᵖ J
  let ψ := (LinearMap.mulRight Rᵐᵒᵖ (op x)) ∘ₗ LinearMap.fst Rᵐᵒᵖ Rᵐᵒᵖ J
  have hπ (z : Rᵐᵒᵖ × J) : π z = z.1 * op p + z.2 := rfl
  have hψ (z : Rᵐᵒᵖ × J) : ψ z = z.1 * op x := rfl
  have hker : LinearMap.ker π ≤ LinearMap.ker ψ := by
    intro z hz
    rw [LinearMap.mem_ker, hπ] at hz
    rw [LinearMap.mem_ker, hψ]
    apply hpJ
    rw [eq_neg_of_add_eq_zero_left hz]
    exact J.neg_mem z.2.property
  let g : LinearMap.range π →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    (LinearMap.ker π).liftQ ψ hker ∘ₗ π.quotKerEquivRange.symm.toLinearMap
  have hg (z : Rᵐᵒᵖ × J) : g ⟨π z, LinearMap.mem_range_self π z⟩ = ψ z := by
    simp [g]
  have hgr : LinearMap.range g = Ideal.span {op x} := by
    rw [← range_mulRight]
    ext z
    constructor
    · rintro ⟨⟨_, ⟨t, rfl⟩⟩, rfl⟩
      exact ⟨t.1, (hg t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨π (t, 0), LinearMap.mem_range_self π (t, 0)⟩, hg (t, 0)⟩
  have hatom := MinInjKasch.isAtom_op (MinInjKasch.minInjective_of_P_95 (T_160 hFI))
    (MinInjHelpers.isAtom_span_of_mem h0 hx hx0)
  obtain ⟨q, hq⟩ := FIInjective.extends_iff_exists_mul g |>.mp
    (hSI _ g (isSimpleModule_iff_isAtom.mpr (hgr.symm ▸ hatom)))
  have hpq : q.unop * p = x := by
    have hh := (hq _ (LinearMap.mem_range_self π (1, 0))).symm.trans (hg (1, 0))
    simpa [hπ, hψ] using congrArg unop hh
  have hqK : q.unop ∈ K := (hK _).mpr fun n => by
    have hcn : op (c n) ∈ J := Submodule.mem_iSup_of_mem n (Ideal.mem_span_singleton_self _)
    have hh := (hq _ (LinearMap.mem_range_self π (0, ⟨op (c n), hcn⟩))).symm.trans
      (hg (0, ⟨op (c n), hcn⟩))
    simpa [hπ, hψ] using congrArg unop hh
  exact hx0 (hpq.symm.trans (hpK _ hqK))

private theorem modDF_hull (hFI : P_108.left R) (hSI : P_107.right R) (hs : P_101.left R)
    {E : Type u} [AddCommGroup E] [Module R E] {ι : R →ₗ[R] E}
    (hhull : IsInjectiveHull ι) : ModDF R E := by
  rintro S ⟨T, hST⟩ ⟨φ⟩
  by_contra hS
  have hT : T ≠ ⊥ := by
    rintro rfl
    exact hS (by simpa using hST.sup_eq_top)
  let γ : Module.End R E := S.subtype ∘ₗ φ.toLinearMap
  have hγ : Function.Injective γ := S.injective_subtype.comp φ.injective
  have hγn (n : ℕ) : Function.Injective (γ ^ n) := by
    rw [FunLike.coe_pow_eq_iterate]; exact hγ.iterate n
  let i := LinearMap.range ι
  have hι := hhull.injective_map
  have hess := hhull.essential_range
  have hpre : T.comap ι ≠ ⊥ := by
    obtain ⟨z, ⟨⟨r, rfl⟩, hr⟩, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess T hT)
    intro h
    have hr' : r ∈ T.comap ι := hr
    rw [h, Submodule.mem_bot] at hr'
    exact hz (by simp [hr'])
  obtain ⟨P, hP, hP'⟩ := SocleAtom.exists_isAtom_le_of_le_socle inf_le_left (hs _ hpre)
  let κ (n : ℕ) := (γ ^ n) ∘ₗ ι
  let F (n : ℕ) := Submodule.map (κ n) P
  let X (n : ℕ) := LinearMap.range (γ ^ n)
  have hF (n : ℕ) : F n ≤ T.map (γ ^ n) := by
    change Submodule.map ((γ ^ n) ∘ₗ ι) P ≤ _
    rw [Submodule.map_comp]
    exact Submodule.map_mono (Submodule.map_le_iff_le_comap.mpr (hP'.trans inf_le_right))
  have hrange : LinearMap.range γ = S := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  have hXsucc (n : ℕ) : X (n + 1) = S.map (γ ^ n) := by
    simp only [X]
    rw [pow_succ, Module.End.mul_eq_comp, LinearMap.range_comp, hrange]
  have hInd : iSupIndep F := by
    apply iSupIndep_of_chain F X (fun n => (hF n).trans LinearMap.map_le_range)
    · intro n
      simp only [X]
      rw [pow_succ, Module.End.mul_eq_comp]
      exact LinearMap.range_comp_le_range _ _
    · intro n
      apply Disjoint.mono_left (hF n)
      rw [hXsucc, disjoint_iff, ← Submodule.map_inf _ (hγn n), hST.symm.inf_eq_bot,
        Submodule.map_bot]
  let η (n : ℕ) := P.equivMapOfInjective (κ n) ((hγn n).comp hι)
  have hFA (n : ℕ) : IsAtom (F n) := by
    let : IsSimpleModule R P := isSimpleModule_iff_isAtom.mpr hP
    exact isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr (η n).symm)
  have hFi (n : ℕ) : F n ≤ i := by
    have hne := hess _ (hFA n).ne_bot
    rw [inf_comm] at hne
    exact (hFA n).le_iff.mp inf_le_left |>.resolve_left hne ▸ inf_le_right
  let I (n : ℕ) := Submodule.comap ι (F n)
  let ψ (n : ℕ) : I n ≃ₗ[R] F n :=
    (LinearEquiv.ofInjective (ι ∘ₗ (I n).subtype) (hι.comp (I n).injective_subtype)).trans
      (LinearEquiv.ofEq _ _ (by
        rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_eq, inf_eq_right.mpr (hFi n)]))
  exact no_repeated_simple hFI hSI I (iSupIndep_comap ι hι hInd)
    (by
      let : IsSimpleModule R (F 0) := isSimpleModule_iff_isAtom.mpr (hFA 0)
      exact isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr (ψ 0)))
    (fun n => (ψ n).trans ((η n).symm.trans ((η 0).trans (ψ 0).symm)))

theorem ugp_and_stablyFinite (hFI : P_108.left R) (hSI : P_107.right R) (hs : P_101.left R) :
    P_157.right R ∧ P_42 R := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  have hDF := modDF_hull hFI hSI hs hι
  exact ⟨FIHullUGP.ugp_of_modDF hι hDF hFI, InjectiveStablyFinite.isStablyFiniteRing_of_modDF hι hDF⟩

end FISimpleHull

variable {R : Type*} [Ring R]

/-- Right FI-injectivity, left simple-injectivity and essential right socle imply left UGP
and stable finiteness. -/
@[dart_ring_theorem]
theorem T_101659 : P_108.right R ∧ P_107.left R ∧ P_101.right R → P_157.left R ∧ P_42 R := by
  rintro ⟨hf, hi, hs⟩
  obtain ⟨hu, hd⟩ := FISimpleHull.ugp_and_stablyFinite hf (RingProperty.right_op_of_left R hi) hs
  exact ⟨(RingProperty.left_iff_right_op R).mpr hu, (P_42.symmetric_iff' R).mpr hd⟩

theorem T_101659_mirror :
    P_108.left R ∧ P_107.right R ∧ P_101.left R → P_157.right R ∧ P_42 R :=
  fun ⟨hf, hi, hs⟩ => FISimpleHull.ugp_and_stablyFinite hf hi hs

end DartLean
