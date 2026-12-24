module

public import DartLean.Slop.Injectivity.RightSIHelpers
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.Injectivity.OsofskySmith
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_179.Def
public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Socle.LoewySeries
public import DartLean.Slop.Socle.SimpleLeftSocle
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch

@[expose] public section

universe u

namespace DartLean

open MulOpposite

variable {R : Type u} [Ring R]

/-! # `T_102458` — right simple-injective, simple left socle, nonzero right socle ⟹ left mininjective

A right simple-injective ring with simple left socle `T` and nonzero right socle
has a minimal right ideal `xR` with `Rx = T`; the same holds for every minimal left ideal, and
`T` is the right socle.  Lifting a projection `T = xR ⊕ M ↪ xR` gives `p ∈ R` with `px = x`
and `pT ⊆ xR`; any left-linear map `φ : T → R` satisfies `φ(T) ⊆ T`, so
`φ(x) = φ(px) = pφ(x) ∈ pT ⊆ xR`, hence `φ(x) = xr` and `φ` is right multiplication by `r`.
No published source is known; the proof is this project's own. -/

private def toRightIdeal {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] : Ideal Rᵐᵒᵖ where
  carrier := {y | y.unop ∈ I}
  add_mem' ha hb := I.add_mem ha hb
  zero_mem' := I.zero_mem
  smul_mem' c _ hy := by
    change _ * c.unop ∈ I
    exact I.mul_mem_right _ hy

@[simp] private theorem mem_toRightIdeal {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
    {y : Rᵐᵒᵖ} : y ∈ toRightIdeal I ↔ y.unop ∈ I := Iff.rfl

@[dart_ring_theorem]
theorem T_102458 : P_98.left R ∧ P_107.right R ∧ P_100.right R → P_179.left R := by
  rintro ⟨h98, h107, h100⟩
  have h179r : P_179.right R := MinInjKasch.P_179_left_of_P_107 (R := Rᵐᵒᵖ) h107
  rw [P_179_left_iff_elementwise]
  intro a ha b hb
  classical
  obtain ⟨S, hSatom⟩ := NonIBNSocle.exists_isAtom (R := Rᵐᵒᵖ) h100
  obtain ⟨y, hyS, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSatom.1
  let x : R := y.unop
  have hx0 : x ≠ 0 := fun h => hy0 (MulOpposite.unop_injective (by simpa [x] using h))
  have hSy : S = Ideal.span ({y} : Set Rᵐᵒᵖ) :=
    SimpleInjectiveRules.eq_span_of_isAtom hSatom hyS hy0
  let S' : Ideal Rᵐᵒᵖ := Ideal.span ({op x} : Set Rᵐᵒᵖ)
  have hS_eq : S = S' := by
    rw [hSy]
    have : y = op x := by simp [x]
    rw [this]
  have hS'atom : IsAtom S' := by rwa [← hS_eq]
  have hS'atom_opx : IsAtom (Ideal.span ({op x} : Set Rᵐᵒᵖ)) := by
    simpa [S'] using hS'atom
  have hRx_atom : IsAtom (Ideal.span ({x} : Set R)) :=
    MinInjKasch.isAtom_unop_of_isAtom h179r hS'atom_opx
  have hSocAtom : IsAtom (Ring.socle R) := isSimpleModule_iff_isAtom.mp h98
  have hRx_eq : Ideal.span ({x} : Set R) = Ring.socle R := by
    rcases hSocAtom.le_iff.mp (TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hRx_atom)) with h | h
    · exact absurd h hRx_atom.1
    · exact h
  have hRa_eq : Ideal.span ({a} : Set R) = Ring.socle R := by
    rcases hSocAtom.le_iff.mp (TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr ha)) with h | h
    · exact absurd h ha.1
    · exact h
  have hax : Ideal.span ({a} : Set R) = Ideal.span ({x} : Set R) := hRa_eq.trans hRx_eq.symm
  have hx_spanA : x ∈ Ideal.span ({a} : Set R) := by
    rw [hax]; exact Ideal.mem_span_singleton_self x
  have ha_spanX : a ∈ Ideal.span ({x} : Set R) := by
    rw [← hax]; exact Ideal.mem_span_singleton_self a
  let T : Ideal Rᵐᵒᵖ := toRightIdeal (Ring.socle R)
  have hS'T : S' ≤ T := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact (mem_toRightIdeal).mpr (by rw [← hRx_eq]; exact Ideal.mem_span_singleton_self x)
  have hTle : T ≤ Ring.socle Rᵐᵒᵖ := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0]; exact Submodule.zero_mem _
    have hzSoc : z.unop ∈ Ring.socle R := hz
    have hzSpan : z.unop ∈ Ideal.span ({x} : Set R) := by rwa [hRx_eq]
    obtain ⟨r, hrz⟩ := Ideal.mem_span_singleton'.mp hzSpan
    have hzExpr : z = op x * op r := by
      apply MulOpposite.unop_injective
      simp [hrz]
    let f : S' →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
      (LinearMap.mulRight Rᵐᵒᵖ (op r)).comp S'.subtype
    have hzRange : z ∈ LinearMap.range f := by
      refine ⟨⟨op x, Ideal.mem_span_singleton_self _⟩, ?_⟩
      change op x * op r = z
      exact hzExpr.symm
    have hS'simp : IsSimpleModule Rᵐᵒᵖ S' := isSimpleModule_iff_isAtom.mpr hS'atom
    have hRangeSimple : IsSimpleModule Rᵐᵒᵖ (LinearMap.range f) := by
      have hfz : f ⟨op x, Ideal.mem_span_singleton_self _⟩ ≠ 0 := by
        change op x * op r ≠ 0
        rw [← hzExpr]
        exact hz0
      let : IsSimpleModule Rᵐᵒᵖ S' := hS'simp
      rcases hS'simp.eq_bot_or_eq_top (LinearMap.ker f) with hker | hker
      · have hinj := LinearMap.ker_eq_bot.mp hker
        exact IsSimpleModule.congr (LinearEquiv.ofInjective f hinj).symm
      · exfalso
        have hf0 : f = 0 := LinearMap.ker_eq_top.mp hker
        exact hfz (by simp [hf0])
    exact TauCeti.le_socle hRangeSimple hzRange
  obtain ⟨D, hDT, hSD, hdisj⟩ := exists_compl_le_of_isSemisimpleModule
    (S := Ring.socle Rᵐᵒᵖ) (U := S') (V := T)
    (isSemisimpleModule_socle Rᵐᵒᵖ) hS'T hTle
  have hS'simp : IsSimpleModule Rᵐᵒᵖ S' := isSimpleModule_iff_isAtom.mpr hS'atom
  obtain ⟨c, hcD, hcS⟩ := FIInjective.exists_mul_of_disjoint_of_extends hdisj.symm
    (fun I f hf => h107 I f (by rw [hf]; exact hS'simp))
  have hcx : c.unop * x = x := by
    have hmem : op x ∈ S' := Ideal.mem_span_singleton_self _
    have h := hcS (op x) hmem
    have h' := congrArg MulOpposite.unop h
    simpa using h'
  have hTmap : ∀ t ∈ Ring.socle R, ∃ r : R, c.unop * t = x * r := by
    intro t ht
    have hzT : op t ∈ T := (mem_toRightIdeal).mpr (by simpa using ht)
    have hzS : op t * c ∈ S' := by
      have h := Submodule.mem_sup.mp (hSD ▸ hzT)
      obtain ⟨s, hsS, d, hdD, hsd⟩ := h
      have hval : op t * c = s := by
        rw [← hsd, add_mul, hcS s hsS, hcD d hdD, add_zero]
      rw [hval]; exact hsS
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hzS
    refine ⟨r.unop, ?_⟩
    have := congrArg MulOpposite.unop hr
    simpa using this.symm
  have hker : LinearMap.ker (LinearMap.mulRight R a) ≤
      LinearMap.ker (LinearMap.mulRight R b) := fun r hr => hb r (by simpa using hr)
  let φ : Ideal.span ({a} : Set R) →ₗ[R] R :=
    (LinearMap.ker (LinearMap.mulRight R a)).liftQ (LinearMap.mulRight R b) hker ∘ₗ
      ((LinearMap.mulRight R a).quotKerEquivRange.symm : _ →ₗ[R] _) ∘ₗ
      (LinearEquiv.ofEq _ _ (range_mulRight a).symm).toLinearMap
  have hφa : φ ⟨a, Ideal.mem_span_singleton_self a⟩ = b := by
    have hmem : LinearMap.mulRight R a 1 ∈ LinearMap.range (LinearMap.mulRight R a) := ⟨1, rfl⟩
    have he : (LinearEquiv.ofEq _ _ (range_mulRight a).symm)
        ⟨a, Ideal.mem_span_singleton_self a⟩
        = ⟨LinearMap.mulRight R a 1, hmem⟩ := Subtype.ext (by simp)
    simp only [φ, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, he,
      LinearMap.quotKerEquivRange_symm_apply_image]
    simp
  let yφ : R := φ ⟨x, hx_spanA⟩
  have hyφSoc : yφ ∈ Ring.socle R := by
    have hdom : IsSimpleModule R (Ideal.span ({a} : Set R)) := by
      rw [hRa_eq]; exact h98
    have hRangeLe : LinearMap.range φ ≤ Ring.socle R := by
      rcases hdom.eq_bot_or_eq_top (LinearMap.ker φ) with hker0 | hker0
      · have hinj := LinearMap.ker_eq_bot.mp hker0
        let : IsSimpleModule R (Ideal.span ({a} : Set R)) := hdom
        have hsimple : IsSimpleModule R (LinearMap.range φ) :=
          IsSimpleModule.congr (LinearEquiv.ofInjective φ hinj).symm
        exact TauCeti.le_socle hsimple
      · have hφ0 : φ = 0 := LinearMap.ker_eq_top.mp hker0
        intro z hz
        rw [hφ0, LinearMap.range_zero] at hz
        rw [Submodule.mem_bot] at hz
        rw [hz]; exact Submodule.zero_mem _
    exact hRangeLe ⟨⟨x, hx_spanA⟩, rfl⟩
  have hφp : yφ = c.unop * yφ := by
    have harg : (⟨c.unop * x, by rw [hcx]; exact hx_spanA⟩ : Ideal.span ({a} : Set R)) =
        c.unop • (⟨x, hx_spanA⟩ : Ideal.span ({a} : Set R)) := Subtype.ext rfl
    have h := congrArg φ harg
    rw [map_smul, smul_eq_mul] at h
    have hleft : φ ⟨c.unop * x, by rw [hcx]; exact hx_spanA⟩ = yφ :=
      congrArg φ (Subtype.ext hcx)
    rw [hleft] at h
    exact h
  obtain ⟨r, hr⟩ := hTmap yφ hyφSoc
  have hyφxR : yφ = x * r := hφp.trans hr
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp ha_spanX
  have hφlin : φ ⟨a, Ideal.mem_span_singleton_self a⟩ = s * yφ := by
    have hdom : (⟨a, Ideal.mem_span_singleton_self a⟩ : Ideal.span ({a} : Set R)) =
        s • (⟨x, hx_spanA⟩ : Ideal.span ({a} : Set R)) := Subtype.ext hs.symm
    rw [hdom, map_smul, smul_eq_mul]
  refine ⟨r, ?_⟩
  calc b = φ ⟨a, Ideal.mem_span_singleton_self a⟩ := hφa.symm
    _ = s * yφ := hφlin
    _ = s * (x * r) := by rw [hyφxR]
    _ = (s * x) * r := by rw [mul_assoc]
    _ = a * r := by rw [hs]

end DartLean
