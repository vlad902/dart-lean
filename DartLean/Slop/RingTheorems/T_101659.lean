module

public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Injectivity.MininjectiveHelpers
public import DartLean.Slop.Injectivity.FIHullUGP
public import DartLean.Slop.Injectivity.FIIndependentIdeals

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
  have hfg := FIInjective.fg_of_isSimpleModule (isSimpleModule_iff_isAtom.mpr h0)
  apply FIInjective.no_independent_isomorphic_ideals hFI I hind h0.ne_bot hfg e
  intro x hx hx0 D g hgr
  have hatom := MinInjKasch.isAtom_op (MinInjKasch.P_179_left_of_P_95 (T_160 hFI))
    (MinInjHelpers.isAtom_span_of_mem h0 hx hx0)
  exact hSI D g (isSimpleModule_iff_isAtom.mpr (hgr.symm ▸ hatom))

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
