module

public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.Socle.TopSimpleSocleHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100854` — subdirectly irreducible ∧ Kasch (left) ⟹ top simple

**Proof.**  Let `H ≠ 0` be the monolith of `R` (`P_178`).
1. For a minimal left ideal `L`, the `L`-isotypic component `C_L` of `_RR` is stable under every
   left-linear endomorphism of `R`, in particular under right multiplications, so it is a nonzero
   two-sided ideal and `H ⊆ C_L`.
2. `C_L` is semisimple, hence so is `H`; pick a simple left submodule `S ⊆ H`.  As `S ⊆ C_L`,
   `S ≅ L`.  So any two minimal left ideals are isomorphic (both are `≅ S`).
3. By left Kasch, `R ⧸ M ≅ R ⧸ M'` for any maximal left ideals `M`, `M'`.  A proper two-sided
   ideal `I` lies in some maximal `M`, so it kills `R ⧸ M`, hence `R ⧸ M'`, so `I ⊆ M'`.  Thus
   every proper two-sided ideal lies in `J(R)`, i.e. `R ⧸ J(R)` is simple.

By-product: a subdirectly irreducible left Kasch ring has a unique simple left module up to
isomorphism.  The stronger conclusion "semilocal" fails (DaRT `RING_56ᵒᵖ`).  Our own argument.
-/

namespace T100854

variable {R : Type u} [Ring R]

/-- The isotypic component of a simple left ideal is a two-sided ideal. -/
theorem isTwoSided_isotypicComponent (L : Submodule R R) [IsSimpleModule R L] :
    Ideal.IsTwoSided (isotypicComponent R R L : Ideal R) := by
  refine ⟨fun b ha => ?_⟩
  have := LinearMap.le_comap_isotypicComponent (R := R) (M := R) (N := R) L
    (LinearMap.toSpanSingleton R R b) ha
  simpa using this

/-- **In a subdirectly irreducible ring, all minimal left ideals are isomorphic.** -/
theorem nonempty_linearEquiv_of_P_178 (h178 : P_178 R) (L L' : Submodule R R)
    [IsSimpleModule R L] [IsSimpleModule R L'] : Nonempty (L ≃ₗ[R] L') := by
  obtain ⟨H, hH, hmin⟩ := h178
  -- the monolith lies in every isotypic component of a minimal left ideal
  have hle : ∀ (K : Submodule R R) [IsSimpleModule R K], H.asIdeal ≤ isotypicComponent R R K := by
    intro K _ x hx
    have := isTwoSided_isotypicComponent K
    have hne : Ideal.toTwoSided (isotypicComponent R R K : Ideal R) ≠ ⊥ := by
      intro h
      have h' := congrArg TwoSidedIdeal.asIdeal h
      rw [Ideal.asIdeal_toTwoSided, TwoSidedIdeal.bot_asIdeal] at h'
      exact (bot_lt_isotypicComponent (R := R) (M := R) K).ne' h'
    exact Ideal.mem_toTwoSided.mp (hmin _ hne (TwoSidedIdeal.mem_asIdeal.mp hx))
  -- `H` contains a simple left submodule `S`
  have : IsSemisimpleModule R H.asIdeal :=
    IsSemisimpleModule.of_injective _ (Submodule.inclusion_injective (hle L))
  have hHne : H.asIdeal ≠ ⊥ := by
    intro h; apply hH
    ext x
    rw [← TwoSidedIdeal.mem_asIdeal, h, ← TwoSidedIdeal.bot_asIdeal, TwoSidedIdeal.mem_asIdeal]
  obtain ⟨S, hS, _⟩ := (IsSemisimpleModule.eq_bot_or_exists_simple_le H.asIdeal).resolve_left hHne
  obtain ⟨e⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent R R L) S (hS.trans (hle L))
  obtain ⟨e'⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent R R L') S (hS.trans (hle L'))
  exact ⟨e.symm.trans e'⟩

/-- **Subdirectly irreducible ∧ left Kasch: any two simple quotients `R ⧸ M` are isomorphic.** -/
theorem nonempty_quotient_equiv (h178 : P_178 R) (h81 : P_81.left R) {M M' : Ideal R}
    (hM : M.IsMaximal) (hM' : M'.IsMaximal) : Nonempty ((R ⧸ M) ≃ₗ[R] (R ⧸ M')) := by
  have hs : IsSimpleModule R (R ⧸ M) := isSimpleModule_iff_isCoatom.mpr hM.out
  have hs' : IsSimpleModule R (R ⧸ M') := isSimpleModule_iff_isCoatom.mpr hM'.out
  obtain ⟨L, hL, ⟨φ⟩⟩ := h81 (R ⧸ M) hs
  obtain ⟨L', hL', ⟨φ'⟩⟩ := h81 (R ⧸ M') hs'
  obtain ⟨e⟩ := nonempty_linearEquiv_of_P_178 h178 L L'
  exact ⟨(φ.trans e).trans φ'.symm⟩

/-- **Subdirectly irreducible ∧ left Kasch ⟹ every proper two-sided ideal lies in `J(R)`.** -/
theorem le_jacobson (h178 : P_178 R) (h81 : P_81.left R) (I : Ideal R) [I.IsTwoSided]
    (hI : I ≠ ⊤) : I ≤ Ring.jacobson R := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  intro x hx
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro M' hM'
  obtain ⟨e⟩ := nonempty_quotient_equiv h178 h81 hM hM'
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective M (e.symm (Submodule.Quotient.mk 1))
  have hxs : x • (Submodule.Quotient.mk s : R ⧸ M) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact hIM (Ideal.mul_mem_right _ _ hx)
  have : (Submodule.Quotient.mk x : R ⧸ M') = 0 := by
    have h1 : (Submodule.Quotient.mk x : R ⧸ M') = x • Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [h1, ← e.apply_symm_apply (Submodule.Quotient.mk 1), ← map_smul, ← hs, hxs, map_zero]
  exact (Submodule.Quotient.mk_eq_zero M').mp this

end T100854

open T100854

variable {R : Type u} [Ring R]

/-- **T_100854** (`T_100854/LOG.yaml`, `0:178 ∧ 2:81 ⟹ 0:29`): *subdirectly irreducible ∧ left Kasch
⟹ top simple.* -/
@[dart_ring_theorem]
theorem T_100854 : P_178 R ∧ P_81.left R → P_29 R := by
  rintro ⟨h178, h81⟩
  have : Nontrivial R := by
    obtain ⟨H, hH, -⟩ := h178
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    apply hH
    ext x
    rw [Subsingleton.elim x 0]
    simp only [zero_mem]
  exact TopSimpleSocle.P_29_of_forall_le_jacobson (Ring.jacobson_lt_top R).ne
    fun I _ hI => le_jacobson h178 h81 I hI

/-- The mirror of `T_100854`: *subdirectly irreducible ∧ right Kasch ⟹ top simple.* -/
theorem T_100854_right : P_178 R ∧ P_81.right R → P_29 R := fun ⟨h178, h81⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_29).mpr
    (T_100854 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_178).mp h178, h81⟩)

end DartLean
