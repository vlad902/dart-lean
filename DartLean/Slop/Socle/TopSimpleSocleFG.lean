module

public import DartLean.Slop.Socle.TopSimpleSocleHelpers

@[expose] public section

universe u

namespace DartLean

/-! # Top simple rings: one element outside `J(R)` acting finitely on the left socle

Let `R` be top simple (`R ⧸ J(R)` simple, `P_29`) and `S = Soc(_R R)` (a two-sided ideal).

* `TopSimpleSocleFG.socle_fg_of_map_mulRight_fg`: if some `a ∉ J(R)` has `S a` finitely
  generated as a left module, then `S` itself is finitely generated.  Indeed
  `1 = ∑ sᵢ a tᵢ` (`exists_sum_mul_mul_eq_one_of_P_29`), so
  `S = ∑ S sᵢ a tᵢ ⊆ ∑ (S a) tᵢ ⊆ S`, a finite sum of images of `S a` under right
  multiplications.  (This is the core of the "top simple socle dichotomy": the set of `a` with
  `S a` of finite length is a two-sided ideal, so meeting `R ∖ J(R)` forces finite length.)
* `TopSimpleSocleFG.exists_simple_compl`: a nonzero left socle splits as `S = W ⊕ N` (left
  ideals) with `W` a minimal left ideal.
-/

namespace TopSimpleSocleFG

variable {R : Type u} [Ring R]

/-- **Top simple socle dichotomy.**  In a top simple ring, if `S a` is finitely generated for
some `a ∉ J(R)` (`S` the left socle), then `S` is finitely generated. -/
theorem socle_fg_of_map_mulRight_fg (h29 : P_29 R) {a : R} (ha : a ∉ Ring.jacobson R)
    (hfg : (Submodule.map (LinearMap.mulRight R a) (Ring.socle R)).FG) : (Ring.socle R).FG := by
  obtain ⟨n, s, t, hst⟩ := exists_sum_mul_mul_eq_one_of_P_29 h29 ha
  set S := Ring.socle R
  set T : Submodule R R :=
    ⨆ i, Submodule.map (LinearMap.mulRight R (t i)) (Submodule.map (LinearMap.mulRight R a) S)
  have hT : T.FG := Submodule.fg_iSup _ fun i => hfg.map _
  suffices h : S = T by rw [h]; exact hT
  apply le_antisymm
  · intro x hx
    have hx' : x = ∑ i, (x * s i) * a * t i := by
      conv_lhs => rw [← mul_one x, ← hst, Finset.mul_sum]
      simp only [mul_assoc]
    rw [hx']
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Submodule.mem_iSup_of_mem i ?_
    exact ⟨x * s i * a, ⟨x * s i, Ideal.mul_mem_right _ _ hx, rfl⟩, rfl⟩
  · refine iSup_le fun i => ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hy)

/-- An element fixing some nonzero `w` under right multiplication (`w r = w`) is not in `J(R)`:
otherwise `1 - r` is a unit and `w (1 - r) = 0`. -/
theorem notMem_jacobson_of_mul_eq_self {w r : R} (hw : w ≠ 0) (hwr : w * r = w) :
    r ∉ Ring.jacobson R := by
  intro hr
  obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hr (-1)
  apply hw
  have h0 : w * (1 + -1 * r) = 0 := by rw [neg_one_mul, mul_add, mul_one, mul_neg, hwr, add_neg_cancel]
  rw [← hu] at h0
  simpa using congrArg (· * ((u⁻¹ : Rˣ) : R)) h0

/-- A nonzero left socle splits as `S = W ⊕ N` with `W` a minimal left ideal. -/
theorem exists_simple_compl (hS : Ring.socle R ≠ ⊥) :
    ∃ W N : Ideal R, IsSimpleModule R W ∧ W ≤ Ring.socle R ∧ N ≤ Ring.socle R ∧
      W ⊓ N = ⊥ ∧ W ⊔ N = Ring.socle R := by
  set S := Ring.socle R
  have hsemi : IsSemisimpleModule R S := TauCeti.isSemisimpleModule_socle
  have hnt : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  obtain ⟨W', hW'⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule R S)).resolve_left top_ne_bot
    |>.imp fun _ h => h.1
  obtain ⟨N', hc⟩ := exists_isCompl W'
  refine ⟨W'.map S.subtype, N'.map S.subtype, ?_, ?_, ?_, ?_, ?_⟩
  · have e := Submodule.equivMapOfInjective _ S.injective_subtype W'
    exact (isSimpleModule_iff_isAtom.mpr hW').congr e.symm
  · exact (LinearMap.map_le_range).trans S.range_subtype.le
  · exact (LinearMap.map_le_range).trans S.range_subtype.le
  · rw [← Submodule.map_inf _ S.injective_subtype, hc.inf_eq_bot, Submodule.map_bot]
  · rw [← Submodule.map_sup, hc.sup_eq_top, Submodule.map_top, S.range_subtype]

/-- A nonzero left socle carries a left-linear projection `f : S → R` onto a minimal left ideal:
`f` has simple range and fixes some nonzero `w ∈ S`. -/
theorem exists_proj (hS : Ring.socle R ≠ ⊥) :
    ∃ f : Ring.socle R →ₗ[R] R, IsSimpleModule R (LinearMap.range f) ∧
      ∃ w : Ring.socle R, (w : R) ≠ 0 ∧ f w = w := by
  set S := Ring.socle R
  have hsemi : IsSemisimpleModule R S := TauCeti.isSemisimpleModule_socle
  have hnt : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  obtain ⟨W', hW'⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule R S)).resolve_left top_ne_bot
    |>.imp fun _ h => h.1
  obtain ⟨N', hc⟩ := exists_isCompl W'
  set p := Submodule.projectionOnto W' N' hc
  set g : W' →ₗ[R] R := S.subtype ∘ₗ W'.subtype
  have hg : Function.Injective g := S.injective_subtype.comp W'.injective_subtype
  refine ⟨g ∘ₗ p, ?_, ?_⟩
  · rw [LinearMap.range_comp_of_range_eq_top g (Submodule.range_projectionOnto hc)]
    exact (isSimpleModule_iff_isAtom.mpr hW').congr (LinearEquiv.ofInjective g hg).symm
  · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'.1
    refine ⟨w, fun h => hw0 (Subtype.ext h), ?_⟩
    have := Submodule.projectionOnto_apply_left hc ⟨w, hw⟩
    simp only [g, p, LinearMap.comp_apply, Submodule.subtype_apply, this]

end TopSimpleSocleFG

end DartLean
