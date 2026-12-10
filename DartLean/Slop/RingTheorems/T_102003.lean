module

public import DartLean.Slop.FPF.FPFBilateralDimension
public import DartLean.Slop.FPF.FPFN0Helpers
public import DartLean.Slop.RingTheorems.T_121
public import DartLean.Slop.RingTheorems.T_212

@[expose] public section

universe u

namespace DartLean

/-! # T_102003: left FPF left dual rings are left finitely cogenerated

For essentiality, left duality ensures any nonzero two-sided ideal meets the left socle.
The FPF trace embeds the regular module into a finite power of a cyclic module with
essential socle.

For finite generation, two disjoint nonzero two-sided ideals have comaximal right
annihilators by the FPF trace. Choosing a left primitive ideal above each annihilator
therefore bounds the size of any disjoint family by the number of left primitive
ideals, which is finite by left FPF and left Kasch. Apply the finitely generated
socle theorem and then the essential, finitely generated socle criterion.
-/

namespace FPFDual

variable {R : Type u} [Ring R]

/-- Every nonzero principal left ideal has a simple image in the regular module,
obtained by applying left duality to a maximal proper submodule. -/
private theorem exists_mul_mem_socle (hd : P_91.left R) {x : R} (hx : x ≠ 0) :
    ∃ c : R, x * c ≠ 0 ∧ x * c ∈ Ring.socle R := by
  let I : Ideal R := Submodule.span R {x}
  let a : I := ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩
  have ha : a ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hspan : Submodule.span R {a} = ⊤ := by
    refine eq_top_iff.mpr fun b _ => Submodule.mem_span_singleton.mpr ?_
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp b.property
    exact ⟨r, Subtype.ext hr⟩
  let : Nontrivial I := ⟨⟨a, 0, ha⟩⟩
  obtain ⟨L, hL, -⟩ := (show ∃ L : Submodule R I, IsCoatom L ∧ ⊥ ≤ L from
    (eq_top_or_exists_le_coatom (⊥ : Submodule R I)).resolve_left bot_ne_top)
  let H : Ideal R := L.map I.subtype
  have hxH : x ∉ H := by
    rintro ⟨b, hb, hbx⟩
    have hab : b = a := Subtype.ext hbx
    have haL : a ∈ L := hab ▸ hb
    exact hL.1 (top_le_iff.mp (hspan ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haL)))
  have hc : ∃ c : R, (∀ b ∈ H, b * c = 0) ∧ x * c ≠ 0 := by
    by_contra! h
    apply hxH
    change x ∈ (H : Set R)
    rw [← hd H]
    exact h
  obtain ⟨c, hcH, hxc⟩ := hc
  let f : I →ₗ[R] R := (LinearMap.toSpanSingleton R R c) ∘ₗ I.subtype
  have hle : L ≤ LinearMap.ker f := by
    intro b hb
    exact hcH b ⟨b, hb, rfl⟩
  have hproper : LinearMap.ker f ≠ ⊤ := fun heq =>
    hxc (LinearMap.mem_ker.mp (heq ▸ Submodule.mem_top (x := a)))
  have hker : LinearMap.ker f = L :=
    (hle.lt_or_eq.resolve_left fun h => hproper (hL.2 _ h)).symm
  have hsimple : IsSimpleModule R (LinearMap.range f) := f.quotKerEquivRange.isSimpleModule_iff.mp
    (isSimpleModule_iff_isCoatom.mpr (hker.symm ▸ hL))
  exact ⟨c, hxc, le_socle_of_isSemisimpleModule (LinearMap.range f) ⟨a, rfl⟩⟩

private theorem essential_socle (hf : P_79.left R) (hd : P_91.left R) :
    P_101.left R := by
  obtain ⟨K, n, s, hs, -, hess⟩ := FPFN0.exists_embedding hf (Ring.socle R) (by
    intro K hdisj a ha
    by_contra hne
    obtain ⟨c, hc, hcs⟩ := exists_mul_mem_socle hd hne
    exact hc (hdisj.le_bot ⟨hcs, ha c⟩))
  let : IsSemisimpleModule R (LinearMap.range (K.mkQ ∘ₗ (Ring.socle R).subtype)) :=
    IsSemisimpleModule.range _
  exact FPFN0.isEssential_socle_of_embedding hess s hs

private theorem finite_socle (hf : P_79.left R) (hk : P_81.left R) : (Ring.socle R).FG :=
  FPFSocle.fg_socle hf fun _ hI =>
    FPFBilateralDimension.not_indep_of_finite_primSet hf hk
      (fun i => (hI i).2.1) (fun i => (hI i).2.2.1)

end FPFDual

@[dart_ring_theorem]
theorem T_102003 {R : Type u} [Ring R] : P_79.left R ∧ P_91.left R → P_103.left R :=
  fun ⟨hf, hd⟩ => T_212.mpr ⟨FPFDual.essential_socle hf hd, FPFDual.finite_socle hf (T_121 hd)⟩

end DartLean
