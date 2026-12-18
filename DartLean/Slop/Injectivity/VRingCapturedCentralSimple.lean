module

public import DartLean.Slop.PI.PIRegularSelfInjective

@[expose] public section

/-! # Simple injectivity on a captured central factor

A simple module over a quotient ring is simple by restriction of scalars. When a specified
element acts nontrivially, injectivity of the corresponding cyclic module over the original
ring gives injectivity over the quotient.
-/

namespace DartLean.VRingCapturedSupport

universe u v w

variable {Q : Type u} {C : Type v} [Ring Q] [Ring C]

/-- For a surjective ring map, the injectivity of the simple cyclic modules hit by an element
passes to simple modules hit by the image of that element. -/
theorem injective_simple_of_surjective (f : Q →+* C) (hf : Function.Surjective f) {p : Q}
    (hV : ∀ L : Ideal Q, L.IsMaximal → (∃ t : Q ⧸ (L : Submodule Q Q), p • t ≠ 0) →
      Module.Injective Q (Q ⧸ (L : Submodule Q Q)))
    {T : Type w} [AddCommGroup T] [Module C T] [IsSimpleModule C T]
    (hT : ∃ t : T, f p • t ≠ 0) : Module.Injective C T := by
  let : Module Q T := Module.compHom T f
  let : IsSimpleModule Q T := by
    refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨IsSimpleModule.nontrivial C T, ?_⟩
    intro x hx t
    obtain ⟨c, hc⟩ := IsSimpleModule.toSpanSingleton_surjective C hx t
    obtain ⟨q, hq⟩ := hf c
    exact ⟨q, by change f q • x = t; rw [hq]; exact hc⟩
  obtain ⟨L, hL, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule Q T)
  obtain ⟨t, ht⟩ := hT
  have hpL : p • e t ≠ 0 := by
    rw [← map_smul]
    exact fun h => ht (e.injective (h.trans e.map_zero.symm))
  have hQT := Module.Baer.of_equiv e.symm (Module.Baer.of_injective (hV L hL ⟨e t, hpL⟩))
  refine Module.Baer.injective fun I g => ?_
  let : Module Q C := Module.compHom C f
  let : Module Q I := Module.compHom I f
  let i : I →ₗ[Q] C :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g' : I →ₗ[Q] T :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r x => g.map_smul (f r) x }
  obtain ⟨G, hG⟩ := hQT.extension_property i Subtype.val_injective g'
  refine ⟨LinearMap.toSpanSingleton C T (G 1), fun c hc => ?_⟩
  obtain ⟨q, hq⟩ := hf c
  have hGc : G c = c • G 1 := by
    rw [← hq]
    change G (f q) = q • G 1
    rw [← map_smul]
    change G (f q) = G (f q * 1)
    rw [mul_one]
  change c • G 1 = g ⟨c, hc⟩
  rw [← hGc]
  exact LinearMap.congr_fun hG ⟨c, hc⟩

/-- Injectivity of simple modules hit by an element passes to a central corner containing
the element. -/
theorem injective_simple_quotient_central {z : Q} (hz : IsIdempotentElem z)
    (hc : z ∈ Set.center Q) (p₀ : hz.Corner)
    (hV : ∀ L : Ideal Q, L.IsMaximal → (∃ t : Q ⧸ (L : Submodule Q Q), p₀.val • t ≠ 0) →
      Module.Injective Q (Q ⧸ (L : Submodule Q Q)))
    (L : Ideal hz.Corner) (hL : L.IsMaximal)
    (hp : ∃ t : hz.Corner ⧸ (L : Submodule hz.Corner hz.Corner), p₀ • t ≠ 0) :
    Module.Injective hz.Corner (hz.Corner ⧸ (L : Submodule hz.Corner hz.Corner)) := by
  let : IsSimpleModule hz.Corner (hz.Corner ⧸ (L : Submodule hz.Corner hz.Corner)) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hL)
  refine injective_simple_of_surjective (PIRegularSI.cproj hz hc)
    (fun c => ⟨c.val, PIRegularSI.cproj_corner hz hc c⟩) hV ?_
  rwa [PIRegularSI.cproj_corner]

end DartLean.VRingCapturedSupport
