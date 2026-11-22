module

public import DartLean.Slop.Dimension.GlobalDimensionBounds
public import DartLean.Slop.Modules.RestrictScalarsProjective

@[expose] public section

universe u

namespace DartLean

open CategoryTheory ModuleCat

/-! # `l.gl.dim A ≤ 2` from an ideal with projective sub-ideals and a hereditary quotient

Let `π : A ↠ S` be a surjective ring map with kernel `I`.  Suppose

* every left ideal of `A` contained in `I` is projective (in particular `I` itself), and
* `S = A ⧸ I` is left hereditary.

Then every left ideal `L` of `A` has `pd_A L ≤ 1`, so `l.gl.dim A ≤ 2`
(`globalDimension_le_two_of_ideal_of_surjective`).

* `hasProjectiveDimensionLT_two_restrictScalars_of_projective` — since `I` is projective,
  `0 → I^(ι) → A^(ι) → S^(ι) → 0` shows that a free `S`-module has `pd_A ≤ 1`, hence so does every
  projective `S`-module (a retract of a free one).
* `hasProjectiveDimensionLE_one_of_ideal_of_surjective` — `0 → L ∩ I → L → π(L) → 0`, with
  `L ∩ I` projective and `π(L)` a projective left ideal of `S`. -/

variable {A S : Type u} [Ring A] [Ring S]

/-- `mapRange π : (ι →₀ A) → (ι →₀ S)`, as an `A`-linear map into the `S`-module `ι →₀ S` with
scalars restricted along `π`. -/
noncomputable def finsuppMapRangeRestrict (π : A →+* S) (ι : Type u) :
    ModuleCat.of A (ι →₀ A) ⟶ (restrictScalars π).obj (ModuleCat.of S (ι →₀ S)) :=
  ModuleCat.ofHom (Y := (restrictScalars π).obj (ModuleCat.of S (ι →₀ S)))
    { toFun := fun f => (Finsupp.mapRange π (map_zero π) f : ι →₀ S)
      map_add' := fun f g => Finsupp.mapRange_add (map_add π) f g
      map_smul' := fun a f => by
        change Finsupp.mapRange π (map_zero π) (a • f) = π a • Finsupp.mapRange π (map_zero π) f
        ext i
        simp }

theorem finsuppMapRangeRestrict_apply (π : A →+* S) (ι : Type u) (f : ι →₀ A) :
    (finsuppMapRangeRestrict π ι f : ι →₀ S) = Finsupp.mapRange π (map_zero π) f := rfl

/-- **A free `S`-module has `pd_A ≤ 1`** when `ker π` is `A`-projective. -/
theorem hasProjectiveDimensionLT_two_restrictScalars_finsupp {π : A →+* S}
    (hπ : Function.Surjective π) (hker : Module.Projective A (RingHom.ker π)) (ι : Type u) :
    HasProjectiveDimensionLT ((restrictScalars π).obj (ModuleCat.of S (ι →₀ S))) 2 := by
  let C : ShortComplex (ModuleCat.{u} A) :=
    { X₁ := ModuleCat.of A (ι →₀ RingHom.ker π)
      X₂ := ModuleCat.of A (ι →₀ A)
      X₃ := (restrictScalars π).obj (ModuleCat.of S (ι →₀ S))
      f := ModuleCat.ofHom (Finsupp.mapRange.linearMap (RingHom.ker π).subtype)
      g := finsuppMapRangeRestrict π ι
      zero := ModuleCat.hom_ext (LinearMap.ext fun f => Finsupp.ext fun i => (f i).property) }
  have hC : C.ShortExact := by
    refine ModuleCat.shortComplex_shortExact C ?_ ?_ ?_
    · intro f
      constructor
      · intro hf
        have hmem : (f : ι →₀ A) ∈ Set.range
            (Finsupp.mapRange (Subtype.val : RingHom.ker π → A) rfl) := by
          rw [Finsupp.range_mapRange]
          exact fun i => ⟨⟨f i, congrArg (fun g : ι →₀ S => g i) hf⟩, rfl⟩
        obtain ⟨g, hg⟩ := hmem
        exact ⟨g, hg⟩
      · rintro ⟨g, rfl⟩
        exact congrArg (fun h => h g) (congrArg (fun h => ConcreteCategory.hom h) C.zero)
    · exact Finsupp.mapRange_injective _ (map_zero _) Subtype.val_injective
    · exact Finsupp.mapRange_surjective _ (map_zero π) hπ
  have h₁ : HasProjectiveDimensionLT C.X₁ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := A) _).mp (projective_finsupp ι))
  have h₂₁ : HasProjectiveDimensionLT C.X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := A) _).mp inferInstance)
  have h₂ : HasProjectiveDimensionLT C.X₂ 2 := hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
  exact hC.hasProjectiveDimensionLT_X₃ 1 h₁ h₂

/-- **A projective `S`-module has `pd_A ≤ 1`** when `π : A ↠ S` has `A`-projective kernel. -/
theorem hasProjectiveDimensionLT_two_restrictScalars_of_projective {π : A →+* S}
    (hπ : Function.Surjective π) (hker : Module.Projective A (RingHom.ker π))
    {X : ModuleCat.{u} S} (hX : Projective X) :
    HasProjectiveDimensionLT ((restrictScalars π).obj X) 2 := by
  have hX' : Module.Projective S X := (IsProjective.iff_projective (R := S) _).mpr hX
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hX'
  let r : Retract X (ModuleCat.of S ((X : Type u) →₀ S)) :=
    { i := ModuleCat.ofHom s
      r := ModuleCat.ofHom (Finsupp.linearCombination S id)
      retract := by
        ext x
        exact LinearMap.congr_fun hs x }
  have := hasProjectiveDimensionLT_two_restrictScalars_finsupp hπ hker (X : Type u)
  exact (r.map (restrictScalars π)).hasProjectiveDimensionLT 2

/-- **`pd_A L ≤ 1` for every left ideal `L`**, given a surjection `π : A ↠ S` onto a left
hereditary ring such that every left ideal of `A` inside `ker π` is projective. -/
theorem hasProjectiveDimensionLE_one_of_ideal_of_surjective {π : A →+* S}
    (hπ : Function.Surjective π)
    (hsub : ∀ L : Ideal A, L ≤ RingHom.ker π → Module.Projective A L)
    (hS : ∀ J : Ideal S, Module.Projective S J) (L : Ideal A) :
    HasProjectiveDimensionLE (ModuleCat.of A L) 1 := by
  let C : ShortComplex (ModuleCat.{u} A) :=
    { X₁ := ModuleCat.of A ↥(L ⊓ RingHom.ker π)
      X₂ := ModuleCat.of A L
      X₃ := (restrictScalars π).obj (ModuleCat.of S (L.map π))
      f := ModuleCat.ofHom (Submodule.inclusion inf_le_left)
      g := ModuleCat.ofHom (Y := (restrictScalars π).obj (ModuleCat.of S (L.map π)))
        { toFun := fun x => (⟨π (x : A), Ideal.mem_map_of_mem π x.property⟩ : L.map π)
          map_add' := fun x y => Subtype.ext (map_add π (x : A) y)
          map_smul' := fun a x => Subtype.ext (map_mul π a (x : A)) }
      zero := by
        ext x
        exact Subtype.ext x.property.2 }
  have hC : C.ShortExact := by
    refine ModuleCat.shortComplex_shortExact C ?_ ?_ ?_
    · intro x
      constructor
      · intro hx
        have hx' : π x = 0 := congrArg Subtype.val hx
        exact ⟨⟨x, x.property, hx'⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact Subtype.ext y.property.2
    · intro x y h
      exact Subtype.ext (congrArg Subtype.val h :)
    · rintro ⟨y, hy⟩
      obtain ⟨x, hxL, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp hy
      exact ⟨⟨x, hxL⟩, rfl⟩
  have hker : Module.Projective A (RingHom.ker π) := hsub _ le_rfl
  have h₁₁ : HasProjectiveDimensionLT C.X₁ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := A) _).mp (hsub _ inf_le_right))
  have h₁ : HasProjectiveDimensionLT C.X₁ 2 := hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
  have h₃ : HasProjectiveDimensionLT C.X₃ 2 :=
    hasProjectiveDimensionLT_two_restrictScalars_of_projective hπ hker
      ((IsProjective.iff_projective (R := S) _).mp (hS _))
  exact hC.hasProjectiveDimensionLT_X₂ 2 h₁ h₃

/-- **`l.gl.dim A ≤ 2`** from a surjection `π : A ↠ S` onto a left hereditary ring such that every
left ideal of `A` inside `ker π` is projective. -/
theorem globalDimension_le_two_of_ideal_of_surjective {π : A →+* S}
    (hπ : Function.Surjective π)
    (hsub : ∀ L : Ideal A, L ≤ RingHom.ker π → Module.Projective A L)
    (hS : ∀ J : Ideal S, Module.Projective S J) :
    globalDimension.{u} A ≤ 2 := by
  simpa using globalDimension_le_succ_of_forall_ideal A 1
    (hasProjectiveDimensionLE_one_of_ideal_of_surjective hπ hsub hS)

end DartLean
