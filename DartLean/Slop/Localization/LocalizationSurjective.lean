module

public import DartLean.RingMetaProperty

@[expose] public section

/-! # A surjection whose kernel is "locally killed" is a localization

If `f : R ↠ T` is a surjection of commutative rings and every `x ∈ ker f` is killed by some
`s` with `f s = 1`, then `T` is the localization of `R` at `S := f⁻¹{1}`
(`localizationEquivOfSurjective`).  This turns quotients such as the tail map
`R(ℚ, ℤ) ↠ ℤ` (kernel = eventually-zero sequences, killed by tail indicators) into `MP_9`
witnesses (`not_MP_9_of_surjective`). -/

universe u

namespace DartLean

variable {R T : Type u} [CommRing R] [CommRing T]

/-- `f⁻¹{1}` as a submonoid. -/
def oneFiber (f : R →+* T) : Submonoid R := Submonoid.comap f.toMonoidHom ⊥

theorem mem_oneFiber {f : R →+* T} {s : R} : s ∈ oneFiber f ↔ f s = 1 := Submonoid.mem_bot

theorem isLocalization_of_surjective (f : R →+* T) (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 → ∃ s, f s = 1 ∧ s * x = 0) :
    @IsLocalization R _ (oneFiber f) T _ f.toAlgebra := by
  let := f.toAlgebra
  refine ⟨fun s => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · change IsUnit (f s)
    rw [mem_oneFiber.mp s.property]; exact isUnit_one
  · obtain ⟨x, rfl⟩ := hf z
    exact ⟨(x, 1), by simp; rfl⟩
  · change f x = f y at h
    obtain ⟨s, hs, hsx⟩ := hker (x - y) (by rw [map_sub, h, sub_self])
    exact ⟨⟨s, mem_oneFiber.mpr hs⟩, by rw [mul_sub, sub_eq_zero] at hsx; exact hsx⟩

/-- **The localization at `f⁻¹{1}` is `T`.** -/
noncomputable def localizationEquivOfSurjective (f : R →+* T) (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 → ∃ s, f s = 1 ∧ s * x = 0) : Localization (oneFiber f) ≃+* T :=
  letI := f.toAlgebra
  haveI := isLocalization_of_surjective f hf hker
  (IsLocalization.algEquiv (oneFiber f) (Localization (oneFiber f)) T).toRingEquiv

/-- **`MP_9` refuter.**  A surjection `f : R ↠ T` onto a nontrivial ring whose kernel elements
are killed by elements of `f⁻¹{1}`, with `P R` and `¬ P T`, refutes `MP_9 P`. -/
theorem not_MP_9_of_surjective {P : RingProperty.{u}} [Nontrivial T] (f : R →+* T)
    (hf : Function.Surjective f) (hker : ∀ x, f x = 0 → ∃ s, f s = 1 ∧ s * x = 0)
    (hR : P.left R) (hT : ¬ P.left T) : ¬ MP_9.{u} P := by
  intro h
  let e := localizationEquivOfSurjective f hf hker
  have : Nontrivial (Localization (oneFiber f)) := e.toEquiv.nontrivial
  exact hT (P.well_defined e (h (oneFiber f) hR))

end DartLean
