module

public import DartLean.Slop.Socle.VRing
public import Mathlib.Algebra.Module.Injective

@[expose] public section

namespace DartLean

universe u v

/-! # Villamayor's criterion, the hard direction

*If every simple left `R`-module is injective then the radical of every left `R`-module vanishes*
— i.e. the classical definition of a left V ring implies the `P_75` spelling used in this repo.

The hypothesis is taken in the shape actually available in practice: **Baer's criterion for every
`R ⧸ 𝔪` with `𝔪` a maximal left ideal**.  Every simple left module is of that form, and
`Module.Baer.extension_property` is universe-polymorphic, so no universe bookkeeping is needed.

The proof is the standard one.  Given `0 ≠ x : M`, the cyclic submodule `R x` is `R ⧸ ann x`;
choose a maximal left ideal `𝔪 ⊇ ann x`, which gives a map `R x → R ⧸ 𝔪` sending `x` to `1`.
Injectivity extends it to `g : M → R ⧸ 𝔪`, and `ker g` is then a maximal submodule of `M`
avoiding `x`. -/

section

variable {R : Type u} [Ring R]

/-- **Villamayor's criterion (hard direction).**  If every simple cyclic left `R`-module satisfies
Baer's criterion, then the radical of every left `R`-module is zero — the `P_75` spelling of
"left V ring". -/
theorem sInf_coatoms_eq_bot_of_baer_quotient
    (h : ∀ J : Ideal R, J.IsMaximal → Module.Baer R (R ⧸ J))
    (M : Type v) [AddCommGroup M] [Module R M] :
    sInf {N : Submodule R M | IsCoatom N} = ⊥ := by
  rw [sInf_coatoms_eq_bot_iff]
  intro x hx
  set φ : R →ₗ[R] M := LinearMap.toSpanSingleton R M x with hφ
  have hone : φ 1 = x := by simp [hφ, LinearMap.toSpanSingleton]
  have hkerne : (LinearMap.ker φ : Ideal R) ≠ ⊤ := by
    intro htop
    refine hx ?_
    have : (1 : R) ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hone] at this
    exact this
  obtain ⟨J, hJmax, hJle⟩ := Ideal.exists_le_maximal _ hkerne
  -- the map `R x → R ⧸ J`
  have hcomap : LinearMap.ker φ ≤ Submodule.comap (LinearMap.id : R →ₗ[R] R) J := hJle
  let e : (R ⧸ LinearMap.ker φ) ≃ₗ[R] ↥(LinearMap.range φ) := φ.quotKerEquivRange
  let q : (R ⧸ LinearMap.ker φ) →ₗ[R] (R ⧸ J) :=
    Submodule.mapQ _ _ (LinearMap.id : R →ₗ[R] R) hcomap
  let f : ↥(LinearMap.range φ) →ₗ[R] (R ⧸ J) := q ∘ₗ e.symm.toLinearMap
  obtain ⟨g, hg⟩ := (h J hJmax).extension_property (LinearMap.range φ).subtype
    Subtype.val_injective f
  -- `g x ≠ 0`
  have hxmem : x ∈ LinearMap.range φ := ⟨1, hone⟩
  have hgx : g x = Submodule.Quotient.mk (1 : R) := by
    have h1 : g ((LinearMap.range φ).subtype ⟨x, hxmem⟩) = f ⟨x, hxmem⟩ :=
      congrArg (fun t : ↥(LinearMap.range φ) →ₗ[R] (R ⧸ J) => t ⟨x, hxmem⟩) hg
    have h2 : e.symm ⟨x, hxmem⟩ = Submodule.Quotient.mk (1 : R) := by
      refine e.symm_apply_eq.mpr ?_
      apply Subtype.ext
      simpa [e] using hone.symm
    simpa [f, h2, q, Submodule.mapQ_apply] using h1
  have hgx0 : g x ≠ 0 := by
    rw [hgx]
    simpa [Submodule.Quotient.mk_eq_zero] using hJmax.ne_top ∘ (Ideal.eq_top_of_isUnit_mem J · isUnit_one)
  -- `R ⧸ J` is simple, so `g` is surjective and `ker g` is a coatom
  have hsimple : IsSimpleModule R (R ⧸ J) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hJmax)
  have hsurj : Function.Surjective g := by
    have : LinearMap.range g = ⊤ := by
      rcases hsimple.eq_bot_or_eq_top (LinearMap.range g) with hb | ht
      · exact absurd (by simpa [hb] using (LinearMap.mem_range_self g x)) (by simpa using hgx0)
      · exact ht
    exact LinearMap.range_eq_top.mp this
  exact ⟨LinearMap.ker g, LinearMap.isCoatom_ker_of_surjective hsurj, by simpa using hgx0⟩

end

end DartLean
