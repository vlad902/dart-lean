module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace DartLean

/-! # `End_K(V)` is **right** self-injective

For a vector space `V` over a division ring `K` which splits as `V ≅ V ⊕ V`, the full linear ring
`R = End_K(V)` is right self-injective, i.e. `Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ` — DART's `PROP_000080`
"on the right".  (Lam, *Lectures on Modules and Rings*, §3: the endomorphism ring of a vector
space is self-injective on the side opposite to the module action.  `R` is **not** left
self-injective: `_R R ≅ ∏_I V` with `V` the unique simple left module, and
`Hom_R(Soc(_R R), R)` is strictly bigger than `R = Hom_R(R, R)`.)

## The proof (Baer's criterion in `Rᵐᵒᵖ`)

Ideals of `Rᵐᵒᵖ` are the *right* ideals of `R`, and an `Rᵐᵒᵖ`-linear map `I → Rᵐᵒᵖ` is a map
`f ↦ θ_f` on a right ideal with `θ_{f c} = θ_f c`.  An extension to all of `Rᵐᵒᵖ` is left
multiplication by a single `θ ∈ R`, so the whole content is:

> there is one `θ : V →ₗ[K] V` with `θ ∘ f = θ_f` for every `f ∈ I`.

Three observations produce it.

* **`θ_f` only depends on `f` through `f v`.**  If `f v = 0`, pick a functional `ψ` with
  `ψ v = 1` and let `r = (ψ ·) • v` be the corresponding rank-one map; then `f r = 0`, hence
  `θ_f r = θ_{f r} = θ_0 = 0`, and evaluating at `v` gives `θ_f v = 0`
  (`EndSelfInjective.Gset.functional`).
* **The images of `I` are directed.**  Given `f, f' ∈ I`, the splitting `V ≅ V ⊕ V`
  (`π₁ ι₁ = 1`, `π₂ ι₂ = 1`, `π₁ ι₂ = 0`, `π₂ ι₁ = 0`) makes `h = f π₁ + f' π₂` an element of `I`
  with `h ι₁ = f` and `h ι₂ = f'` (`EndSelfInjective.Gset.add_mem`).
* Consequently `G = {(f v, θ_f v) : f ∈ I, v ∈ V}` is already a **subspace** of `V × V` and is
  the graph of a partial linear map; extending that partial map to `V` (`LinearMap.exists_extend`,
  available because `K` is a division ring) yields `θ`.

The splitting hypothesis is what makes the second bullet work; it holds for every
infinite-dimensional `V`, in particular for `V = ℚ^{(ℕ)}` (`DartLean.R_15.Split.splitEquiv`). -/

namespace EndSelfInjective

open MulOpposite

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
variable (I : Ideal (Module.End K V)ᵐᵒᵖ)
  (g : I →ₗ[(Module.End K V)ᵐᵒᵖ] (Module.End K V)ᵐᵒᵖ)

/-- Ideals of `Rᵐᵒᵖ` are right ideals of `R`. -/
theorem op_mul_mem {f : Module.End K V} (hf : op f ∈ I) (c : Module.End K V) :
    op (f * c) ∈ I := by
  have h : op (f * c) = op c • op f := by rw [op_mul]; rfl
  rw [h]
  exact I.smul_mem _ hf

/-- `theta hf` is the endomorphism `g` assigns to `f`. -/
noncomputable def theta {f : Module.End K V} (hf : op f ∈ I) : Module.End K V :=
  (g ⟨op f, hf⟩).unop

theorem theta_eq_of_eq {f f' : Module.End K V} (hf : op f ∈ I) (hf' : op f' ∈ I) (h : f = f') :
    theta I g hf = theta I g hf' := by
  subst h; rfl

/-- `Rᵐᵒᵖ`-linearity of `g`, read in `R`: `θ_{f c} = θ_f c`. -/
theorem theta_mul {f : Module.End K V} (hf : op f ∈ I) (c : Module.End K V) :
    theta I g (op_mul_mem I hf c) = theta I g hf * c := by
  have hsub : (⟨op (f * c), op_mul_mem I hf c⟩ : I) = op c • (⟨op f, hf⟩ : I) := by
    apply Subtype.ext
    change op (f * c) = op c • op f
    rw [op_mul]; rfl
  change (g ⟨op (f * c), op_mul_mem I hf c⟩).unop = _
  rw [hsub, map_smul]
  rfl

theorem theta_zero (h0 : op (0 : Module.End K V) ∈ I) : theta I g h0 = 0 := by
  have h : (⟨op (0 : Module.End K V), h0⟩ : I) = 0 := by
    apply Subtype.ext; simp
  change (g ⟨op (0 : Module.End K V), h0⟩).unop = 0
  rw [h, map_zero]
  rfl

theorem theta_mul_eq_zero {f : Module.End K V} (hf : op f ∈ I) (c : Module.End K V)
    (hfc : f * c = 0) : theta I g hf * c = 0 := by
  rw [← theta_mul I g hf c,
    theta_eq_of_eq I g (op_mul_mem I hf c) (by simp [I.zero_mem]) hfc,
    theta_zero]

/-- The graph `{(f v, θ_f v) : f ∈ I, v ∈ V}`. -/
def Gset : Set (V × V) :=
  {p | ∃ (f : Module.End K V) (hf : op f ∈ I) (v : V), p = (f v, theta I g hf v)}

theorem Gset.zero_mem : (0 : V × V) ∈ Gset I g := by
  refine ⟨0, by simp [I.zero_mem], 0, ?_⟩
  simp [Prod.ext_iff]

theorem Gset.smul_mem (c : K) {p : V × V} (hp : p ∈ Gset I g) : c • p ∈ Gset I g := by
  obtain ⟨f, hf, v, rfl⟩ := hp
  exact ⟨f, hf, c • v, by simp [Prod.smul_mk]⟩

/-- Closure under addition: this is where the splitting `V ≅ V ⊕ V` is used, to replace two
elements `f, f'` of `I` by a single `h ∈ I` with `h ι₁ = f`, `h ι₂ = f'`. -/
theorem Gset.add_mem (ι₁ ι₂ π₁ π₂ : Module.End K V)
    (h₁ : π₁ * ι₁ = 1) (h₂ : π₂ * ι₂ = 1) (h₃ : π₁ * ι₂ = 0) (h₄ : π₂ * ι₁ = 0)
    {p q : V × V} (hp : p ∈ Gset I g) (hq : q ∈ Gset I g) : p + q ∈ Gset I g := by
  obtain ⟨f, hf, v, rfl⟩ := hp
  obtain ⟨f', hf', v', rfl⟩ := hq
  set h : Module.End K V := f * π₁ + f' * π₂ with hhdef
  have hh : op h ∈ I := by
    have hop : op h = op (f * π₁) + op (f' * π₂) := by rw [hhdef, op_add]
    rw [hop]
    exact I.add_mem (op_mul_mem I hf _) (op_mul_mem I hf' _)
  have e1 : h * ι₁ = f := by
    rw [hhdef, add_mul, mul_assoc, mul_assoc, h₁, h₄, mul_one, mul_zero, add_zero]
  have e2 : h * ι₂ = f' := by
    rw [hhdef, add_mul, mul_assoc, mul_assoc, h₂, h₃, mul_one, mul_zero, zero_add]
  have t1 : theta I g hf = theta I g hh * ι₁ := by
    rw [← theta_mul I g hh ι₁]
    exact theta_eq_of_eq I g hf _ e1.symm
  have t2 : theta I g hf' = theta I g hh * ι₂ := by
    rw [← theta_mul I g hh ι₂]
    exact theta_eq_of_eq I g hf' _ e2.symm
  refine ⟨h, hh, ι₁ v + ι₂ v', ?_⟩
  rw [t1, t2]
  conv_lhs => rw [← e1, ← e2]
  simp

/-- The graph is functional: `f v = 0` forces `θ_f v = 0`. -/
theorem Gset.functional : ∀ p ∈ Gset I g, p.1 = 0 → p.2 = 0 := by
  rintro p ⟨f, hf, v, rfl⟩ h0
  simp only at h0 ⊢
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · obtain ⟨ψ, -, hψ⟩ :=
      LinearMap.exists_extend_of_notMem (p := (⊥ : Submodule K V))
        (0 : (⊥ : Submodule K V) →ₗ[K] K) (by simpa using hv) (1 : K)
    set r : Module.End K V := (LinearMap.toSpanSingleton K V v).comp ψ with hrdef
    have hfr : f * r = 0 := by
      ext x
      simp [hrdef, LinearMap.toSpanSingleton_apply, h0]
    have hz := theta_mul_eq_zero I g hf r hfr
    have := congrArg (fun m : Module.End K V => m v) hz
    simpa [hrdef, LinearMap.toSpanSingleton_apply, hψ] using this

/-- **Baer's criterion for `End_K(V)ᵐᵒᵖ`.** -/
theorem baer_op_moduleEnd
    (hsplit : ∃ ι₁ ι₂ π₁ π₂ : Module.End K V,
      π₁ * ι₁ = 1 ∧ π₂ * ι₂ = 1 ∧ π₁ * ι₂ = 0 ∧ π₂ * ι₁ = 0) :
    Module.Baer (Module.End K V)ᵐᵒᵖ (Module.End K V)ᵐᵒᵖ := by
  obtain ⟨ι₁, ι₂, π₁, π₂, h₁, h₂, h₃, h₄⟩ := hsplit
  intro I g
  -- the graph, as a subspace of `V × V`
  let G : Submodule K (V × V) :=
    { carrier := Gset I g
      zero_mem' := Gset.zero_mem I g
      add_mem' := fun hx hy => Gset.add_mem I g ι₁ ι₂ π₁ π₂ h₁ h₂ h₃ h₄ hx hy
      smul_mem' := fun c _ hx => Gset.smul_mem I g c hx }
  have hGmem : ∀ {p : V × V}, p ∈ G ↔ p ∈ Gset I g := Iff.rfl
  have hfun : ∀ p ∈ G, p.1 = 0 → p.2 = 0 := Gset.functional I g
  set pr1 : G →ₗ[K] V := (LinearMap.fst K V V).comp G.subtype with hpr1
  set pr2 : G →ₗ[K] V := (LinearMap.snd K V V).comp G.subtype with hpr2
  have hinj : Function.Injective pr1 := by
    intro x y hxy
    have hxy' : (x : V × V).1 = (y : V × V).1 := hxy
    have hsub : (x : V × V) - (y : V × V) ∈ G := G.sub_mem x.property y.property
    have h0 : ((x : V × V) - (y : V × V)).1 = 0 := by
      simp [Prod.fst_sub, hxy']
    have h2 := hfun _ hsub h0
    simp only [Prod.snd_sub, sub_eq_zero] at h2
    exact Subtype.ext (Prod.ext hxy' h2)
  -- the graph is the graph of a linear map on its first projection
  let e := LinearEquiv.ofInjective pr1 hinj
  let θ₀ : (LinearMap.range pr1) →ₗ[K] V := pr2.comp (e.symm : LinearMap.range pr1 →ₗ[K] G)
  obtain ⟨θ, hθ⟩ := LinearMap.exists_extend θ₀
  have key : ∀ p ∈ G, θ p.1 = p.2 := by
    intro p hp
    have hmem : p.1 ∈ LinearMap.range pr1 := ⟨⟨p, hp⟩, rfl⟩
    have he : e ⟨p, hp⟩ = ⟨p.1, hmem⟩ := rfl
    have h1 : θ₀ ⟨p.1, hmem⟩ = p.2 := by
      change pr2 (e.symm ⟨p.1, hmem⟩) = p.2
      rw [← he, e.symm_apply_apply]
      rfl
    calc θ p.1 = (θ.comp (LinearMap.range pr1).subtype) ⟨p.1, hmem⟩ := rfl
      _ = θ₀ ⟨p.1, hmem⟩ := by rw [hθ]
      _ = p.2 := h1
  refine ⟨LinearMap.toSpanSingleton _ _ (op θ), ?_⟩
  intro x hx
  obtain ⟨f, rfl⟩ : ∃ f, op f = x := ⟨x.unop, rfl⟩
  change op f • op θ = g ⟨op f, hx⟩
  have hmul : op f • op θ = op (θ * f) := by
    change op f * op θ = op (θ * f)
    rw [op_mul]
  rw [hmul]
  change op (θ * f) = op (theta I g hx)
  congr 1
  ext v
  exact key (f v, theta I g hx v) ⟨f, hx, v, rfl⟩

/-- **`End_K(V)` is right self-injective** when `V ≅ V ⊕ V`. -/
theorem module_injective_op_moduleEnd
    (hsplit : ∃ ι₁ ι₂ π₁ π₂ : Module.End K V,
      π₁ * ι₁ = 1 ∧ π₂ * ι₂ = 1 ∧ π₁ * ι₂ = 0 ∧ π₂ * ι₁ = 0) :
    Module.Injective (Module.End K V)ᵐᵒᵖ (Module.End K V)ᵐᵒᵖ :=
  Module.Baer.injective (baer_op_moduleEnd hsplit)

end EndSelfInjective

end DartLean
