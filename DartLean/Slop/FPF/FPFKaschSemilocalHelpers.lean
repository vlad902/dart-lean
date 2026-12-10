module

public import DartLean.Slop.FPF.FPFKaschHelpers

@[expose] public section

universe u

namespace DartLean

namespace FPFKaschSemilocal

open MulOpposite

variable {R : Type u} [Ring R]

/-! ### Simple submodules of sums of simple images -/

section Isotypic

variable {A N : Type u} [Ring A] [AddCommGroup N] [Module A N]

theorem isSemisimpleModule_iSup_range {ι : Type*} (σ : ι → Type u) [∀ i, AddCommGroup (σ i)]
    [∀ i, Module A (σ i)] [∀ i, IsSimpleModule A (σ i)] (f : ∀ i, σ i →ₗ[A] N) :
    IsSemisimpleModule A ↥(⨆ i, LinearMap.range (f i)) := by
  have := isSemisimpleModule_biSup_of_isSemisimpleModule_submodule (s := Set.univ)
    (p := fun i => LinearMap.range (f i)) (fun i _ => IsSemisimpleModule.range (f i))
  have h : (⨆ i ∈ (Set.univ : Set ι), LinearMap.range (f i)) = ⨆ i, LinearMap.range (f i) := by
    simp
  exact (LinearEquiv.ofEq _ _ h).isSemisimpleModule_iff.mp this

/-- A simple submodule of `⨆ range fᵢ` (each `σᵢ` simple) is isomorphic to some `σᵢ`. -/
theorem exists_linearEquiv_of_le_iSup_range {ι : Type*} (σ : ι → Type u)
    [∀ i, AddCommGroup (σ i)] [∀ i, Module A (σ i)] [∀ i, IsSimpleModule A (σ i)]
    (f : ∀ i, σ i →ₗ[A] N) (S : Submodule A N) [IsSimpleModule A S]
    (hS : S ≤ ⨆ i, LinearMap.range (f i)) : ∃ i, Nonempty (S ≃ₗ[A] σ i) := by
  let s : Set (Submodule A N) := {m | ∃ i, f i ≠ 0 ∧ LinearMap.range (f i) = m}
  have hsimple : ∀ m : s, IsSimpleModule A m := by
    rintro ⟨m, i, hi, rfl⟩
    exact IsSimpleModule.congr
      (LinearEquiv.ofInjective (f i) (LinearMap.injective_of_ne_zero hi)).symm
  have hle : S ≤ sSup s := hS.trans (iSup_le fun i => by
    by_cases hi : f i = 0
    · simp [hi]
    · exact le_sSup ⟨i, hi, rfl⟩)
  obtain ⟨m, ⟨i, hi, rfl⟩, ⟨e⟩⟩ := Submodule.linearEquiv_of_le_sSup S s hle
  exact ⟨i, ⟨e.trans
    (LinearEquiv.ofInjective (f i) (LinearMap.injective_of_ne_zero hi)).symm⟩⟩

/-- A nonzero submodule of a semisimple submodule contains a simple submodule. -/
theorem exists_simple_le {H Z : Submodule A N} [IsSemisimpleModule A H] (hZH : Z ≤ H)
    (hZ : Z ≠ ⊥) : ∃ S ≤ Z, IsSimpleModule A S := by
  have : IsSemisimpleModule A Z :=
    IsSemisimpleModule.of_injective (Submodule.inclusion hZH) (Submodule.inclusion_injective hZH)
  exact (IsSemisimpleModule.eq_bot_or_exists_simple_le Z).resolve_left hZ

end Isotypic

/-! ### Right modules and right Kasch -/

/-- Left multiplication by `r`, a right-module endomorphism of `R`. -/
def mulLeftOp (r : R) : R →ₗ[Rᵐᵒᵖ] R where
  toFun y := r * y
  map_add' := mul_add r
  map_smul' c y := by simp [MulOpposite.smul_eq_mul_unop, mul_assoc]

@[simp] theorem mulLeftOp_apply (r y : R) : mulLeftOp r y = r * y := rfl

/-- `unop : Rᵐᵒᵖ → R` as a map of right `R`-modules. -/
def unopLin : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] R where
  toFun := unop
  map_add' _ _ := rfl
  map_smul' c y := by simp [MulOpposite.smul_eq_mul_unop]

/-- **Right Kasch**: every simple right module embeds in `R_R`. -/
theorem exists_injective_of_P_81_right (h : P_81.right R) (σ : Type u) [AddCommGroup σ]
    [Module Rᵐᵒᵖ σ] [IsSimpleModule Rᵐᵒᵖ σ] : ∃ g : σ →ₗ[Rᵐᵒᵖ] R, Function.Injective g := by
  obtain ⟨I, -, ⟨e⟩⟩ := h σ inferInstance
  refine ⟨unopLin ∘ₗ I.subtype ∘ₗ e.toLinearMap, ?_⟩
  intro x y hxy
  apply e.injective
  apply Subtype.ext
  exact unop_injective hxy

/-! ### A simple right module inside `R_R` is finite-dimensional over its endomorphisms -/

/-- Over a left FPF ring, a simple right module `τ` embedded in `R_R` has an
annihilator cut out by finitely many elements (`τ` is finite-dimensional over `End τ`). -/
theorem exists_finite_ann (hfpf : P_79.{u}.left R) (τ : Type u) [AddCommGroup τ]
    [Module Rᵐᵒᵖ τ] [IsSimpleModule Rᵐᵒᵖ τ] (g₀ : τ →ₗ[Rᵐᵒᵖ] R)
    (hg₀ : Function.Injective g₀) :
    ∃ (n : ℕ) (s : Fin n → τ), ∀ a : Rᵐᵒᵖ, (∀ i, a • s i = 0) → ∀ t : τ, a • t = 0 := by
  classical
  have : Nontrivial τ := IsSimpleModule.nontrivial Rᵐᵒᵖ τ
  let D := Module.End Rᵐᵒᵖ τ
  let b := Module.Free.chooseBasis D τ
  obtain ⟨i₀⟩ : Nonempty (Module.Free.ChooseBasisIndex D τ) := b.index_nonempty
  let φ := b.coord i₀
  let U := LinearMap.ker φ
  let t₀ := b i₀
  have hφt₀ : φ t₀ = 1 := by simp [φ, t₀]
  have hdecomp : ∀ t, t - φ t • t₀ ∈ U := fun t => by
    simp [U, map_sub, map_smul, hφt₀]
  have ht₀U : t₀ ∉ U := fun h => by
    have : φ t₀ = 0 := h
    rw [hφt₀] at this; exact one_ne_zero this
  have hDsmul : ∀ (d : D) (v : τ), d • v = d v := fun _ _ => rfl
  let L : Ideal R := Submodule.span R {y | ∃ g : τ →ₗ[Rᵐᵒᵖ] R, ∃ u ∈ U, g u = y}
  let H : Submodule Rᵐᵒᵖ R := ⨆ g : τ →ₗ[Rᵐᵒᵖ] R, LinearMap.range g
  have hmemH : ∀ (g : τ →ₗ[Rᵐᵒᵖ] R) (t : τ), g t ∈ H := fun g t =>
    le_iSup (fun g : τ →ₗ[Rᵐᵒᵖ] R => LinearMap.range g) g (LinearMap.mem_range_self g t)
  have memL : ∀ π : H →ₗ[Rᵐᵒᵖ] τ, ∀ y ∈ L, ∀ r : R, ∃ h : r * y ∈ H, π ⟨r * y, h⟩ ∈ U := by
    intro π y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, u, hu, rfl⟩ := hy
      intro r
      let g' := mulLeftOp r ∘ₗ g
      refine ⟨hmemH g' u, ?_⟩
      let d : D := π ∘ₗ LinearMap.codRestrict H g' (hmemH g')
      have := U.smul_mem d hu
      rw [hDsmul] at this
      exact this
    | zero =>
      intro r
      refine ⟨by rw [mul_zero]; exact H.zero_mem, ?_⟩
      rw [show (⟨r * 0, by rw [mul_zero]; exact H.zero_mem⟩ : H) = 0 from
        Subtype.ext (mul_zero r), map_zero]
      exact U.zero_mem
    | add x y _ _ hx hy =>
      intro r
      obtain ⟨h₁, h₁U⟩ := hx r
      obtain ⟨h₂, h₂U⟩ := hy r
      refine ⟨by rw [mul_add]; exact H.add_mem h₁ h₂, ?_⟩
      have : (⟨r * (x + y), by rw [mul_add]; exact H.add_mem h₁ h₂⟩ : H) =
          ⟨r * x, h₁⟩ + ⟨r * y, h₂⟩ := Subtype.ext (mul_add r x y)
      rw [this, map_add]; exact U.add_mem h₁U h₂U
    | smul c x _ hx =>
      intro r
      obtain ⟨h, hU⟩ := hx (r * c)
      refine ⟨by rw [smul_eq_mul, ← mul_assoc]; exact h, ?_⟩
      have : (⟨r * (c • x), by rw [smul_eq_mul, ← mul_assoc]; exact h⟩ : H) = ⟨r * c * x, h⟩ :=
        Subtype.ext (show r * (c • x) = r * c * x by rw [smul_eq_mul, mul_assoc])
      rw [this]; exact hU
  -- `R ⧸ L` is faithful: `L` contains no nonzero right ideal.
  have hcore : ∀ a : R, (∀ r, a * r ∈ L) → a = 0 := by
    intro a haL
    by_contra ha
    have := isSemisimpleModule_iSup_range (fun _ : (τ →ₗ[Rᵐᵒᵖ] R) => τ) (fun g => g)
    let Z : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ {a}
    have hZL : ∀ z ∈ Z, z ∈ L := fun z hz => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [MulOpposite.smul_eq_mul_unop]; exact haL _
    have hZH : Z ≤ H := fun z hz => by
      obtain ⟨h, -⟩ := memL 0 z (hZL z hz) 1
      simpa using h
    have hZ : Z ≠ ⊥ := fun h0 => ha <| by
      have : a ∈ Z := Submodule.mem_span_singleton_self a
      rw [h0] at this; exact (Submodule.mem_bot _).mp this
    obtain ⟨S, hSZ, hS⟩ := exists_simple_le hZH hZ
    obtain ⟨_, ⟨ψ⟩⟩ := exists_linearEquiv_of_le_iSup_range (fun _ : (τ →ₗ[Rᵐᵒᵖ] R) => τ)
      (fun g => g) S (hSZ.trans hZH)
    obtain ⟨π, hπ⟩ := IsSemisimpleModule.extension_property
      (Submodule.inclusion (hSZ.trans hZH)) (Submodule.inclusion_injective _) ψ.toLinearMap
    let s := ψ.symm t₀
    obtain ⟨h, hU⟩ := memL π _ (hZL _ (hSZ s.property)) 1
    have hπs : π ⟨1 * (s : R), h⟩ = t₀ := by
      have h1 : (⟨1 * (s : R), h⟩ : H) = Submodule.inclusion (hSZ.trans hZH) s :=
        Subtype.ext (one_mul _)
      rw [h1, ← LinearMap.comp_apply, hπ]
      simp [s]
    exact ht₀U (hπs ▸ hU)
  -- Left FPF: `1 ∈ R · r(L)`.
  have : FaithfulSMul R (R ⧸ L) := ⟨fun {r₁ r₂} h => by
    refine sub_eq_zero.mp (hcore _ fun r => ?_)
    have h1 := h (Submodule.Quotient.mk r)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      smul_eq_mul, smul_eq_mul, ← sub_mul] at h1
    exact h1⟩
  let rL : Set R := {x | ∀ c ∈ L, c * x = 0}
  have h1 : (1 : R) ∈ Submodule.span R rL :=
    FPFKasch.one_mem_of_trace hfpf (Submodule.span R rL) fun h x => by
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective L x
      rw [FPFKasch.apply_mk_eq_mul]
      exact Submodule.smul_mem _ r (Submodule.subset_span
        fun c hc => FPFKasch.mul_apply_mk_one_eq_zero h hc)
  obtain ⟨n, f, x, hsum⟩ := Submodule.mem_span_set'.mp h1
  have hUx : ∀ x ∈ rL, ∀ u ∈ U, op x • u = 0 := fun x hx u hu => by
    apply hg₀
    rw [map_smul, map_zero, MulOpposite.smul_eq_mul_unop, unop_op]
    exact hx _ (Submodule.subset_span ⟨g₀, u, hu, rfl⟩)
  have hmul : ∀ x ∈ rL, ∀ t : τ, op x • t = φ t • (op x • t₀) := fun x hx t => by
    have ht : t = (t - φ t • t₀) + φ t • t₀ := by abel
    conv_lhs => rw [ht]
    rw [smul_add, hUx x hx _ (hdecomp t), zero_add, hDsmul, hDsmul, LinearMap.map_smul]
  refine ⟨n, fun i => op (x i : R) • t₀, fun a ha t => ?_⟩
  have ht : t = ∑ i, op (x i : R) • (op (f i) • t) := by
    conv_lhs => rw [← one_smul Rᵐᵒᵖ t, ← op_one, ← hsum]
    rw [Finset.op_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, op_mul, mul_smul]
  rw [ht, Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hmul _ (x i).property, hDsmul, ← LinearMap.map_smul, ha i, map_zero]

/-! ### Finitely many simple right modules -/

/-- `H_E`: the sum of the images of all maps `R ⧸ 𝔪 → R_R` with `𝔪 ∈ E` (right modules). -/
def HE (E : Set (Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) : Submodule Rᵐᵒᵖ R :=
  ⨆ i : (Σ m : E, (Rᵐᵒᵖ ⧸ (m : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) →ₗ[Rᵐᵒᵖ] R), LinearMap.range i.2

theorem mem_HE {E : Set (Submodule Rᵐᵒᵖ Rᵐᵒᵖ)} {m : Submodule Rᵐᵒᵖ Rᵐᵒᵖ} (hm : m ∈ E)
    (g : (Rᵐᵒᵖ ⧸ m) →ₗ[Rᵐᵒᵖ] R) (t : Rᵐᵒᵖ ⧸ m) : g t ∈ HE E :=
  le_iSup (fun i : (Σ m : E, (Rᵐᵒᵖ ⧸ (m : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) →ₗ[Rᵐᵒᵖ] R) =>
    LinearMap.range i.2) ⟨⟨m, hm⟩, g⟩ (LinearMap.mem_range_self g t)

theorem mul_mem_HE {E : Set (Submodule Rᵐᵒᵖ Rᵐᵒᵖ)} {y : R} (hy : y ∈ HE E) (r : R) :
    r * y ∈ HE E := by
  refine Submodule.iSup_induction
    (fun i : (Σ m : E, (Rᵐᵒᵖ ⧸ (m : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) →ₗ[Rᵐᵒᵖ] R) => LinearMap.range i.2)
    (motive := fun y => r * y ∈ HE E) hy ?_ ?_ ?_
  · rintro i _ ⟨t, rfl⟩
    exact mem_HE i.1.property (mulLeftOp r ∘ₗ i.2) t
  · rw [mul_zero]; exact (HE E).zero_mem
  · intro x y hx hy; rw [mul_add]; exact (HE E).add_mem hx hy

/-- `H_E` as a left ideal (it is two-sided). -/
def LE (E : Set (Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) : Ideal R where
  carrier := HE E
  add_mem' := (HE E).add_mem
  zero_mem' := (HE E).zero_mem
  smul_mem' c _ hy := mul_mem_HE hy c

/-- The common annihilator of the simple right modules `R ⧸ 𝔪`, `𝔪 ∈ E`. -/
def annI (E : Set (Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) : Ideal R where
  carrier := {x | ∀ m ∈ E, ∀ t : Rᵐᵒᵖ ⧸ m, op x • t = 0}
  add_mem' {a b} ha hb m hm t := by rw [op_add, add_smul, ha m hm t, hb m hm t, add_zero]
  zero_mem' m _ t := by rw [op_zero, zero_smul]
  smul_mem' c x hx m hm t := by rw [smul_eq_mul, op_mul, mul_smul, hx m hm]

theorem mem_annI_singleton_iff {m : Submodule Rᵐᵒᵖ Rᵐᵒᵖ} {S : Type*} [AddCommGroup S]
    [Module Rᵐᵒᵖ S] (e : S ≃ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ m)) {x : R} :
    x ∈ annI {m} ↔ ∀ s : S, op x • s = 0 := by
  constructor
  · intro hx s
    apply e.injective
    rw [map_smul, map_zero]; exact hx m rfl _
  · rintro hx _ rfl t
    rw [← e.apply_symm_apply t, ← map_smul, hx, map_zero]

theorem mem_of_mem_annI {m : Submodule Rᵐᵒᵖ Rᵐᵒᵖ} {x : R} (hx : x ∈ annI {m}) : op x ∈ m := by
  have := hx m rfl (Submodule.Quotient.mk 1)
  rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero] at this

theorem annI_le_of_rAnn (hK : P_81.right R) {E : Set (Submodule Rᵐᵒᵖ Rᵐᵒᵖ)}
    (hE : ∀ m ∈ E, IsCoatom m) {x : R} (hx : ∀ y ∈ HE E, y * x = 0) : x ∈ annI E := by
  intro m hm t
  have : IsSimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ m) := isSimpleModule_iff_isCoatom.mpr (hE m hm)
  obtain ⟨g₀, hg₀⟩ := exists_injective_of_P_81_right hK (Rᵐᵒᵖ ⧸ m)
  apply hg₀
  rw [map_smul, map_zero, MulOpposite.smul_eq_mul_unop, unop_op]
  exact hx _ (mem_HE hm g₀ t)

theorem isSemisimpleModule_HE {E : Set (Submodule Rᵐᵒᵖ Rᵐᵒᵖ)} (hE : ∀ m ∈ E, IsCoatom m) :
    IsSemisimpleModule Rᵐᵒᵖ (HE E) := by
  have : ∀ i : (Σ m : E, (Rᵐᵒᵖ ⧸ (m : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) →ₗ[Rᵐᵒᵖ] R),
      IsSimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ (i.1 : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) := fun i =>
    isSimpleModule_iff_isCoatom.mpr (hE _ i.1.property)
  have h := isSemisimpleModule_iSup_range (A := Rᵐᵒᵖ) (N := R)
    (fun i : (Σ m : E, (Rᵐᵒᵖ ⧸ (m : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) →ₗ[Rᵐᵒᵖ] R) =>
      Rᵐᵒᵖ ⧸ (i.1 : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) (fun i => i.2)
  exact h

theorem exists_linearEquiv_of_le_HE {E : Set (Submodule Rᵐᵒᵖ Rᵐᵒᵖ)} (hE : ∀ m ∈ E, IsCoatom m)
    (S : Submodule Rᵐᵒᵖ R) [IsSimpleModule Rᵐᵒᵖ S] (hS : S ≤ HE E) :
    ∃ m ∈ E, Nonempty (S ≃ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ m)) := by
  have : ∀ i : (Σ m : E, (Rᵐᵒᵖ ⧸ (m : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) →ₗ[Rᵐᵒᵖ] R),
      IsSimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ (i.1 : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) := fun i =>
    isSimpleModule_iff_isCoatom.mpr (hE _ i.1.property)
  obtain ⟨i, e⟩ := exists_linearEquiv_of_le_iSup_range
    (fun i : (Σ m : E, (Rᵐᵒᵖ ⧸ (m : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) →ₗ[Rᵐᵒᵖ] R) =>
      Rᵐᵒᵖ ⧸ (i.1 : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) (fun i => i.2) S hS
  exact ⟨i.1.val, i.1.property, e⟩

/-- **Key lemma for `exists_finite_types`.** If no `𝔪 ∈ E` has the annihilator of `𝔪'`, then
`ann(E) + ann(𝔪') = R`: left FPF applied to the faithful module `R ⧸ H_E ⊕ R ⧸ H_{𝔪'}`. -/
theorem exists_add_eq_one (hfpf : P_79.{u}.left R) (hK : P_81.right R)
    (E : Set (Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) (hE : ∀ m ∈ E, IsCoatom m) (m' : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)
    (hm' : IsCoatom m') (hne : ∀ m ∈ E, annI {m} ≠ annI {m'}) :
    ∃ p ∈ annI E, ∃ q ∈ annI {m'}, p + q = 1 := by
  have hE' : ∀ m ∈ ({m'} : Set (Submodule Rᵐᵒᵖ Rᵐᵒᵖ)), IsCoatom m := by
    rintro _ rfl; exact hm'
  have disj : ∀ a : R, a ∈ HE E → a ∈ HE {m'} → a = 0 := by
    intro a h₁ h₂
    by_contra ha
    have := isSemisimpleModule_HE hE
    let Z : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ {a}
    have hZ₁ : Z ≤ HE E := (Submodule.span_singleton_le_iff_mem _ _).mpr h₁
    have hZ₂ : Z ≤ HE {m'} := (Submodule.span_singleton_le_iff_mem _ _).mpr h₂
    have hZ : Z ≠ ⊥ := fun h0 => ha <| by
      have : a ∈ Z := Submodule.mem_span_singleton_self a
      rw [h0] at this; exact (Submodule.mem_bot _).mp this
    obtain ⟨S, hSZ, hS⟩ := exists_simple_le hZ₁ hZ
    obtain ⟨m, hm, ⟨e⟩⟩ := exists_linearEquiv_of_le_HE hE S (hSZ.trans hZ₁)
    obtain ⟨m₂, rfl, ⟨e₂⟩⟩ := exists_linearEquiv_of_le_HE hE' S (hSZ.trans hZ₂)
    apply hne m hm
    ext x
    rw [mem_annI_singleton_iff e, mem_annI_singleton_iff e₂]
  have : FaithfulSMul R ((R ⧸ LE E) × (R ⧸ LE {m'})) := ⟨fun {r₁ r₂} h => by
    have h1 := h (Submodule.Quotient.mk 1, Submodule.Quotient.mk 1)
    simp only [Prod.smul_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Prod.mk.injEq, Submodule.Quotient.eq] at h1
    exact sub_eq_zero.mp (disj _ h1.1 h1.2)⟩
  have h1 := FPFKasch.one_mem_of_trace hfpf (annI E ⊔ annI {m'})
    (FPFKasch.apply_mem_of_prod (L₁ := LE E) (L₂ := LE {m'})
      (fun a ha => Ideal.mem_sup_left (annI_le_of_rAnn hK hE ha))
      (fun a ha => Ideal.mem_sup_right (annI_le_of_rAnn hK hE' ha)))
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp h1
  exact ⟨p, hp, q, hq, hpq⟩

/-- **Finiteness.** Over a left FPF, right Kasch ring there are finitely many maximal
right ideals `𝔪₁, …, 𝔪ₙ` such that every simple right module `R ⧸ 𝔪` has the annihilator of
some `R ⧸ 𝔪ᵢ`. -/
theorem exists_finite_types (hfpf : P_79.{u}.left R) (hK : P_81.right R) :
    ∃ (n : ℕ) (M : Fin n → Submodule Rᵐᵒᵖ Rᵐᵒᵖ), (∀ i, IsCoatom (M i)) ∧
      ∀ m', IsCoatom m' → ∃ i, annI {m'} = annI {M i} := by
  let Eof : Submodule Rᵐᵒᵖ Rᵐᵒᵖ → Set (Submodule Rᵐᵒᵖ Rᵐᵒᵖ) := fun m₀ =>
    {m | IsCoatom m ∧ annI {m} ≠ annI {m₀}}
  have hQ : ∀ m₀, IsCoatom m₀ → ∃ p ∈ annI (Eof m₀), ∃ q ∈ annI {m₀}, p + q = 1 :=
    fun m₀ hm₀ => exists_add_eq_one hfpf hK (Eof m₀) (fun _ h => h.1) m₀ hm₀ (fun _ h => h.2)
  let X : Set Rᵐᵒᵖ := {v | ∃ m₀, IsCoatom m₀ ∧ ∃ k ∈ annI (Eof m₀), op k = v}
  have h1 : (1 : Rᵐᵒᵖ) ∈ Submodule.span Rᵐᵒᵖ X := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Submodule.span Rᵐᵒᵖ X)
      ((Ideal.ne_top_iff_one _).mpr h)
    have hmc : IsCoatom m := Ideal.isMaximal_def.mp hm
    obtain ⟨p, hp, q, hq, hpq⟩ := hQ m hmc
    have hp' : op p ∈ m := hle (Submodule.subset_span ⟨m, hmc, p, hp, rfl⟩)
    have hq' : op q ∈ m := mem_of_mem_annI hq
    have : (1 : Rᵐᵒᵖ) ∈ m := by rw [← op_one, ← hpq, op_add]; exact m.add_mem hp' hq'
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr this)
  obtain ⟨n, c, v, hsum⟩ := Submodule.mem_span_set'.mp h1
  choose M hM k hk hkv using fun i => (v i).property
  refine ⟨n, M, hM, fun m' hm' => ?_⟩
  by_contra hnot
  push Not at hnot
  have hv : ∀ i, (v i : Rᵐᵒᵖ) • (Submodule.Quotient.mk 1 : Rᵐᵒᵖ ⧸ m') = 0 := fun i => by
    rw [← hkv i]; exact hk i m' ⟨hm', hnot i⟩ _
  have h0 : (Submodule.Quotient.mk 1 : Rᵐᵒᵖ ⧸ m') = 0 := by
    generalize (Submodule.Quotient.mk 1 : Rᵐᵒᵖ ⧸ m') = t at hv ⊢
    rw [← one_smul Rᵐᵒᵖ t, ← hsum, Finset.sum_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_eq_mul, mul_smul, hv i, smul_zero]
  rw [Submodule.Quotient.mk_eq_zero] at h0
  exact hm'.1 (Submodule.eq_top_iff'.mpr fun x => by
    simpa using m'.smul_mem x h0)

/-! ### Conclusion -/

/-- **FPF (L) ∧ Kasch (R) ⟹ semilocal**, in the form `R^op ⧸ J(R^op)` Artinian: `R^op ⧸ J`
embeds in a finite product of simple right modules (`exists_finite_types` for finiteness,
`exists_finite_ann` for the finitely many elements cutting out each annihilator). -/
theorem P_24_op (hfpf : P_79.{u}.left R) (hK : P_81.right R) : P_24 Rᵐᵒᵖ := by
  obtain ⟨n, M, hM, hall⟩ := exists_finite_types hfpf hK
  have hsimple : ∀ i, IsSimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ M i) := fun i =>
    isSimpleModule_iff_isCoatom.mpr (hM i)
  have hB : ∀ i, ∃ (k : ℕ) (s : Fin k → Rᵐᵒᵖ ⧸ M i),
      ∀ a : Rᵐᵒᵖ, (∀ j, a • s j = 0) → ∀ t : Rᵐᵒᵖ ⧸ M i, a • t = 0 := fun i => by
    obtain ⟨g₀, hg₀⟩ := exists_injective_of_P_81_right hK (Rᵐᵒᵖ ⧸ M i)
    exact exists_finite_ann hfpf _ g₀ hg₀
  choose k s hs using hB
  let Φ : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] ((p : Σ i : Fin n, Fin (k i)) → Rᵐᵒᵖ ⧸ M p.1) :=
    LinearMap.pi fun p => LinearMap.toSpanSingleton Rᵐᵒᵖ _ (s p.1 p.2)
  have hker : LinearMap.ker Φ ≤ Ring.jacobson Rᵐᵒᵖ := by
    intro a ha
    have ha' : ∀ i (t : Rᵐᵒᵖ ⧸ M i), a • t = 0 := fun i => hs i a fun j => by
      have := congrFun (LinearMap.mem_ker.mp ha) ⟨i, j⟩
      simpa [Φ] using this
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro m' hm'
    have hm'c : IsCoatom m' := Ideal.isMaximal_def.mp hm'
    obtain ⟨i, hi⟩ := hall m' hm'c
    have : unop a ∈ annI {M i} := by
      rintro _ rfl t; rw [op_unop]; exact ha' i t
    rw [← hi] at this
    simpa using mem_of_mem_annI this
  have : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ LinearMap.ker Φ) :=
    isArtinian_of_linearEquiv Φ.quotKerEquivRange.symm
  have hart : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    isArtinian_of_surjective _ (Submodule.mapQ _ _ LinearMap.id hker) (by
      intro x
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact ⟨Submodule.Quotient.mk a, rfl⟩)
  exact isArtinian_of_tower Rᵐᵒᵖ hart

/-- A left FPF ring that is right Kasch is semilocal. -/
theorem semilocal (hfpf : P_79.{u}.left R) (hK : P_81.right R) : P_24 R :=
  (P_24.symmetric_iff R).mpr (P_24_op hfpf hK)

end FPFKaschSemilocal

end DartLean
