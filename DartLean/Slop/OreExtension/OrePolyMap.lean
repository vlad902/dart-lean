module

public import DartLean.Slop.OreExtension.OrePolyInner
public import DartLean.Slop.OreExtension.OrePolyDegree

@[expose] public section

namespace DartLean.OrePoly

universe u v

/-! # Functoriality of `k[t; σ, δ]` along compatible ring homomorphisms

If `φ : k →+* k'` satisfies `φ ∘ σ = σ' ∘ φ` and `φ ∘ δ = δ' ∘ φ`, there is a ring homomorphism
`OrePoly.mapCompat φ h : OrePoly δ →+* OrePoly δ'` with `C a ↦ C (φ a)` and `X ↦ X`
(`OrePoly.lift` of `DartLean/Slop/OreExtension/OrePolyInner.lean`).  Coefficientwise it is `φ`
(`coeff_mapCompat`); it preserves `natDegree`/`leadingCoeff` when `φ` is injective, and maps
`Ideal.span {f}` into `Ideal.span {mapCompat f}`.
-/

variable {k : Type u} [Ring k] {σ : k →+* k} {δ : OreDerivation k σ}
variable {k' : Type v} [Ring k'] {σ' : k' →+* k'} {δ' : OreDerivation k' σ'}

/-- Compatibility of a ring homomorphism with the twisting data. -/
structure MapCompat (φ : k →+* k') (δ : OreDerivation k σ) (δ' : OreDerivation k' σ') : Prop where
  σ_comm : ∀ a, φ (σ a) = σ' (φ a)
  δ_comm : ∀ a, φ (δ a) = δ' (φ a)

theorem MapCompat.comp {k'' : Type u} [Ring k''] {σ'' : k'' →+* k''} {δ'' : OreDerivation k'' σ''}
    {φ : k →+* k'} (h : MapCompat φ δ δ') {ψ : k' →+* k''} (h' : MapCompat ψ δ' δ'') :
    MapCompat (ψ.comp φ) δ δ'' :=
  ⟨fun a => by rw [RingHom.comp_apply, h.σ_comm, h'.σ_comm, RingHom.comp_apply],
   fun a => by rw [RingHom.comp_apply, h.δ_comm, h'.δ_comm, RingHom.comp_apply]⟩

theorem mapCompat_hs (φ : k →+* k') (h : MapCompat φ δ δ') (a : k) :
    X δ' * ((C δ').comp φ) a = ((C δ').comp φ) (σ a) * X δ' + ((C δ').comp φ) (δ a) := by
  simp only [RingHom.comp_apply]
  rw [X_mul_C, h.σ_comm, h.δ_comm]

/-- The induced map on Ore extensions. -/
noncomputable def mapCompat (φ : k →+* k') (h : MapCompat φ δ δ') : OrePoly δ →+* OrePoly δ' :=
  OrePoly.lift δ ((C δ').comp φ) (X δ') (mapCompat_hs φ h)

@[simp] theorem mapCompat_C (φ : k →+* k') (h : MapCompat φ δ δ') (a : k) :
    mapCompat φ h (C δ a) = C δ' (φ a) :=
  OrePoly.lift_C δ _ _ (mapCompat_hs φ h) a

@[simp] theorem mapCompat_X (φ : k →+* k') (h : MapCompat φ δ δ') :
    mapCompat φ h (X δ) = X δ' :=
  OrePoly.lift_X δ _ _ (mapCompat_hs φ h)

theorem coeff_mapCompat (φ : k →+* k') (h : MapCompat φ δ δ') (p : OrePoly δ) (n : ℕ) :
    coeff δ' (mapCompat φ h p) n = φ (coeff δ p n) := by
  induction p using induction_linear with
  | zero => rw [map_zero, coeff_zero, coeff_zero, map_zero]
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, map_add]
  | mono m a =>
      rw [monomial_eq, map_mul, map_pow, mapCompat_C, mapCompat_X, ← monomial_eq, ← monomial_eq,
        coeff_monomial, coeff_monomial]
      split_ifs <;> simp

theorem mapCompat_monomial (φ : k →+* k') (h : MapCompat φ δ δ') (n : ℕ) (a : k) :
    mapCompat φ h (monomial δ n a) = monomial δ' n (φ a) := by
  rw [monomial_eq, map_mul, map_pow, mapCompat_C, mapCompat_X, ← monomial_eq]

theorem support_mapCompat_of_injective (φ : k →+* k') (h : MapCompat φ δ δ')
    (hφ : Function.Injective φ) (p : OrePoly δ) :
    support δ' (mapCompat φ h p) = support δ p := by
  ext n
  rw [mem_support_iff, mem_support_iff, coeff_mapCompat, map_ne_zero_iff _ hφ]

theorem natDegree_mapCompat_of_injective (φ : k →+* k') (h : MapCompat φ δ δ')
    (hφ : Function.Injective φ) (p : OrePoly δ) :
    natDegree δ' (mapCompat φ h p) = natDegree δ p := by
  unfold natDegree
  rw [support_mapCompat_of_injective φ h hφ]

theorem leadingCoeff_mapCompat_of_injective (φ : k →+* k') (h : MapCompat φ δ δ')
    (hφ : Function.Injective φ) (p : OrePoly δ) :
    leadingCoeff δ' (mapCompat φ h p) = φ (leadingCoeff δ p) := by
  unfold leadingCoeff
  rw [natDegree_mapCompat_of_injective φ h hφ, coeff_mapCompat]

theorem mapCompat_injective (φ : k →+* k') (h : MapCompat φ δ δ') (hφ : Function.Injective φ) :
    Function.Injective (mapCompat φ h) := by
  intro p q hpq
  refine ext_coeff δ fun n => hφ ?_
  rw [← coeff_mapCompat φ h, hpq, coeff_mapCompat]

theorem mapCompat_mem_span (φ : k →+* k') (h : MapCompat φ δ δ') {p f : OrePoly δ}
    (hp : p ∈ Ideal.span ({f} : Set (OrePoly δ))) :
    mapCompat φ h p ∈ Ideal.span ({mapCompat φ h f} : Set (OrePoly δ')) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  exact Ideal.mem_span_singleton'.mpr ⟨mapCompat φ h c, (map_mul _ _ _).symm⟩

theorem mapCompat_comp {k'' : Type u} [Ring k''] {σ'' : k'' →+* k''} {δ'' : OreDerivation k'' σ''}
    (φ : k →+* k') (h : MapCompat φ δ δ') (ψ : k' →+* k'') (h' : MapCompat ψ δ' δ'') :
    (mapCompat ψ h').comp (mapCompat φ h) = mapCompat (ψ.comp φ) (h.comp h') := by
  refine ringHom_ext δ (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, mapCompat_C]
  · simp only [RingHom.comp_apply, mapCompat_X]

theorem MapCompat.refl : MapCompat (RingHom.id k) δ δ :=
  ⟨fun _ => RingHom.id_apply _ ▸ rfl, fun _ => rfl⟩

theorem mapCompat_id : mapCompat (RingHom.id k) (MapCompat.refl (δ := δ)) = RingHom.id (OrePoly δ) := by
  refine ringHom_ext δ (fun a => ?_) ?_
  · simp only [RingHom.id_apply, mapCompat_C]
  · simp only [RingHom.id_apply, mapCompat_X]

/-- A polynomial all of whose coefficients lie in the image of `φ` comes from `OrePoly δ`. -/
theorem exists_mapCompat_eq (φ : k →+* k') (h : MapCompat φ δ δ') (p : OrePoly δ')
    (hp : ∀ n, coeff δ' p n ∈ Set.range φ) : ∃ q : OrePoly δ, mapCompat φ h q = p := by
  choose g hg using hp
  refine ⟨∑ n ∈ support δ' p, monomial δ n (g n), ?_⟩
  rw [map_sum]
  conv_rhs => rw [eq_sum_monomial δ' p]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mapCompat_monomial, hg]

end DartLean.OrePoly
