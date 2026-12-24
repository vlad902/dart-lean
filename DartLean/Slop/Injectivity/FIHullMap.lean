module

public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.Matroid.Init

@[expose] public section

/-! # The ring map into the injective hull endomorphism quotient

In a left FI-injective ring, Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 5.14,
identifies the Jacobson radical with the left singular ideal. Extending right
multiplications gives an embedding of the opposite semiprimitive quotient. -/

namespace DartLean.BilateralFI

open MulOpposite

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E] {ι : R →ₗ[R] E}

local notation "A" => Module.End R E
local notation "Δ" => QCNonIBN.singularIdeal R E
local notation "Q" => (A ⧸ Δ)
local notation "π" => Ideal.Quotient.mk Δ

/-- An extension of right multiplication to the injective hull. -/
noncomputable def extendEnd (hhull : IsInjectiveHull ι) (r : R) : A :=
  Classical.choose (hhull.injective_module.out ι hhull.injective_map
    (ι ∘ₗ LinearMap.mulRight R r))

theorem extendEnd_apply (hhull : IsInjectiveHull ι) (r x : R) :
    extendEnd hhull r (ι x) = ι (x * r) :=
  Classical.choose_spec (hhull.injective_module.out ι hhull.injective_map
    (ι ∘ₗ LinearMap.mulRight R r)) x

private theorem eq_quotient_of_agree (hhull : IsInjectiveHull ι) {f g : A}
    (h : ∀ x, f (ι x) = g (ι x)) : π f = π g := by
  apply Ideal.Quotient.eq.mpr
  apply QCNonIBN.mem_singularIdeal_of_comp_zero hhull.injective_map hhull.essential_range
  intro x
  simp [h x]

noncomputable def intoOpposite (hhull : IsInjectiveHull ι) : R →+* Qᵐᵒᵖ where
  toFun r := op (π (extendEnd hhull r))
  map_one' := by
    change op (π (extendEnd hhull 1)) = op 1
    rw [← map_one π]
    exact congrArg op (eq_quotient_of_agree hhull (by simp [extendEnd_apply]))
  map_mul' r s := by
    change op (π (extendEnd hhull (r * s))) =
      op (π (extendEnd hhull s) * π (extendEnd hhull r))
    rw [← map_mul]
    exact congrArg op (eq_quotient_of_agree hhull (by
      simp [extendEnd_apply, mul_assoc]))
  map_zero' := by
    change op (π (extendEnd hhull 0)) = op 0
    rw [← map_zero π]
    exact congrArg op (eq_quotient_of_agree hhull (by simp [extendEnd_apply]))
  map_add' r s := by
    change op (π (extendEnd hhull (r + s))) =
      op (π (extendEnd hhull r) + π (extendEnd hhull s))
    rw [← map_add]
    exact congrArg op (eq_quotient_of_agree hhull (by simp [extendEnd_apply, mul_add]))

private theorem intoOpposite_eq_zero_iff (hFI : P_108.left R) (hhull : IsInjectiveHull ι)
    (r : R) : intoOpposite hhull r = 0 ↔ r ∈ Ring.jacobson R := by
  change op (π (extendEnd hhull r)) = op 0 ↔ _
  rw [op_inj, Ideal.Quotient.eq_zero_iff_mem]
  change extendEnd hhull r ∈ Δ ↔ r ∈ (Ring.jacobson R : Set R)
  rw [← singularIdeal_eq_jacobson_of_pInjective (T_160 hFI),
    SetLike.mem_coe, mem_singularIdeal]
  have hker : LinearMap.ker (LinearMap.mulRight R r) = leftAnnihilator ({r} : Set R) := by
    ext x; exact mem_leftAnnihilator_singleton.symm
  constructor
  · intro hn
    rw [← hker]
    have h := essential_comap ι (QCNonIBN.mem_singularIdeal.mp hn)
    convert h using 1
    ext x
    change x * r = 0 ↔ extendEnd hhull r (ι x) = 0
    rw [extendEnd_apply, map_eq_zero_iff ι hhull.injective_map]
  · intro hn
    exact QCNonIBN.mem_singularIdeal_of_comp hhull.injective_map hhull.essential_range
      (extendEnd_apply hhull r) (hker.symm ▸ hn)

noncomputable def oppositeLift (hFI : P_108.left R) (hhull : IsInjectiveHull ι) :
    (R ⧸ Ring.jacobson R) →+* Qᵐᵒᵖ :=
  Ideal.Quotient.lift _ (intoOpposite hhull) (by
    intro r hr
    exact (intoOpposite_eq_zero_iff hFI hhull r).2 hr)

/-- Extending right multiplications embeds the opposite of the semiprimitive quotient into the
endomorphism quotient of the injective hull. -/
noncomputable def hullMap (hFI : P_108.left R) (hhull : IsInjectiveHull ι) :
    (R ⧸ Ring.jacobson R)ᵐᵒᵖ →+* Q where
  toFun x := (oppositeLift hFI hhull x.unop).unop
  map_one' := congrArg unop (map_one (oppositeLift hFI hhull))
  map_zero' := congrArg unop (map_zero (oppositeLift hFI hhull))
  map_mul' x y := congrArg unop (map_mul (oppositeLift hFI hhull) y.unop x.unop)
  map_add' x y := congrArg unop (map_add (oppositeLift hFI hhull) x.unop y.unop)

theorem hullMap_mk (hFI : P_108.left R) (hhull : IsInjectiveHull ι) (r : R) :
    hullMap hFI hhull (op ((Ideal.Quotient.mk _) r)) = π (extendEnd hhull r) := rfl

theorem hullMap_injective (hFI : P_108.left R) (hhull : IsInjectiveHull ι) :
    Function.Injective (hullMap hFI hhull) := by
  have hi : Function.Injective (oppositeLift hFI hhull) :=
    RingHom.lift_injective_of_ker_le_ideal _ _
      (fun r hr => (intoOpposite_eq_zero_iff hFI hhull r).1 hr)
  exact unop_injective.comp (hi.comp unop_injective)


private theorem capture_of_fixes (hFI : P_108.left R) (hhull : IsInjectiveHull ι)
    {P : Ideal R} {D : Submodule R E} (hP : P.FG) (hess : IsEssentialIn (Submodule.map ι P) D)
    {f : A} (hf : LinearMap.range f ≤ D) (hfix : ∀ x ∈ P, f (ι x) = ι x) :
    π f ∈ Set.range (hullMap hFI hhull) := by
  let K : Ideal R := (Submodule.map ι P).comap (f ∘ₗ ι)
  have hK : IsEssential (Submodule.map ι K) := by
    have hmap : Submodule.map ι K = (Submodule.map ι P).comap f ⊓ LinearMap.range ι := by
      change Submodule.map ι ((Submodule.map ι P).comap (f ∘ₗ ι)) = _
      rw [Submodule.comap_comp, Submodule.map_comap_eq, inf_comm]
    rw [hmap]
    exact essential_inf (isEssential_comap_of_isEssentialIn f hess
      (fun x => hf (LinearMap.mem_range_self f x))) hhull.essential_range
  let eqv := LinearEquiv.ofInjective ι hhull.injective_map
  let g : K →ₗ[R] R := eqv.symm.toLinearMap.comp
    ((f ∘ₗ ι ∘ₗ K.subtype).codRestrict (LinearMap.range ι) fun x =>
      LinearMap.map_le_range x.property)
  have hg (x : K) : ι (g x) = f (ι x) := congrArg Subtype.val
    (eqv.apply_symm_apply ⟨f (ι x), LinearMap.map_le_range x.property⟩)
  have hrange : LinearMap.range g = P := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp x.property
      rw [← hhull.injective_map (heq.trans (hg x).symm)]
      exact hy
    · intro x hx
      have hxK : x ∈ K := by
        change f (ι x) ∈ Submodule.map ι P
        rw [hfix x hx]
        exact Submodule.mem_map_of_mem hx
      exact ⟨⟨x, hxK⟩, hhull.injective_map ((hg ⟨x, hxK⟩).trans (hfix x hx))⟩
  have hext := hFI K g (hrange.symm ▸ hP)
  obtain ⟨G, hG⟩ := hext
  refine ⟨op ((Ideal.Quotient.mk _) (G 1)), ?_⟩
  rw [hullMap_mk]
  apply Ideal.Quotient.eq.mpr
  apply QCNonIBN.mem_singularIdeal.mpr
  refine hK.mono ?_
  rintro _ ⟨x, hx, rfl⟩
  change extendEnd hhull (G 1) (ι x) - f (ι x) = 0
  have hGx : G x = x * G 1 := by
    simpa using G.map_smul x (1 : R)
  rw [extendEnd_apply, ← hGx, hG x hx, hg ⟨x, hx⟩, sub_self]

private theorem fixes_image {P : Ideal R} {D : Submodule R E} {p : A}
    (hess : IsEssentialIn (Submodule.map ι P) D) (hp : LinearMap.range p = D)
    (hp2 : IsIdempotentElem p) (x : R) (hx : x ∈ P) : p (ι x) = ι x := by
  have hm : ι x ∈ LinearMap.range p := hp ▸ hess.le (Submodule.mem_map_of_mem hx)
  obtain ⟨y, hy⟩ := hm
  rw [← hy]
  exact congrArg (fun q : A => q y) hp2.eq

/-- The projection onto the hull of a finitely generated left ideal comes from a ring element
modulo the endomorphism radical. -/
theorem capture_projection (hFI : P_108.left R) (hhull : IsInjectiveHull ι)
    {P : Ideal R} {D : Submodule R E} {p : A}
    (hP : P.FG) (hess : IsEssentialIn (Submodule.map ι P) D)
    (hp : LinearMap.range p = D) (hp2 : IsIdempotentElem p) :
    π p ∈ Set.range (hullMap hFI hhull) :=
  capture_of_fixes hFI hhull hP hess hp.le (fixes_image hess hp hp2)

/-- The off-diagonal maps with image in the hull of a finitely generated left ideal come from
ring elements modulo the endomorphism radical. -/
theorem capture_offDiagonal (hFI : P_108.left R) (hhull : IsInjectiveHull ι)
    {P : Ideal R} {D : Submodule R E} {p : A}
    (hP : P.FG) (hess : IsEssentialIn (Submodule.map ι P) D)
    (hp : LinearMap.range p = D) (hp2 : IsIdempotentElem p) (a : A) :
    π (p * a * (1 - p)) ∈ Set.range (hullMap hFI hhull) := by
  let q := p * a * (1 - p)
  have hrange : LinearMap.range (p + q) ≤ D := by
    rintro _ ⟨x, rfl⟩
    rw [← hp]
    exact ⟨x + a ((1 - p) x), by simp [q]⟩
  have hfix (x : R) (hx : x ∈ P) : (p + q) (ι x) = ι x := by
    have hpfix := fixes_image hess hp hp2 x hx
    simp [q, hpfix]
  obtain ⟨r, hr⟩ := capture_of_fixes hFI hhull hP hess hrange hfix
  obtain ⟨s, hs⟩ := capture_projection hFI hhull hP hess hp hp2
  exact ⟨r - s, by rw [map_sub, hr, hs, map_add, add_sub_cancel_left]⟩

end DartLean.BilateralFI
