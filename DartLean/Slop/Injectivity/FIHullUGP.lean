module

public import DartLean.Slop.Injectivity.FIInjectiveAbelianUGP
public import DartLean.Slop.Injectivity.InjectiveDirectlyFiniteStablyFinite

@[expose] public section

namespace DartLean.FIHullUGP

open QuasiContIC InjectiveStablyFinite

/-! # Unique generators from a directly finite injective hull

Isomorphic summands of a directly finite injective module have a common
complement. A projection onto the first summand can be corrected along its
kernel, using stable range one on the first summand's endomorphism ring, to
restrict to an isomorphism on the second summand.
-/

universe u

variable {R : Type u} [Ring R]
variable {E : Type u} [AddCommGroup E] [Module R E]

private theorem modDF_summand (hE : Module.Injective R E) (hDF : ModDF R E)
    {A C : Submodule R E} (hAC : IsCompl A C) : ModDF R A := by
  intro S _ ⟨σ⟩
  let f : A →ₗ[R] A := S.subtype ∘ₗ σ.toLinearMap
  have hf : Function.Injective f := S.injective_subtype.comp σ.injective
  let e := Submodule.prodEquivOfIsCompl A C hAC
  let g : Module.End R E := e.toLinearMap ∘ₗ f.prodMap LinearMap.id ∘ₗ e.symm.toLinearMap
  have hg : Function.Injective g := e.injective.comp
    ((hf.prodMap Function.injective_id).comp e.symm.injective)
  let g' := LinearEquiv.ofInjective g hg
  have hinj := injective_of_linearEquiv g' hE
  obtain ⟨K, hK⟩ := exists_isCompl_of_injective hinj
  have htop := hDF _ ⟨K, hK⟩ ⟨g'⟩
  have hsurj := LinearMap.range_eq_top.mp htop
  apply Submodule.eq_top_iff'.mpr
  intro a
  obtain ⟨x, hx⟩ := hsurj (e (a, 0))
  have he := congrArg (fun z => (e.symm z).1) hx
  have hfa : f (e.symm x).1 = a := by simpa [g] using he
  rw [← hfa]
  exact (σ (e.symm x).1).property

private theorem exists_common_complement (hE : Module.Injective R E) (hDF : ModDF R E)
    {A B C D : Submodule R E} (hAC : IsCompl A C) (hBD : IsCompl B D)
    (θ : A ≃ₗ[R] B) :
    ∃ K : Submodule R E, IsCompl A K ∧ IsCompl B K := by
  let p := A.projectionOnto C hAC
  let q := B.projectionOnto D hBD
  let x := θ.symm.toLinearMap ∘ₗ q
  let j := B.subtype ∘ₗ θ.toLinearMap
  let w : Module.End R E := 1 - A.subtype ∘ₗ p
  let a := p ∘ₗ j
  let b := x ∘ₗ w ∘ₗ j
  let t := x ∘ₗ A.subtype
  have heq : t * a + b = 1 := by
    apply LinearMap.ext
    intro z
    change x (A.subtype (p (j z))) + x (j z - A.subtype (p (j z))) = z
    rw [← map_add, add_comm _ (_ - _), sub_add_cancel]
    simp [x, q, j]
  have hDF' := modDF_summand hE hDF hAC
  have hA := injective_of_isCompl hE hAC
  have hsr := isStableRange1_of_quotient_jacobson
    (isStableRange1_of_isUnitRegular (isUnitRegular_quotient hA hDF'))
  obtain ⟨v, hv⟩ := hsr a b t heq
  let U := (LinearEquiv.ofBijective (a + v * b) ((Module.End.isUnit_iff _).1 hv))
  let r := p + v ∘ₗ x ∘ₗ w
  have hwr (z : A) : w z = 0 := by
    change (z : E) - (p z : E) = 0
    simp [p]
  have hrA (z : A) : r z = z := by
    change p z + v (x (w z)) = z
    simp [hwr, p]
  have hrB (z : A) : r (θ z : E) = U z := rfl
  let s := θ.toLinearMap ∘ₗ U.symm.toLinearMap ∘ₗ r
  have hsB (z : B) : s z = z := by
    obtain ⟨y, rfl⟩ := θ.surjective z
    change θ (U.symm (r (θ y : E))) = θ y
    rw [hrB, U.symm_apply_apply]
  have hker : LinearMap.ker s = LinearMap.ker r := by
    ext z
    exact ⟨fun hz => (θ.injective.comp U.symm.injective) (by simpa [s] using hz),
      fun hz => by simp [s, LinearMap.mem_ker.mp hz]⟩
  exact ⟨LinearMap.ker r, LinearMap.isCompl_of_proj hrA,
    hker ▸ LinearMap.isCompl_of_proj hsB⟩

private theorem exists_common_essential_complement (hE : Module.Injective R E) (hDF : ModDF R E)
    {A B : Submodule R E} (θ : A ≃ₗ[R] B) :
    ∃ K : Submodule R E, Disjoint A K ∧ Disjoint B K ∧ IsEssential (A ⊔ K) := by
  obtain ⟨A', hAA', ⟨C, hC⟩, hAhull⟩ := exists_isInjectiveHull_of_injective hE A
  obtain ⟨B', hBB', ⟨D, hD⟩, hBhull⟩ := exists_isInjectiveHull_of_injective hE B
  obtain ⟨θ', _⟩ := hAhull.linearEquiv (hBhull.comp_linearEquiv θ)
  obtain ⟨K, hKA, hKB⟩ := exists_common_complement hE hDF hC hD θ'
  refine ⟨K, hKA.disjoint.mono_left hAA'.le, hKB.disjoint.mono_left hBB'.le, ?_⟩
  rw [← isEssentialIn_top_iff, ← hKA.sup_eq_top]
  exact hAA'.sup_disjoint ⟨le_rfl, fun L hL hL0 => by rwa [inf_eq_right.mpr hL]⟩ hKA.disjoint

/-- FI-injectivity supplies the unit taking one generator to the other, once the
regular module has a directly finite injective hull. -/
theorem ugp_of_modDF {ι : R →ₗ[R] E} (hhull : IsInjectiveHull ι)
    (hDF : ModDF R E) (hFI : P_108.left R) : P_157.right R := by
  let : IsStablyFiniteRing R := isStablyFiniteRing_of_modDF hhull hDF
  apply FIAbelianUGP.exists_of_rightIdeal_eq
  rintro a b ⟨v, hv⟩ ⟨w, hw⟩
  let A : Ideal R := R ∙ b
  let B : Ideal R := R ∙ a
  let f : A →ₗ[R] B := ((LinearMap.mulRight R v) ∘ₗ A.subtype).codRestrict B (fun x => by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.property
    change (x : R) * v ∈ B
    rw [← hr, smul_eq_mul, mul_assoc, ← hv]
    exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
  let g : B →ₗ[R] A := ((LinearMap.mulRight R w) ∘ₗ B.subtype).codRestrict A (fun x => by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.property
    change (x : R) * w ∈ A
    rw [← hr, smul_eq_mul, mul_assoc, ← hw]
    exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
  let θ : A ≃ₗ[R] B :=
    { toLinearMap := f
      invFun := g
      left_inv := fun x => by
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.property
        apply Subtype.ext
        change ((x : R) * v) * w = x
        rw [← hr, smul_eq_mul, mul_assoc r b, ← hv, mul_assoc, ← hw]
      right_inv := fun x => by
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.property
        apply Subtype.ext
        change ((x : R) * w) * v = x
        rw [← hr, smul_eq_mul, mul_assoc r a, ← hw, mul_assoc, ← hv] }
  have hι := hhull.injective_map
  let eA : A ≃ₗ[R] Submodule.map ι A := A.equivMapOfInjective ι hι
  let eB : B ≃ₗ[R] Submodule.map ι B := B.equivMapOfInjective ι hι
  obtain ⟨K, hKA, hKB, hess⟩ := exists_common_essential_complement hhull.injective_module hDF
    (eA.symm.trans (θ.trans eB))
  let L : Ideal R := K.comap ι
  have hAL : Disjoint A L := by
    rw [Submodule.disjoint_def]
    intro x hx hxL
    have hz := Submodule.disjoint_def.mp hKA (ι x) (Submodule.mem_map_of_mem hx) hxL
    exact hι (by simpa using hz)
  have hBL : Disjoint B L := by
    rw [Submodule.disjoint_def]
    intro x hx hxL
    have hz := Submodule.disjoint_def.mp hKB (ι x) (Submodule.mem_map_of_mem hx) hxL
    exact hι (by simpa using hz)
  have hes : IsEssential (A ⊔ L) := by
    have h := essential_comap ι hess
    apply h.mono
    intro x hx
    change ι x ∈ Submodule.map ι A ⊔ K at hx
    obtain ⟨z, hz, k, hk, hsum⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    have hkl : x - y ∈ L := by
      change ι (x - y) ∈ K
      rw [map_sub, ← hsum, add_sub_cancel_left]
      exact hk
    exact Submodule.mem_sup.mpr ⟨y, hy, x - y, hkl, by rw [add_comm, sub_add_cancel]⟩
  obtain ⟨c, hcL, hcA⟩ := FIInjective.exists_mul_of_disjoint hFI hAL.symm
    (Submodule.fg_span_singleton b)
  let u := c * v + (1 - c)
  have hbu : b * u = a := by
    have hb := hcA b (Submodule.mem_span_singleton_self b)
    rw [show b * u = b * c * v + (b - b * c) by simp [u, mul_add, mul_sub, mul_assoc],
      hb, sub_self, add_zero, ← hv]
  have hLu (l : R) (hl : l ∈ L) : l * u = l := by
    simp [u, mul_add, mul_sub, ← mul_assoc, hcL l hl]
  have hKu : LinearMap.ker (LinearMap.mulRight R u) = ⊥ := by
    by_contra hn
    have ht := hes _ hn
    apply ht
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx.1
    have hzero : (y + z) * u = 0 := hx.2
    have hyu : y * u = y * v := by
      simp [u, mul_add, mul_sub, ← mul_assoc, hcA y hy]
    rw [add_mul, hyu, hLu z hz, add_eq_zero_iff_eq_neg] at hzero
    have hyv : y * v ∈ B := (f ⟨y, hy⟩).property
    have hz0 : z = 0 := by
      apply (Submodule.disjoint_def.mp hBL) z _ hz
      rw [← neg_eq_iff_eq_neg.mpr hzero]
      exact B.neg_mem hyv
    have hy0 : y = 0 := by
      have hh : θ ⟨y, hy⟩ = θ 0 := by
        rw [map_zero]
        apply Subtype.ext
        change y * v = 0
        simpa [hz0] using hzero
      exact congrArg Subtype.val (θ.injective hh)
    simp [hy0, hz0]
  have hleft : ∀ x : R, x * u = 0 → x * (1 : R) = 0 := fun x hx => by
    have hm : x ∈ LinearMap.ker (LinearMap.mulRight R u) := hx
    simpa [hKu] using hm
  obtain ⟨s, hs⟩ := (P_95_iff R).1 (T_160 hFI) u 1 hleft
  refine ⟨u, ⟨⟨u, s, hs.symm, mul_eq_one_symm hs.symm⟩, rfl⟩, hbu.symm⟩

end DartLean.FIHullUGP
