module

public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.RingProperties.P_70.Def
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension

@[expose] public section

/-! # Heredity and extension to right fractions -/

namespace DartLean.T101483

open TauCeti CategoryTheory
open scoped Finsupp

universe u

variable {A B : Type u} [Ring A] [Ring B] (f : A →+* B)

/-- Every submodule of a projective module over a left hereditary ring is projective. -/
private theorem projective_submodule (hA : P_70.left A) {M : Type u} [AddCommGroup M]
    [Module A M] [Module.Projective A M] (L : Submodule A M) : Module.Projective A L := by
  let S : ShortComplex (ModuleCat.{u} A) :=
    ⟨ModuleCat.ofHom L.subtype, ModuleCat.ofHom L.mkQ, by ext x; simp [x.property]⟩
  have hS : S.ShortExact :=
    ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ L)
      L.injective_subtype L.mkQ_surjective
  have h₀ : HasProjectiveDimensionLT S.X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp (inferInstanceAs
      (CategoryTheory.Projective (ModuleCat.of A M)))
  have h₁ : HasProjectiveDimensionLE S.X₃ 1 :=
    (_root_.globalDimension_le_iff A 1).mp ((globalDimension_le_one_iff A).mpr hA) _
  exact (IsProjective.iff_projective (R := A) (L : Type u)).mpr
    (projective_iff_hasProjectiveDimensionLT_one.mpr (hS.hasProjectiveDimensionLT_X₁ 1 h₀ h₁))

private theorem linear_of_semilinear
    (hfrac : ∀ b : B, ∃ a s : A, IsUnit (f s) ∧ b * f s = f a)
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module B M] [Module B N]
    (g : M →+ N) (hg : ∀ a : A, ∀ x : M, g (f a • x) = f a • g x) :
    ∀ b : B, ∀ x : M, g (b • x) = b • g x := by
  intro b x
  obtain ⟨a, s, ⟨v, hv⟩, h⟩ := hfrac b
  let y : M := (↑v⁻¹ : B) • x
  have hxy : f s • y = x := by rw [← hv, show y = _ from rfl, smul_smul, Units.mul_inv, one_smul]
  calc g (b • x) = g (f a • y) := by rw [← hxy, smul_smul, h]
    _ = f a • g y := hg a y
    _ = b • g x := by rw [← h, mul_smul, ← hg, hxy]

variable {f}

private theorem hereditary_of_retract_relation_kernel
    (hA : P_70.left A)
    (hfrac : ∀ b : B, ∃ a s : A, IsUnit (f s) ∧ b * f s = f a)
    {C : Type u} [AddCommGroup C] [Module A C] [Module.Projective A C]
    (p : C →ₛₗ[f] B) (hp : Function.Surjective p)
    (r : BalancedExtension f C →ₗ[B] BalancedExtension f (LinearMap.ker p))
    (hr : r.comp (BalancedExtension.map f (LinearMap.ker p).subtype) = LinearMap.id) :
    P_70.left B := by
  classical
  let K := LinearMap.ker p
  intro I
  let L := Submodule.comap p I
  let : Module.Projective A L := projective_submodule hA L
  let toI : L →ₛₗ[f] I :=
    { toFun := fun x => ⟨p x, x.property⟩
      map_add' := fun x y => Subtype.ext (map_add p (x : C) (y : C))
      map_smul' := fun a x => Subtype.ext (map_smulₛₗ p a (x : C)) }
  have htoI : Function.Surjective toI := by
    intro y
    obtain ⟨x, hx⟩ := hp (y : B)
    exact ⟨⟨x, show p x ∈ I from hx.symm ▸ y.property⟩, Subtype.ext hx⟩
  let i : K →ₗ[A] L := Submodule.inclusion
    (show K ≤ L from fun x hx => show p x ∈ I from (LinearMap.mem_ker.mp hx).symm ▸ I.zero_mem)
  let iB := BalancedExtension.map f i
  let rL := r.comp (BalancedExtension.map f L.subtype)
  have hri (x : K) : rL (iB (BalancedExtension.tmul f 1 x)) = BalancedExtension.tmul f 1 x := by
    change r (BalancedExtension.map f L.subtype
      (BalancedExtension.map f i (BalancedExtension.tmul f 1 x))) = _
    rw [BalancedExtension.map_tmul, BalancedExtension.map_tmul]
    change r (BalancedExtension.tmul f 1 (K.subtype x)) = _
    have hh := LinearMap.congr_fun hr (BalancedExtension.tmul f 1 x)
    simpa only [LinearMap.comp_apply, BalancedExtension.map_tmul, LinearMap.id_apply] using hh
  let toIB := BalancedExtension.lift toI
  let j : L →ₛₗ[f] BalancedExtension f L :=
    (BalancedExtension.includeRight f L) - iB.comp (rL.comp (BalancedExtension.includeRight f L))
  have hj (x : K) : j (i x) = 0 := by
    simp only [j, LinearMap.sub_apply, LinearMap.comp_apply, BalancedExtension.includeRight_apply]
    rw [← BalancedExtension.map_tmul, hri, sub_self]
  have hj_eq {x y : L} (hxy : toI x = toI y) : j x = j y := by
    have hp_eq : p (x : C) = p (y : C) := congrArg Subtype.val hxy
    let k : K := ⟨(x : C) - (y : C), LinearMap.mem_ker.mpr (by rw [map_sub, hp_eq, sub_self])⟩
    have he : i k = x - y := Subtype.ext rfl
    simpa only [he, map_sub, sub_eq_zero] using hj k
  have hj_toI (x : L) : toIB (j x) = toI x := by
    simp only [j, LinearMap.sub_apply, LinearMap.comp_apply, BalancedExtension.includeRight_apply]
    rw [map_sub]
    have hz : toIB.comp iB = 0 := by
      apply BalancedExtension.hom_ext
      intro k
      change toIB (BalancedExtension.map f i (BalancedExtension.tmul f 1 k)) = 0
      rw [BalancedExtension.map_tmul, BalancedExtension.lift_tmul, one_smul]
      exact Subtype.ext k.property
    rw [show toIB (iB (rL (BalancedExtension.tmul f 1 x))) = 0 from
      LinearMap.congr_fun hz _, sub_zero, BalancedExtension.lift_tmul, one_smul]
  let lift : I → L := Function.surjInv htoI
  have hlift (z : I) : toI (lift z) = z := Function.surjInv_eq htoI z
  let h : I →+ BalancedExtension f L := {
    toFun := fun z => j (lift z)
    map_zero' := by
      have he : toI (lift 0) = toI 0 := by simp [hlift]
      rw [hj_eq he, map_zero]
    map_add' := fun x y => by
      rw [← map_add]
      apply hj_eq
      rw [map_add, hlift, hlift, hlift] }
  have hh (a : A) (x : I) : h (f a • x) = f a • h x := by
    change j (lift (f a • x)) = f a • j (lift x)
    rw [← map_smulₛₗ]
    apply hj_eq
    rw [map_smulₛₗ, hlift, hlift]
  let hB : I →ₗ[B] BalancedExtension f L :=
    { h with map_smul' := fun b x => linear_of_semilinear f hfrac h hh b x }
  refine Module.Projective.of_split hB toIB ?_
  apply LinearMap.ext
  intro x
  exact (hj_toI (lift x)).trans (hlift x)

noncomputable local instance {ι : Type u} : AddCommGroup (ι →₀ A) :=
  Finsupp.instAddCommGroup

/-- The kernel of a presentation by inverse denominators splits after extension, provided
each finite family of denominators has a common right multiple. -/
private theorem exists_retract_relation_kernel {ι : Type u} (denom : ι → A)
    (hf : Function.Injective f) (w : ι → Bˣ) (hw : ∀ i, f (denom i) = ↑(w i)⁻¹)
    (o : ι) (ho : w o = 1)
    (hcommon : ∀ F : Finset ι, ∃ t : ι,
      ∀ i ∈ F, ∃ b : A, (w i : B) = f b * (w t : B))
    (p : (ι →₀ A) →ₛₗ[f] B)
    (hp : ∀ i, p (Finsupp.single i 1) = w i) :
    ∃ r : BalancedExtension f (ι →₀ A) →ₗ[B] BalancedExtension f (LinearMap.ker p),
      r.comp (BalancedExtension.map f (LinearMap.ker p).subtype) = LinearMap.id := by
  classical
  let K := LinearMap.ker p
  let e (i : ι) : ι →₀ A := Finsupp.single i 1
  have he (i : ι) : p (e i) = w i := hp i
  let d (i : ι) : K := ⟨denom i • e i - e o, LinearMap.mem_ker.mpr (by
    rw [map_sub, map_smulₛₗ, he, he, smul_eq_mul, hw, ho, Units.val_one,
      Units.inv_mul, sub_self])⟩
  let v (i : ι) : BalancedExtension f K := (w i : B) • BalancedExtension.tmul f 1 (d i)
  let : Module A (BalancedExtension f K) := Module.compHom _ f
  let r₀ : (ι →₀ A) →ₗ[A] BalancedExtension f K := Finsupp.linearCombination A v
  have hr₀ (i : ι) : r₀ (e i) = v i := by simp [r₀, e]
  have hr₀_smul (a : A) (x : ι →₀ A) : r₀ (a • x) = f a • r₀ x := r₀.map_smul a x
  let r₁ : (ι →₀ A) →ₛₗ[f] BalancedExtension f K :=
    { r₀ with map_smul' := hr₀_smul }
  let r := BalancedExtension.lift r₁
  refine ⟨r, ?_⟩
  apply BalancedExtension.hom_ext
  intro x
  change r (BalancedExtension.map f K.subtype (BalancedExtension.tmul f 1 x)) = _
  rw [BalancedExtension.map_tmul, BalancedExtension.lift_tmul, one_smul]
  change r₀ x.val = BalancedExtension.tmul f 1 x
  obtain ⟨t, ht⟩ := hcommon x.val.support
  choose b hb using ht
  let b' (i : ι) : A := if h : i ∈ x.val.support then b i h else 0
  have hb' (i : ι) (hi : i ∈ x.val.support) : (w i : B) = f (b' i) * (w t : B) := by
    simpa only [b', dite_eq_left hi] using hb i hi
  have hcoef (i : ι) (hi : i ∈ x.val.support) : denom i * b' i = denom t := by
    apply hf
    rw [map_mul, hw, hw]
    have h := congrArg (fun z : B => (↑(w i)⁻¹ : B) * z * ↑(w t)⁻¹) (hb' i hi)
    simpa only [mul_assoc, Units.mul_inv, mul_one,
      ← mul_assoc (↑(w i)⁻¹ : B) (↑(w i) : B), Units.inv_mul, one_mul] using h.symm
  let rel (i : ι) : K := if hi : i ∈ x.val.support then
    ⟨e i - b' i • e t, LinearMap.mem_ker.mpr (by
      rw [map_sub, map_smulₛₗ, he, he, smul_eq_mul, hb' i hi, sub_self])⟩
    else 0
  have hrel (i : ι) (hi : i ∈ x.val.support) :
      denom i • rel i = d i - d t := by
    apply Subtype.ext
    change denom i • ((rel i : K) : ι →₀ A) =
      (denom i • e i - e o) - (denom t • e t - e o)
    simp only [rel, dite_eq_left hi]
    rw [smul_sub, smul_smul, hcoef i hi]
    abel
  have hrel_tmul (i : ι) (hi : i ∈ x.val.support) :
      BalancedExtension.tmul f 1 (rel i) =
        v i - f (b' i) • v t := by
    have h := congrArg (BalancedExtension.tmul f 1) (hrel i hi)
    have hx := congrArg ((w i : B) • ·) h
    rw [BalancedExtension.tmul_smul, one_mul, BalancedExtension.smul_tmul,
      hw, Units.mul_inv] at hx
    have hsub : BalancedExtension.tmul f 1 (d i - d t) =
        BalancedExtension.tmul f 1 (d i) - BalancedExtension.tmul f 1 (d t) := by
      simpa only [BalancedExtension.includeRight_apply] using
        (BalancedExtension.includeRight f K).map_sub (d i) (d t)
    rw [hsub, smul_sub] at hx
    change BalancedExtension.tmul f 1 (rel i) =
      v i - (w i : B) • BalancedExtension.tmul f 1 (d t) at hx
    rw [hb' i hi, mul_smul] at hx
    exact hx
  have hxsum : (∑ i ∈ x.val.support, x.val i • e i) = x.val := by
    ext j
    simpa only [e, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using
      congrArg (fun z : ι →₀ A => z j) (Finsupp.sum_single x.val)
  have hsum : ∑ i ∈ x.val.support, x.val i * b' i = 0 := by
    apply hf
    rw [map_sum, map_zero]
    have h := congrArg p hxsum
    rw [map_sum, show p x.val = 0 from x.property] at h
    have hmap : ∀ i ∈ x.val.support, p (x.val i • e i) =
        f (x.val i * b' i) * (w t : B) := by
      intro i hi
      rw [map_smulₛₗ, smul_eq_mul, he, hb' i hi, map_mul, mul_assoc]
    rw [Finset.sum_congr rfl hmap, ← Finset.sum_mul] at h
    exact (Units.mul_left_inj (w t)).mp (by simpa only [zero_mul] using h)
  have hxrel : ∑ i ∈ x.val.support, x.val i • rel i = x := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    have hmap : ∀ i ∈ x.val.support,
        x.val i • ((rel i : K) : ι →₀ A) =
          x.val i • e i - (x.val i * b' i) • e t := by
      intro i hi
      simp only [rel, dite_eq_left hi]
      rw [smul_sub, smul_smul]
    rw [Finset.sum_congr rfl hmap, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum,
      zero_smul, sub_zero, hxsum]
  conv_lhs => rw [← hxsum, map_sum]
  simp only [hr₀_smul, hr₀]
  conv_rhs => rw [← hxrel]
  rw [← BalancedExtension.includeRight_apply]
  rw [map_sum]
  simp only [map_smulₛₗ, BalancedExtension.includeRight_apply]
  have hmap : ∀ i ∈ x.val.support,
      f (x.val i) • BalancedExtension.tmul f 1 (rel i) =
        f (x.val i) • v i - f (x.val i * b' i) • v t := by
    intro i hi
    rw [hrel_tmul i hi, smul_sub, map_mul]
    simp only [mul_smul]
  rw [Finset.sum_congr rfl hmap, Finset.sum_sub_distrib, ← Finset.sum_smul, ← map_sum,
    hsum, map_zero, zero_smul, sub_zero]

/-- Left heredity descends along an injective right Ore localization.  The
argument uses the free presentation by inverse denominators and the explicit
retraction on its kernel after extension of scalars. -/
theorem hereditary_of_right_fractions (hA : P_70.left A) (hf : Function.Injective f)
    (S : Submonoid A) (hu : ∀ s : S, IsUnit (f s))
    (hfrac : ∀ b : B, ∃ a : A, ∃ s : S, b * f s = f a)
    (hore : ∀ s t : S, ∃ u : S, ∃ v : A, (s : A) * u = t * v) :
    P_70.left B := by
  classical
  let w (s : S) : Bˣ := ((hu s).unit)⁻¹
  have hw (s : S) : f s = ↑(w s)⁻¹ := ((hu s).unit_spec).symm
  have ho : w 1 = 1 := by
    apply Units.ext
    have h : (↑(w 1)⁻¹ : B) = 1 := by rw [← hw]; exact map_one f
    have hh := Units.inv_mul (w 1)
    rwa [h, one_mul] at hh
  have hcommon : ∀ F : Finset S, ∃ t : S, ∀ s ∈ F, ∃ a : A, (s : A) * a = t := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert s F hs ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨u, v, huv⟩ := hore s t
      refine ⟨s * u, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨u, rfl⟩
      · obtain ⟨a, ha⟩ := ht i hi
        exact ⟨a * v, by rw [← mul_assoc, ha, ← huv]; rfl⟩
  have hcommon' (F : Finset S) : ∃ t : S, ∀ s ∈ F, ∃ a : A,
      (w s : B) = f a * (w t : B) := by
    obtain ⟨t, ht⟩ := hcommon F
    refine ⟨t, fun s hs => ?_⟩
    obtain ⟨a, ha⟩ := ht s hs
    have h := congrArg f ha
    rw [map_mul, hw, hw] at h
    refine ⟨a, ?_⟩
    have hh := congrArg (fun b : B => (w s : B) * b * (w t : B)) h
    simpa only [← mul_assoc, Units.mul_inv, Units.inv_mul, one_mul, mul_one,
      mul_assoc (w s : B) (↑(w t)⁻¹ : B) (w t : B)] using hh.symm
  let : Module A B := Module.compHom B f
  let p₀ : (S →₀ A) →ₗ[A] B := Finsupp.linearCombination A fun s => (w s : B)
  let p : (S →₀ A) →ₛₗ[f] B :=
    { p₀ with map_smul' := fun a x => p₀.map_smul a x }
  have hp (s : S) : p (Finsupp.single s 1) = w s := by
    change p₀ (Finsupp.single s 1) = w s
    simp [p₀]
  have hsurj : Function.Surjective p := by
    intro b
    obtain ⟨a, s, hs⟩ := hfrac b
    refine ⟨a • Finsupp.single s 1, ?_⟩
    have h := congrArg (· * (w s : B)) hs
    rw [hw, mul_assoc, Units.inv_mul, mul_one] at h
    rw [map_smulₛₗ, hp]
    exact h.symm
  obtain ⟨r, hr⟩ := exists_retract_relation_kernel (Subtype.val : S → A)
    hf w hw 1 ho hcommon' p hp
  exact hereditary_of_retract_relation_kernel hA
    (fun b => by obtain ⟨a, s, hs⟩ := hfrac b; exact ⟨a, s, hu s, hs⟩) p hsurj r hr

end DartLean.T101483
