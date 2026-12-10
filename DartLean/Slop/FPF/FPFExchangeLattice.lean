module

public import DartLean.Slop.Modules.Schanuel
public import DartLean.Slop.Regular.StableRangeMatrix
public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.RingProperties.P_27.Def
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Module.LinearMap.End
public import TauCeti.Algebra.Ring.Units
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import DartLean.Slop.Matrix.CornerMorita
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

/-! # Lattices and principal ideals over exchange rings -/

/-! ## Finite lattices containing a common denominator

Over a subring of an overring, assume every finitely generated left ideal containing
an overring unit is principal with an overring unit as generator. A finitely generated
submodule of a finite free module that contains all coordinatewise multiples of a
single overring unit is then free of the same rank.
-/

section

namespace DartLean.FPFExchangeLattice

universe u

variable {O A : Type u} [Ring O] [Ring A]

/-- A finitely generated lattice containing a common denominator is free of full rank. -/
theorem exists_equiv_of_contains (f : O →+* A) (hf : Function.Injective f)
    (hprincipal : ∀ J : Ideal O, J.FG → (∃ c ∈ J, IsUnit (f c)) →
      ∃ d : O, IsUnit (f d) ∧ J = Ideal.span {d})
    {n : ℕ} (L : Submodule O (Fin n → O)) (hL : L.FG)
    {c : O} (hc : IsUnit (f c)) (hcontains : ∀ x : Fin n → O, (fun i => x i * c) ∈ L) :
    Nonempty (L ≃ₗ[O] (Fin n → O)) := by
  induction n with
  | zero =>
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  | succ n ih =>
    let J : Ideal O := L.map (LinearMap.proj (0 : Fin (n + 1)))
    let p : L →ₗ[O] J := ((LinearMap.proj (0 : Fin (n + 1))) ∘ₗ L.subtype).codRestrict J
      fun x => ⟨x, x.property, rfl⟩
    have hp : Function.Surjective p := fun x => by
      obtain ⟨y, hy, hxy⟩ := x.property
      exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
    have hcJ : c ∈ J := ⟨fun _ => 1 * c, hcontains _, one_mul c⟩
    obtain ⟨d, hd, hJ⟩ := hprincipal J (hL.map _) ⟨c, hcJ, hc⟩
    have hdJ : d ∈ J := hJ ▸ Ideal.mem_span_singleton_self d
    let m : O →ₗ[O] J := (LinearMap.mulRight O d).codRestrict J fun x => J.mul_mem_left x hdJ
    have hm : Function.Bijective m := by
      constructor
      · intro x y hxy
        have h : x * d = y * d := congrArg Subtype.val hxy
        apply hf
        exact hd.mul_left_inj.mp (by simpa only [map_mul] using congrArg f h)
      · intro x
        have hx : x.val ∈ Ideal.span {d} :=
          Eq.mp (congrArg (fun I : Ideal O => x.val ∈ I) hJ) x.property
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx
        exact ⟨a, Subtype.ext ha⟩
    let eJ : O ≃ₗ[O] J := LinearEquiv.ofBijective m hm
    have : Module.Projective O J := Module.Projective.of_equiv eJ
    obtain ⟨e⟩ := Schanuel.nonempty_equiv_ker_prod p hp
    let K := LinearMap.ker p
    have : Module.Finite O L := Module.Finite.of_fg hL
    have : Module.Finite O K := by
      apply Module.Finite.of_surjective ((LinearMap.fst O K J) ∘ₗ e.toLinearMap)
      intro x
      exact ⟨e.symm (x, 0), by simp⟩
    let g : K →ₗ[O] (Fin n → O) := LinearMap.pi fun i =>
      (LinearMap.proj i.succ) ∘ₗ L.subtype ∘ₗ K.subtype
    have hg : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun j => congrFun hxy j) i
      have hx := LinearMap.mem_ker.mp x.property
      have hy := LinearMap.mem_ker.mp y.property
      exact (congrArg Subtype.val hx).trans (congrArg Subtype.val hy).symm
    let T := LinearMap.range g
    have hT : T.FG := by
      simpa only [Submodule.map_top] using (Module.Finite.fg_top (R := O) (M := K)).map g
    have hTc (x : Fin n → O) : (fun i => x i * c) ∈ T := by
      let y : Fin (n + 1) → O := fun i => (Fin.cons (α := fun _ => O) 0 x i) * c
      let z : L := ⟨y, hcontains _⟩
      have hz : z ∈ K := by
        apply LinearMap.mem_ker.mpr
        apply Subtype.ext
        change y 0 = 0
        simp [y]
      exact ⟨⟨z, hz⟩, by ext i; simp [g, z, y]⟩
    obtain ⟨eT⟩ := ih T hT hTc
    let eK : K ≃ₗ[O] (Fin n → O) := (LinearEquiv.ofInjective g hg).trans eT
    let eO : ((Fin n → O) × O) ≃ₗ[O] (Fin (n + 1) → O) :=
      (LinearEquiv.prodComm _ _ _).trans
        ((LinearEquiv.piOptionEquivProd _).symm.trans
          (LinearEquiv.piCongrLeft O (fun _ => O) (finSuccEquiv n)).symm)
    exact ⟨e.trans ((eK.prodCongr eJ.symm).trans eO)⟩

private theorem regUReg_of_stableRange (hsr : IsStableRange1 O) : P158.RegUReg O := by
  rintro a ⟨b, hb⟩
  let e := b * a
  obtain ⟨y, u, hu⟩ := hsr a (1 - e) b (add_sub_cancel _ _)
  have he : e * e = e := by
    calc e * e = b * (a * b * a) := by simp [e, mul_assoc]
      _ = e := by rw [hb]
  have hae : a * e = a := by rw [← mul_assoc]; exact hb
  have hue : (u : O) * e = a := by
    rw [hu, add_mul, hae, mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero, add_zero]
  have h := congrArg (fun x : O => (↑u⁻¹ : O) * x) hue
  have h' : (↑u⁻¹ : O) * a = e := by simpa [← mul_assoc] using h.symm
  exact ⟨u⁻¹, by rw [mul_assoc, h', hae]⟩

/-- Cancellation against a common summand in a finite free module over a stable-range-one ring. -/
theorem cancel_over_free (hsr : IsStableRange1 O) {C P G : Type u}
    [AddCommGroup C] [Module O C] [AddCommGroup P] [Module O P]
    [AddCommGroup G] [Module O G] {n : ℕ}
    (e₁ : (C × P) ≃ₗ[O] (Fin n → O)) (e₂ : (C × G) ≃ₗ[O] (Fin n → O)) :
    Nonempty (P ≃ₗ[O] G) := by
  let F := Fin n → O
  let φ : Module.End O F ≃+* Matrix (Fin n) (Fin n) Oᵐᵒᵖ :=
    (endVecRingEquivMatrixEnd (Fin n) O O).trans
      ((AlgEquiv.moduleEndSelf (R := ℤ) (A := O)).symm.toRingEquiv.mapMatrix)
  have hsrφ : IsStableRange1 (Module.End O F) :=
    P_27.well_defined φ.symm (VasersteinMatrix.isStableRange1_matrix (P_27.symmetric hsr) n)
  have hic := (regUReg_of_stableRange hsrφ).icMod
  let f₁ := e₁.toLinearMap ∘ₗ LinearMap.inl O C P
  let g₁ := e₁.toLinearMap ∘ₗ LinearMap.inr O C P
  let f₂ := e₂.toLinearMap ∘ₗ LinearMap.inl O C G
  let g₂ := e₂.toLinearMap ∘ₗ LinearMap.inr O C G
  have h₁ : IsCompl (LinearMap.range f₁) (LinearMap.range g₁) := by
    simpa [f₁, g₁, LinearMap.range_comp] using
      (Submodule.isCompl_map e₁) (LinearMap.isCompl_range_inl_inr (R := O) (M := C) (M₂ := P))
  have h₂ : IsCompl (LinearMap.range f₂) (LinearMap.range g₂) := by
    simpa [f₂, g₂, LinearMap.range_comp] using
      (Submodule.isCompl_map e₂) (LinearMap.isCompl_range_inl_inr (R := O) (M := C) (M₂ := G))
  let p₁ := LinearEquiv.ofInjective f₁ (e₁.injective.comp LinearMap.inl_injective)
  let p₂ := LinearEquiv.ofInjective f₂ (e₂.injective.comp LinearMap.inl_injective)
  let q₁ := LinearEquiv.ofInjective g₁ (e₁.injective.comp LinearMap.inr_injective)
  let q₂ := LinearEquiv.ofInjective g₂ (e₂.injective.comp LinearMap.inr_injective)
  obtain ⟨g⟩ := hic _ _ _ _ h₁ h₂ ⟨p₁.symm.trans p₂⟩
  exact ⟨q₁.trans (g.trans q₂.symm)⟩

private theorem left_denominator_of_right (f : O →+* A) (hf : Function.Injective f)
    (hsr : IsStableRange1 O)
    (hprincipal : ∀ J : Ideal O, J.FG → (∃ c ∈ J, IsUnit (f c)) →
      ∃ d : O, IsUnit (f d) ∧ J = Ideal.span {d})
    {x : A} {s b : O} (hs : IsUnit (f s)) (hb : f b = x * f s) :
    ∃ (t a : O), IsUnit (f t) ∧ f a = f t * x := by
  let J := Ideal.span ({s, b} : Set O)
  have hsJ : s ∈ J := Ideal.subset_span (by simp)
  have hbJ : b ∈ J := Ideal.subset_span (by simp)
  have hJ : J.FG := Submodule.fg_span (by simp [Set.finite_insert])
  obtain ⟨d, hd, hspan⟩ := hprincipal J hJ ⟨s, hsJ, hs⟩
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (hspan ▸ hsJ)
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp (hspan ▸ hbJ)
  have hdJ : d ∈ J := hspan ▸ Ideal.mem_span_singleton_self d
  obtain ⟨y, z, hyz⟩ := Ideal.mem_span_pair.mp hdJ
  have huv : y * u + z * v = 1 := by
    apply hf
    apply hd.mul_left_inj.mp
    rw [← map_mul, ← map_mul, add_mul, mul_assoc y, mul_assoc z, hu, hv, hyz, one_mul]
  have hfu : IsUnit (f u) := by
    obtain ⟨D, hD⟩ := hd
    have hu' : f u = f s * (↑D⁻¹ : A) := by
      rw [← hu, map_mul, ← hD, mul_assoc, Units.mul_inv, mul_one]
    rw [hu']
    exact hs.mul D⁻¹.isUnit
  obtain ⟨k, hk⟩ := hsr u (z * v) y huv
  let w := k * z
  have hw : IsUnit (u + w * v) := by simpa [w, mul_assoc] using hk
  obtain ⟨U, hU⟩ := hw
  let a := v * (↑U⁻¹ : O)
  let t := 1 - a * w
  have haU : a * (U : O) = v := by simp [a, mul_assoc]
  have htu : t * v = a * u := by
    calc t * v = v - a * (w * v) := by simp [t, sub_mul, mul_assoc]
      _ = a * ((U : O) - w * v) := by rw [mul_sub, haU]
      _ = a * u := by rw [hU, add_sub_cancel_right]
  have hUa : u * (↑U⁻¹ : O) = 1 - w * a := by
    apply eq_sub_of_add_eq
    change u * (↑U⁻¹ : O) + w * (v * (↑U⁻¹ : O)) = 1
    rw [← mul_assoc w, ← add_mul, ← hU, Units.mul_inv]
  have ht : IsUnit (f t) := by
    simp only [t, map_sub, map_one, map_mul]
    apply TauCeti.isUnit_one_sub_mul_comm.mpr
    rw [← map_mul, ← map_one f, ← map_sub, ← hUa, map_mul]
    exact hfu.mul (U⁻¹.isUnit.map f)
  refine ⟨t, a, ht, ?_⟩
  apply hs.mul_left_inj.mp
  rw [← map_mul, ← hu, ← mul_assoc, ← htu, mul_assoc, hv, map_mul, hb, mul_assoc, hu]

/-- Overring elements with right denominators also have common left denominators
when full left ideals are principal and the subring has stable range one. -/
theorem exists_left_denominators (f : O →+* A) (hf : Function.Injective f)
    (hsr : IsStableRange1 O)
    (hprincipal : ∀ J : Ideal O, J.FG → (∃ c ∈ J, IsUnit (f c)) →
      ∃ d : O, IsUnit (f d) ∧ J = Ideal.span {d})
    (hright : ∀ x : A, ∃ (s b : O), IsUnit (f s) ∧ f b = x * f s)
    {ι : Type} [Finite ι] (g : ι → A) :
    ∃ c : O, IsUnit (f c) ∧ ∃ v : ι → O, ∀ i, f (v i) = f c * g i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hd (F : Finset ι) : ∃ c : O, IsUnit (f c) ∧
      ∀ i ∈ F, ∃ v : O, f v = f c * g i := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | insert i F _ ih =>
      obtain ⟨c, hc, hF⟩ := ih
      obtain ⟨s, b, hs, hb⟩ := hright (f c * g i)
      obtain ⟨t, a, ht, ha⟩ := left_denominator_of_right f hf hsr hprincipal hs hb
      refine ⟨t * c, by simpa only [map_mul] using ht.mul hc, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨a, by rw [ha, map_mul, mul_assoc]⟩
      · obtain ⟨v, hv⟩ := hF j hj
        exact ⟨t * v, by rw [map_mul, map_mul, hv, mul_assoc]⟩
  obtain ⟨c, hc, hh⟩ := hd Finset.univ
  choose v hv using fun i => hh i (Finset.mem_univ _)
  exact ⟨c, hc, v, hv⟩

end DartLean.FPFExchangeLattice

end

/-! ## Scaling fractional generators -/

section

namespace DartLean.FPFExchangeLattice

variable {O A : Type*} [Ring O] [Ring A]

/-- If every finitely generated fractional left ideal containing 1 is generated by
an overring unit, the same principality holds for finitely generated left ideals
containing an overring unit. Scale the chosen generators by that unit's inverse. -/
theorem exists_principal_of_fractional_generator (f : O →+* A) (hf : Function.Injective f)
    (hgen : ∀ (I : Type) [Fintype I] (x : I → A),
      ∃ v : A, IsUnit v ∧ (∃ a : Option I → O, v = ∑ i, f (a i) * i.elim 1 x) ∧
        ∀ j : Option I, ∃ t : O, f t * v = j.elim 1 x)
    {L : Ideal O} (hL : L.FG) (hunit : ∃ s ∈ L, IsUnit (f s)) :
    ∃ d : O, L = Ideal.span {d} ∧ IsUnit (f d) := by
  classical
  obtain ⟨s, hs, ⟨u, hu⟩⟩ := hunit
  obtain ⟨F, hF⟩ := hL
  let e := Fintype.equivFin (↥F)
  let x : Fin F.card → O := fun i => (e.symm (Fin.cast (Fintype.card_coe F).symm i)).val
  have hxF : Set.range x = (F : Set O) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm (Fin.cast (Fintype.card_coe F).symm i)).property
    · intro hy
      exact ⟨Fin.cast (Fintype.card_coe F) (e ⟨y, hy⟩), by simp [x]⟩
  let g : Option (Fin F.card) → O := fun i => i.elim s x
  let y (i : Fin F.card) := f (x i) * (↑u⁻¹ : A)
  obtain ⟨v, hv, ⟨a, ha⟩, hmul⟩ := hgen (Fin F.card) y
  let d := ∑ i, a i * g i
  have hback (i : Option (Fin F.card)) : i.elim 1 y * (u : A) = f (g i) := by
    cases i with
    | none => simpa [g] using hu
    | some i => simp [g, y, mul_assoc]
  have hfd : f d = v * (u : A) := by
    rw [ha, Finset.sum_mul, show d = ∑ i, a i * g i from rfl, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc, hback]
  have hdL : d ∈ L := by
    apply sum_mem
    intro i _
    apply L.mul_mem_left
    cases i with
    | none => exact hs
    | some i =>
      have hxi : x i ∈ (F : Set O) := hxF ▸ Set.mem_range_self i
      exact hF ▸ Ideal.subset_span hxi
  refine ⟨d, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem L).mpr hdL),
    hfd.symm ▸ hv.mul u.isUnit⟩
  rw [← hF, ← hxF, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨t, ht⟩ := hmul (some i)
  have heq : t * d = x i := hf (by
    rw [map_mul, hfd, ← mul_assoc, ht]
    exact hback (some i))
  exact Ideal.mem_span_singleton'.mpr ⟨t, heq⟩

end DartLean.FPFExchangeLattice

end

/-! ## Principal ideals containing an overring unit

The full-idempotent corner identifies the regular module with a summand of a
finite free corner module. Under the denominator hypothesis, the corner part
of the given ideal, with the same complement, is a full lattice in that free
module. A corner-module isomorphism then lifts by full faithfulness.
-/

section

namespace DartLean.FPFExchangeLattice

open CategoryTheory

universe u

variable {T B : Type u} [Ring T] [Ring B]

private def dualInclusion {e : T} (he : IsIdempotentElem e) {n : ℕ} (a : Fin n → T) :
    ↥(Corner.sub he T) →ₗ[he.Corner] (Fin n → he.Corner) where
  toFun x i := ⟨x.val * a i * e, (Subsemigroup.mem_corner_iff he).2
    ⟨by rw [← mul_assoc, ← mul_assoc, show e * x.val = x.val from x.property],
      by rw [mul_assoc, he.eq]⟩⟩
  map_add' x y := by
    funext i
    apply Subtype.ext
    change (x.val + y.val) * a i * e = x.val * a i * e + y.val * a i * e
    simp [add_mul]
  map_smul' c x := by
    funext i
    apply Subtype.ext
    change c.val * x.val * a i * e = c.val * (x.val * a i * e)
    simp [mul_assoc]

private def dualProjection {e : T} (he : IsIdempotentElem e) {n : ℕ} (b : Fin n → T) :
    (Fin n → he.Corner) →ₗ[he.Corner] ↥(Corner.sub he T) :=
  ∑ i, LinearMap.toSpanSingleton he.Corner _ (Corner.toSub he (b i) (1 : T)) ∘ₗ LinearMap.proj i

private theorem dualProjection_val {e : T} (he : IsIdempotentElem e) {n : ℕ} (b : Fin n → T)
    (x : Fin n → he.Corner) : (dualProjection he b x).val = ∑ i, (x i).val * b i := by
  simp only [dualProjection, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.toSpanSingleton_apply,
    Corner.sub_smul_val, Corner.toSub_val, smul_eq_mul, mul_one]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, Corner.val_mul he]

private theorem dualProjection_inclusion {e : T} (he : IsIdempotentElem e) {n : ℕ} (a b : Fin n → T)
    (hs : ∑ i, a i * e * b i = 1) (p : ↥(Corner.sub he T)) :
    dualProjection he b (dualInclusion he a p) = p := by
  apply Subtype.ext
  rw [dualProjection_val]
  calc
    _ = ∑ i, p.val * (a i * e * b i) := Finset.sum_congr rfl fun i _ => by
      change p.val * a i * e * b i = p.val * (a i * e * b i)
      simp [mul_assoc]
    _ = p.val := by rw [← Finset.mul_sum, hs, mul_one]

/-- The homomorphism on corners induced by an ambient ring homomorphism. -/
def cornerMap (f : T →+* B) {e : T} (he : IsIdempotentElem e) :
    he.Corner →+* (he.map f.toNonUnitalRingHom).Corner where
  toFun x := ⟨f x.val, (Subsemigroup.mem_corner_iff (he.map f.toNonUnitalRingHom)).2
    ⟨by change f e * f x.val = f x.val; rw [← map_mul, Corner.mul_val he],
      by change f x.val * f e = f x.val; rw [← map_mul, Corner.val_mul he]⟩⟩
  map_zero' := Subtype.ext (map_zero f)
  map_one' := rfl
  map_add' x y := Subtype.ext (map_add f x.val y.val)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)

/-- Principal generation of full ideals ascends from a full corner. The finite-list
denominator hypothesis is stated in the same corner. -/
theorem exists_generator_of_full_corner (f : T →+* B) (hf : Function.Injective f)
    (hdf : IsDedekindFiniteMonoid B) {e : T} (he : IsIdempotentElem e)
    (hfull : TwoSidedIdeal.span {e} = ⊤)
    (hsr : IsStableRange1 he.Corner)
    (hprincipal : ∀ J : Ideal he.Corner, J.FG →
      (∃ c ∈ J, IsUnit (cornerMap f he c)) →
      ∃ d : he.Corner, IsUnit (cornerMap f he d) ∧ J = Ideal.span {d})
    (hclear : ∀ {ι : Type} [Fintype ι] (g : ι → (he.map f.toNonUnitalRingHom).Corner),
      ∃ c : he.Corner, IsUnit (cornerMap f he c) ∧
        ∃ v : ι → he.Corner, ∀ i, cornerMap f he (v i) =
          cornerMap f he c * g i)
    (I : Ideal T) (hI : I.FG) {s : T} (hsI : s ∈ I) (hs : IsUnit (f s)) :
    ∃ d : T, IsUnit (f d) ∧ I = Ideal.span {d} := by
  classical
  let heB := he.map f.toNonUnitalRingHom
  let fc := cornerMap f he
  have hfc : Function.Injective fc := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  obtain ⟨n, a, b, hab⟩ := Corner.exists_sum_mul_mul_eq_one hfull
  let P := ↥(Corner.sub he T)
  let G := ↥(Corner.sub he I)
  let j := dualInclusion he a
  let q := dualProjection he b
  let K := LinearMap.ker q
  let jI := j ∘ₗ Corner.subMap he I.subtype
  have hqj (p : P) : q (j p) = p := dualProjection_inclusion he a b hab p
  let lP : K × P →ₗ[he.Corner] (Fin n → he.Corner) := K.subtype.coprod j
  have hq_lP (x : K × P) : q (lP x) = x.2 := by
    change q (x.1.val + j x.2) = x.2
    rw [map_add, LinearMap.mem_ker.mp x.1.property, hqj, zero_add]
  have hlP : Function.Bijective lP := by
    constructor
    · intro x y h
      have hy : x.2 = y.2 := by rw [← hq_lP x, h, hq_lP]
      have hx : x.1 = y.1 := by
        apply Subtype.ext
        exact add_right_cancel (by
          change x.1.val + j x.2 = y.1.val + j y.2 at h
          simpa only [hy] using h)
      exact Prod.ext hx hy
    · intro x
      have hx : x - j (q x) ∈ K := by
        rw [LinearMap.mem_ker, map_sub, hqj, sub_self]
      exact ⟨(⟨x - j (q x), hx⟩, q x), sub_add_cancel _ _⟩
  let eP := LinearEquiv.ofBijective lP hlP
  let lG : K × G →ₗ[he.Corner] (Fin n → he.Corner) := K.subtype.coprod jI
  have hlG : Function.Injective lG := by
    intro x y h
    let j' := Corner.subMap he I.subtype
    have h' : (x.1, j' x.2) = (y.1, j' y.2) := hlP.1 h
    exact Prod.ext (congrArg (fun z : K × P => z.1) h') (Subtype.ext (Subtype.ext (congrArg
      (fun z : K × P => z.2.val) h')))
  let L := LinearMap.range lG
  have : Module.Finite he.Corner K := Module.Finite.of_surjective
    ((LinearMap.fst he.Corner K P) ∘ₗ eP.symm.toLinearMap)
    (fun x => ⟨eP (x, 0), by simp⟩)
  have : Module.Finite T I := Module.Finite.of_fg hI
  have : Module.Finite he.Corner G := Corner.sub_finite_of_finite he hfull
  have hL : L.FG := by
    simpa only [Submodule.map_top] using (Module.Finite.fg_top (R := he.Corner) (M := K × G)).map lG
  obtain ⟨v, hv⟩ := hs
  let pB (i : Fin n) : ↥(Corner.sub heB B) :=
    ⟨f (e * b i) * (↑v⁻¹ : B), by
      change f e * (f (e * b i) * (↑v⁻¹ : B)) = f (e * b i) * (↑v⁻¹ : B)
      rw [← mul_assoc, ← map_mul, ← mul_assoc, he.eq]⟩
  let jB := dualInclusion heB (fun i => f (a i))
  let qB := dualProjection heB (fun i => f (b i))
  have hsB : ∑ i, f (a i) * f e * f (b i) = 1 := by
    simp only [← map_mul, ← map_sum, hab, map_one]
  obtain ⟨c, hc, z, hz⟩ := hclear (fun ij : Fin n × Fin n => jB (pB ij.1) ij.2)
  have hqI (i : Fin n) : c.val * (e * b i) ∈ I := by
    let w := q (fun k => z (i, k))
    have hcalc : f w.val = (fc c).val * (pB i).val := by
      calc
        f w.val = ∑ k, (fc (z (i, k))).val * f (b k) := by
          rw [dualProjection_val, map_sum]
          exact Finset.sum_congr rfl fun k _ => map_mul f _ _
        _ = (fc c).val * (qB (jB (pB i))).val := by
          rw [dualProjection_val, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by
            rw [hz (i, k)]
            simp [fc, mul_assoc]
        _ = (fc c).val * (pB i).val := by rw [dualProjection_inclusion heB _ _ hsB]
    have hmul : w.val * s = c.val * (e * b i) := by
      apply hf
      rw [map_mul, map_mul, hcalc, ← hv]
      change f c.val * (f (e * b i) * ↑v⁻¹) * (↑v : B) = f c.val * f (e * b i)
      simp [mul_assoc]
    exact hmul ▸ I.mul_mem_left w.val hsI
  have hcontains (x : Fin n → he.Corner) : (fun i => x i * c) ∈ L := by
    let y : Fin n → he.Corner := fun i => x i * c
    have hyI : (q y).val ∈ I := by
      rw [dualProjection_val]
      apply I.sum_mem
      intro i _
      have h := I.mul_mem_left (x i).val (hqI i)
      change (x i).val * (c.val * (e * b i)) ∈ I at h
      rwa [← mul_assoc c.val, Corner.val_mul he c, ← mul_assoc] at h
    let t : G := ⟨⟨(q y).val, hyI⟩, Subtype.ext (q y).property⟩
    have hqt : Corner.subMap he I.subtype t = q y := Subtype.ext rfl
    have hy : y - j (q y) ∈ K := by rw [LinearMap.mem_ker, map_sub, hqj, sub_self]
    refine ⟨(⟨y - j (q y), hy⟩, t), ?_⟩
    change y - j (q y) + j (Corner.subMap he I.subtype t) = y
    rw [hqt, sub_add_cancel]
  obtain ⟨eL⟩ := exists_equiv_of_contains fc hfc hprincipal L hL hc hcontains
  let eG' : (K × G) ≃ₗ[he.Corner] (Fin n → he.Corner) :=
    (LinearEquiv.ofInjective lG hlG).trans eL
  obtain ⟨eG⟩ := cancel_over_free (C := K) (P := P) (G := G) hsr eP eG'
  let E := Corner.equivalence he hfull
  let ψ : E.functor.obj (ModuleCat.of T T) ≅ E.functor.obj (ModuleCat.of T I) :=
    eG.toModuleIso
  let θ : T ≃ₗ[T] I := (E.fullyFaithfulFunctor.preimageIso ψ).toLinearEquiv
  let d := (θ 1).val
  have hθ (t : T) : (θ t).val = t * d := by
    have h := congrArg Subtype.val (θ.map_smul t (1 : T))
    simpa [d, smul_eq_mul] using h
  have hIeq : I = Ideal.span {d} := by
    refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (θ 1).property))
    intro x hx
    obtain ⟨t, ht⟩ := θ.surjective ⟨x, hx⟩
    exact Ideal.mem_span_singleton'.mpr ⟨t, (hθ t).symm.trans (congrArg Subtype.val ht)⟩
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hIeq ▸ hsI)
  have hleft : ((↑v⁻¹ : B) * f t) * f d = 1 := by
    rw [mul_assoc, ← map_mul, ht, ← hv, Units.inv_mul]
  exact ⟨d, ⟨⟨f d, (↑v⁻¹ : B) * f t, hdf.mul_eq_one_symm hleft, hleft⟩, rfl⟩, hIeq⟩

end DartLean.FPFExchangeLattice

end

/-! ## Assembling a unit from the rows of finitely many matrices -/

section

namespace DartLean.FPFExchangeLattice

open Matrix Module

/-- If matrices generate the unit by left multiplication, one can assemble a unit
using rows selected from those matrices. -/
theorem exists_unit_of_matrix_rows {D : Type*} [DivisionRing D] {n : ℕ} {K : Type*} [Fintype K]
    (g a : K → Matrix (Fin n) (Fin n) D) (h : ∑ i, a i * g i = 1) :
    ∃ (s : Fin n → K) (j : Fin n → Fin n),
      IsUnit (∑ r, Matrix.single r (j r) (1 : D) * g (s r)) := by
  classical
  let row (p : K × Fin n) : Fin n → D := (g p.1).row p.2
  have hspan : Submodule.span D (Set.range row) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← (Pi.basisFun D (Fin n)).span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    have hr : Pi.basisFun D (Fin n) r = ∑ i : K, ∑ l : Fin n, a i r l • row (i, l) := by
      ext t
      have hh := congrFun (congrFun h r) t
      simp only [Matrix.sum_apply, Matrix.mul_apply] at hh
      simpa [Pi.basisFun_apply, row, Matrix.row, Pi.single_apply, Matrix.one_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eq_comm] using hh.symm
    rw [hr]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (i, l)))
  have htop : ⊤ ≤ Submodule.span D (Set.range row) := hspan ▸ le_rfl
  let ι := (linearIndepOn_empty D id).extend (Set.empty_subset (Set.range row))
  let B : Basis ι D (Fin n → D) := Basis.ofSpan htop
  have : Finite ι := B.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 D _)
  let : Fintype ι := Fintype.ofFinite ι
  have hc : Fintype.card ι = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun, Fintype.card_fin]
  let e : ι ≃ Fin n := Fintype.equivOfCardEq hc
  let C := B.reindex e
  choose p hp using fun i : ι => Basis.ofSpan_subset htop (Set.mem_range_self i)
  let s (r : Fin n) := (p (e.symm r)).1
  let j (r : Fin n) := (p (e.symm r)).2
  let u := ∑ r, Matrix.single r (j r) (1 : D) * g (s r)
  refine ⟨s, j, Matrix.linearIndependent_row_iff_isUnit.mp ?_⟩
  have hu : u.row = C := by
    funext r
    have hC : C r = row (p (e.symm r)) := by
      rw [show C r = B (e.symm r) by simp [C]]
      exact (hp (e.symm r)).symm
    rw [hC]
    funext t
    change u r t = _
    rw [show u r t = ∑ i, (Matrix.single i (j i) (1 : D) * g (s i)) r t by
      simp [u, Matrix.sum_apply]]
    rw [Finset.sum_eq_single r]
    · rw [Matrix.single_mul_apply_same, one_mul]
      rfl
    · exact fun i _ hi => Matrix.single_mul_apply_of_ne (1 : D) i (j i) r t hi.symm _
    · simp
  rw [hu]
  exact C.linearIndependent

/-- A simultaneous trace in matrices over a division ring yields a unit denominator
on the right for every prescribed matrix. -/
theorem exists_right_denominator_of_matrix_trace {D : Type*} [DivisionRing D]
    {T : Type*} [Ring T] {n : ℕ} (f : T →+* Matrix (Fin n) (Fin n) D)
    (htrace : ∀ (I : Type) [Fintype I] (x : I → Matrix (Fin n) (Fin n) D),
      ∃ (K : Type) (_ : Fintype K) (g : K → Matrix (Fin n) (Fin n) D)
        (a : K → Option I → T),
        (∀ (i : K) (j : Option I), j.elim 1 x * g i ∈ f.range) ∧
        ∑ i, ∑ j : Option I, f (a i j) * (j.elim 1 x * g i) = 1)
    (x : Matrix (Fin n) (Fin n) D) :
    ∃ s t : T, IsUnit (f s) ∧ f t = x * f s := by
  classical
  let J := Fin n × Fin n
  let E (p : J) : Matrix (Fin n) (Fin n) D := Matrix.single p.1 p.2 1
  let y (p : J ⊕ J) := p.elim E (fun q => x * E q)
  obtain ⟨K, _, g, a, hg, ha⟩ := htrace (J ⊕ J) y
  let b (i : K) := ∑ j : Option (J ⊕ J), f (a i j) * Option.elim j 1 y
  have hb : ∑ i, b i * g i = 1 := by
    simpa only [b, Finset.sum_mul, mul_assoc] using ha
  obtain ⟨s, j, hu⟩ := exists_unit_of_matrix_rows g b hb
  let u := ∑ r, E (r, j r) * g (s r)
  have huS : u ∈ f.range := f.range.sum_mem fun r _ =>
    hg (s r) (some (.inl (r, j r)))
  have hxu : x * u ∈ f.range := by
    rw [show x * u = ∑ r, (x * E (r, j r)) * g (s r) by
      simp only [u, Finset.mul_sum, mul_assoc]]
    exact f.range.sum_mem fun r _ => hg (s r) (some (.inr (r, j r)))
  obtain ⟨r, hr⟩ := huS
  obtain ⟨t, ht⟩ := hxu
  exact ⟨r, t, hr.symm ▸ hu, hr.symm ▸ ht⟩

end DartLean.FPFExchangeLattice

end
