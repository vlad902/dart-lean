module

public import DartLean.Slop.CSContinuous.QuasiContinuousTypes
public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-! # The injective and square-free summands of a quasi-continuous regular module -/

namespace DartLean.T101462

open QCTypes QuasiContIC InternalCancellation

universe u

variable {R : Type u} [Ring R]

theorem injective_part (hQC : IsQC R R) {D P : Submodule R R}
    (hd : Decomp R R D P) : Module.Injective R P := by
  apply Module.Baer.injective
  intro I g
  have hDP : RelInj D P :=
    relInj_of_isSummand hQC ⟨D, hd.compl.symm⟩ hd.compl.disjoint
  have h : RelInj ⊤ P := hd.compl.sup_eq_top ▸ RelInj.sup_left hDP hd.qi hd.compl.disjoint
  obtain ⟨G, hG⟩ := h I le_top g
  refine ⟨G ∘ₗ Submodule.topEquiv.symm.toLinearMap, ?_⟩
  intro x hx
  exact hG ⟨x, hx⟩

/-- A summand isomorphic to the square-free part still complements the injective part. -/
theorem isCompl_of_equiv_finite_part {M : Type u} [AddCommGroup M] [Module R M]
    (hQC : IsQC R M) {D P K : Submodule R M} (hd : Decomp R M D P)
    (hK : IsSummand K) (e : D ≃ₗ[R] K) : IsCompl K P := by
  have hKP := hd.disjoint_P hd.compl.disjoint e
  let p := D.projection P hd.compl
  have hp := injOn_projection hd.compl hKP
  have hKD : K.map p ≤ D := map_projection_le hd.compl
  have hS := isSummand_map_projection hQC hd.compl hK hKP
  have htop := modDF_sub hd.sqFree ((K.map p).comap D.subtype)
    (isSummand_comap hKD hS)
    ⟨(e.trans (equivMapOfInjOn p hp)).trans (Submodule.comapSubtypeEquivOfLe hKD).symm⟩
  have himage : K.map p = D := by
    have he := congrArg (fun I : Submodule R D => I.map D.subtype) htop
    simpa only [Submodule.map_comap_subtype, inf_eq_right.mpr hKD, Submodule.map_top,
      Submodule.range_subtype] using he
  refine ⟨hKP, codisjoint_iff.mpr (top_le_iff.mp fun x _ => ?_)⟩
  obtain ⟨k, hk, hkp⟩ : p x ∈ K.map p := himage ▸ Submodule.projection_apply_mem hd.compl x
  exact Submodule.mem_sup.mpr ⟨k, hk, x - k, by
    rw [← Submodule.projection_apply_eq_zero_iff hd.compl, map_sub, hkp, sub_self], by abel⟩

/-- Orthogonality forces any map between the summands to have essential kernel. -/
theorem essential_ker_of_orth {M : Type u} [AddCommGroup M] [Module R M]
    {A B : Submodule R M} (h : Orth A B) (g : A →ₗ[R] B) :
    IsEssential (LinearMap.ker g) := by
  intro X hX hdis
  have hi : Function.Injective (g ∘ₗ X.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hz : (x : A) ∈ X ⊓ LinearMap.ker g := ⟨x.property, hx⟩
    rw [inf_comm, hdis] at hz
    exact (Submodule.mem_bot R).mpr (Subtype.ext ((Submodule.mem_bot R).mp hz))
  let j := B.subtype ∘ₗ g ∘ₗ X.subtype
  have hZ := h (X.map A.subtype) (LinearMap.range j)
    (by rintro _ ⟨x, -, rfl⟩; exact x.property)
    (by rintro _ ⟨x, rfl⟩; exact (g x).property)
    ⟨(Submodule.equivMapOfInjective A.subtype A.injective_subtype X).symm.trans
      (LinearEquiv.ofInjective j (B.injective_subtype.comp hi))⟩
  exact hX (Submodule.map_injective_of_injective A.injective_subtype
    (hZ.trans (Submodule.map_bot _).symm))

private abbrev principal {S : Type u} [Semiring S] (x : S) : Ideal S := Ideal.span {x}

def mulBetween {A B : Ideal R} (a : R) (ha : ∀ x ∈ A, x * a ∈ B) : A →ₗ[R] B :=
  (LinearMap.mulRight R a ∘ₗ A.subtype).codRestrict B (fun x => ha x x.property)

/-- In the quasi-continuous left regular module, right Bézout forces the map corner from
the injective part to the square-free part to vanish. Applied to the opposite ring this
is the triangular reduction for a right quasi-continuous left Bézout ring. -/
theorem triangular_part [IsBezout Rᵐᵒᵖ] (hQC : IsQC R R) {e : R}
    (he : IsIdempotentElem e)
    (hd : Decomp R R (Ideal.span {e}) (Ideal.span {1 - e})) (r : R) :
    (1 - e) * r * e = 0 := by
  let f := 1 - e
  let x := f * r * e
  have hef : e * f = 0 := by simp [f, mul_sub, he.eq]
  have hfe : f * e = 0 := by simp [f, sub_mul, he.eq]
  have hf : f * f = f := by rw [show f = 1 - e from rfl, sub_mul, one_mul, hef, sub_zero]
  have hex : e * x = 0 := by simp [x, ← mul_assoc, hef]
  have hxe : x * e = x := by simp [x, mul_assoc, he.eq]
  let I : Ideal Rᵐᵒᵖ := Ideal.span {MulOpposite.op e, MulOpposite.op x}
  obtain ⟨γ, hγ⟩ := (inferInstance : (Ideal.span {MulOpposite.op e, MulOpposite.op x} :
    Ideal Rᵐᵒᵖ).IsPrincipal).principal
  change I = principal γ at hγ
  let g := MulOpposite.unop γ
  obtain ⟨T, hT⟩ := Ideal.mem_span_singleton'.mp (show MulOpposite.op e ∈ principal γ by
    rw [← hγ]; exact Ideal.subset_span (by simp))
  obtain ⟨S, hS⟩ := Ideal.mem_span_singleton'.mp (show MulOpposite.op x ∈ principal γ by
    rw [← hγ]; exact Ideal.subset_span (by simp))
  have hγI : γ ∈ I := hγ.symm ▸ Ideal.mem_span_singleton_self γ
  obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp
    (show γ ∈ principal (MulOpposite.op e) ⊔ principal (MulOpposite.op x) by
      rwa [← Ideal.span_union, Set.singleton_union])
  obtain ⟨U, rfl⟩ := Ideal.mem_span_singleton'.mp hA
  obtain ⟨V, rfl⟩ := Ideal.mem_span_singleton'.mp hB
  let t := MulOpposite.unop T
  let s := MulOpposite.unop S
  have hgt : g * t = e := congrArg MulOpposite.unop hT
  have hgs : g * s = x := congrArg MulOpposite.unop hS
  have hg : e * MulOpposite.unop U + x * MulOpposite.unop V = g :=
    congrArg MulOpposite.unop hAB
  let a := e * g
  let b := t * e
  let k := b * a
  let h := 1 - k
  have hab : a * b = e := by simp [a, b, ← mul_assoc, mul_assoc e g t, hgt, he.eq]
  have hea : e * a = a := by simp [a, ← mul_assoc, he.eq]
  have hbe : b * e = b := by simp [b, mul_assoc, he.eq]
  have hak : a * k = a := by rw [show k = b * a from rfl, ← mul_assoc, hab, hea]
  have hk : IsIdempotentElem k := by
    change (b * a) * k = b * a
    rw [mul_assoc, hak]
  let equiv : principal e ≃ₗ[R] principal k :=
    { mulBetween a (by
        intro z hz
        exact Ideal.mem_span_singleton'.mpr ⟨z * a, by rw [mul_assoc, hak]⟩) with
      invFun := mulBetween b (by
        intro z hz
        exact Ideal.mem_span_singleton'.mpr ⟨z * b, by rw [mul_assoc, hbe]⟩)
      left_inv := by
        rintro ⟨z, hz⟩
        obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hz
        apply Subtype.ext
        change (p * e * a) * b = p * e
        rw [mul_assoc (p * e), hab, mul_assoc, he.eq]
      right_inv := by
        rintro ⟨z, hz⟩
        obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hz
        apply Subtype.ext
        change (p * k * b) * a = p * k
        rw [mul_assoc (p * k), ← show k = b * a from rfl, mul_assoc, hk.eq] }
  have hcompl := isCompl_of_equiv_finite_part hQC hd
    ⟨_, isCompl_span_singleton_idempotent hk⟩ equiv
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp
    (show (1 : R) ∈ principal k ⊔ principal f by rw [hcompl.sup_eq_top]; trivial)
  obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hkh : k * h = 0 := by simp [h, mul_sub, hk.eq]
  have hh : h * h = h := by
    conv_lhs => rw [show h = 1 - k from rfl]
    rw [sub_mul, one_mul, hkh, sub_zero]
  have hhq : h = h * q * f * h := by
    have H := congrArg (fun z => z * h) hyz
    change (p * k + q * f) * h = 1 * h at H
    rw [add_mul, mul_assoc p, hkh, mul_zero, zero_add, one_mul] at H
    calc
      h = h * h := hh.symm
      _ = h * (q * f * h) := congrArg (h * ·) H.symm
      _ = h * q * f * h := by simp only [mul_assoc]
  have hgh : g * h = x * MulOpposite.unop V * h := by
    have H : e * (g * h) = 0 := by simp [a, h, ← mul_assoc, mul_sub, hak]
    rw [← hg, add_mul] at H ⊢
    have H₁ : e * (x * MulOpposite.unop V * h) = 0 := by simp [← mul_assoc, hex]
    have H₂ : e * (e * MulOpposite.unop U * h) = e * MulOpposite.unop U * h := by
      simp [← mul_assoc, he.eq]
    rw [mul_add, H₁, H₂, add_zero] at H
    rw [H, zero_add]
  have hghs : g * h * s = x := by
    have hks : k * s = 0 := by simp [k, a, mul_assoc, hgs, hex]
    rw [mul_assoc, show h * s = s from by simp [h, sub_mul, hks], hgs]
  let v := e * (MulOpposite.unop V * h * q) * f
  let w := f * h * s * e
  have hxvw : x * v * w = x := by
    have H := congrArg (fun z => g * z * s * e) hhq
    change g * h * s * e = g * (h * q * f * h) * s * e at H
    rw [hghs, hxe] at H
    rw [← mul_assoc g, ← mul_assoc g, ← mul_assoc g, hgh] at H
    simpa only [v, w, ← mul_assoc, hxe, mul_assoc (x * MulOpposite.unop V * h * q) f f,
      hf] using H.symm
  have hvf : v * f = v := by simp [v, mul_assoc, hf]
  have hwe : w * e = w := by simp [w, mul_assoc, he.eq]
  let W : principal f →ₗ[R] principal e := mulBetween w (fun z _ =>
    Ideal.mem_span_singleton'.mpr ⟨z * w, by rw [mul_assoc, hwe]⟩)
  have horth : Orth (principal f) (principal e) := fun A B hA hB ⟨E⟩ =>
    eq_bot_of_equiv_bot E (hd.orth B A hB hA ⟨E.symm⟩)
  have hess := essential_ker_of_orth horth W
  let Y : principal f := ⟨x * v, Ideal.mem_span_singleton'.mpr
    ⟨x * v, by rw [mul_assoc, hvf]⟩⟩
  have hY : x * v = 0 := by
    by_contra hne
    have hne' : Y ≠ 0 := fun H => hne (congrArg Subtype.val H)
    obtain ⟨z, ⟨hz, hz'⟩, hnz⟩ := (Submodule.ne_bot_iff _).mp
      (hess (Submodule.span R {Y}) (by simpa using hne'))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have hzero : (c * (x * v)) * w = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hz)
    apply hnz
    apply Subtype.ext
    change c * (x * v) = 0
    calc
      c * (x * v) = ((c * (x * v)) * w) * v := by rw [mul_assoc c, mul_assoc c, hxvw]
      _ = 0 := by rw [hzero, zero_mul]
  change x = 0
  rw [← hxvw, hY, zero_mul]

/-- Extract complementary idempotents from the square-free/injective decomposition. -/
theorem exists_triangular_part [IsBezout Rᵐᵒᵖ] (hQC : IsQC R R) :
    ∃ e : R, IsIdempotentElem e ∧
      Decomp R R (Ideal.span {e}) (Ideal.span {1 - e}) ∧
      Module.Injective R (Ideal.span ({1 - e} : Set R)) ∧
      ∀ r : R, (1 - e) * r * e = 0 := by
  obtain ⟨D, P, hd⟩ := exists_decomp hQC
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp
    (show (1 : R) ∈ D ⊔ P by rw [hd.compl.sup_eq_top]; trivial)
  have he' : ∀ x ∈ D, x * e = x := by
    intro x hx
    have hxsum : x * e + x * f = x := by rw [← mul_add, hef, mul_one]
    have H : x * f = x - x * e := eq_sub_of_add_eq' hxsum
    have hxf : x * f ∈ D ⊓ P :=
      ⟨H.symm ▸ D.sub_mem hx (D.smul_mem x he), P.smul_mem x hf⟩
    rw [hd.compl.inf_eq_bot, Submodule.mem_bot] at hxf
    simpa [hxf] using hxsum
  have hf' : ∀ x ∈ P, x * f = x := by
    intro x hx
    have hxsum : x * f + x * e = x := by rw [add_comm, ← mul_add, hef, mul_one]
    have H : x * e = x - x * f := eq_sub_of_add_eq' hxsum
    have hxe : x * e ∈ D ⊓ P :=
      ⟨D.smul_mem x he, H.symm ▸ P.sub_mem hx (P.smul_mem x hf)⟩
    rw [hd.compl.inf_eq_bot, Submodule.mem_bot] at hxe
    simpa [hxe] using hxsum
  have hD : D = principal e := le_antisymm
    (fun x hx => Ideal.mem_span_singleton'.mpr ⟨x, he' x hx⟩)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he))
  have hP : P = principal f := le_antisymm
    (fun x hx => Ideal.mem_span_singleton'.mpr ⟨x, hf' x hx⟩)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf))
  have hfsub : 1 - e = f := by rw [← hef, add_sub_cancel_left]
  have hd' : Decomp R R (Ideal.span {e}) (Ideal.span {1 - e}) := by
    rwa [hD, hP, ← hfsub] at hd
  exact ⟨e, he' e he, hd', injective_part hQC hd', triangular_part hQC (he' e he) hd'⟩

end DartLean.T101462
