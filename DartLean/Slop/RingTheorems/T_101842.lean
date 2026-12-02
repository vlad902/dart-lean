module

public import DartLean.Slop.Injectivity.IkedaNakayama
public import DartLean.Slop.FPF.FPFSimpleInjectiveHelpers
public import DartLean.Slop.QuasiFrobenius.DualRing
public import DartLean.Slop.FPF.FPFKaschSemilocalHelpers
public import DartLean.Slop.Modules.SimpleModuleSurjectiveScalars
public import DartLean.Slop.FPF.FPFDeltaStar

@[expose] public section

/-! # Opposite-sided FPF and Ikeda–Nakayama imply simple-injectivity

A failed simple image becomes a two-sided ideal by the Ikeda–Nakayama principal tests.
Opposite FPF supplies a finite annihilator detector and the entire division ring of scalar
endomorphisms. For each detecting value, project the image ideal onto a line while
killing the intersection with the opposite principal ideal of its preimage. Extend these
projections into an injective module and collect the resulting vectors in a finitely
generated faithful module. Every map from it into the ring has trace annihilating the
simple ideal, which contradicts FPF. No published source for the implication was found.
-/

section

/-! ## Failed simple-image extension tests in an Ikeda–Nakayama ring

Gluing along the kernel makes a failed extension fail on every principal subideal
with nonzero image. Such a principal subideal contains the target. An idempotent
acting nontrivially on the target also contains it in its generated left ideal.
-/

namespace DartLean
namespace INSimpleTests

open IdealHomExtension

variable {R : Type*} [Ring R]

theorem no_multiplier (hin : P_106.left R) {I : Ideal R} {f : I →ₗ[R] R}
    (hs : IsSimpleModule R (LinearMap.range f)) (hno : ¬ Extends f)
    (t : I) (ht : f t ≠ 0) (c : R) : (t : R) * c ≠ f t := by
  intro hc
  let A : Ideal R := Ideal.span {(t : R)}
  let K : Ideal R := f.ker.map I.subtype
  have haI : A ≤ I := Ideal.span_singleton_le_iff_mem _ |>.mpr t.property
  have hK (x : R) (hx : x ∈ K) : ∃ hxI : x ∈ I, f ⟨x, hxI⟩ = 0 := by
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z.property, hz⟩
  have hrep (x : R) (hx : x ∈ A) : x * c = f ⟨x, haI hx⟩ := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx
    have hsub : (⟨x, haI hx⟩ : I) = r • t := Subtype.ext hr.symm
    rw [hsub, map_smul, smul_eq_mul, ← hc, ← hr, mul_assoc]
  obtain ⟨a, b, ha, hb, hab⟩ := (hin A K c).mp fun x hx => by
    rw [hrep x hx.1]
    exact (hK x hx.2).choose_spec
  apply hno
  refine ⟨LinearMap.mulRight R b, fun x hx => ?_⟩
  let fx : LinearMap.range f := ⟨f ⟨x, hx⟩, LinearMap.mem_range_self f _⟩
  let ft : LinearMap.range f := ⟨f t, LinearMap.mem_range_self f _⟩
  have hft : ft ≠ 0 := fun h => ht (congrArg Subtype.val h)
  obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hft fx
  have hfr : r * f t = f ⟨x, hx⟩ := congrArg Subtype.val hr
  have hk : x - r * (t : R) ∈ K := by
    refine ⟨(⟨x, hx⟩ : I) - r • t, ?_, rfl⟩
    change f (⟨x, hx⟩ - r • t) = 0
    rw [map_sub, map_smul, smul_eq_mul, hfr, sub_self]
  have htb : (t : R) * b = f t := by
    rw [← hc, hab, mul_add, ha _ (Ideal.mem_span_singleton_self _), zero_add]
  have hz := hb _ hk
  change x * b = f ⟨x, hx⟩
  rw [← hfr, ← htb, ← mul_assoc]
  exact sub_eq_zero.mp (by simpa only [sub_mul] using hz)

private theorem atom_le_span (hin : P_106.left R) {I : Ideal R} {f : I →ₗ[R] R}
    (hs : IsSimpleModule R (LinearMap.range f)) (hno : ¬ Extends f)
    (t : I) (ht : f t ≠ 0) :
    LinearMap.range f ≤ Ideal.span {(t : R)} := by
  let S : Ideal R := LinearMap.range f
  let s := f t
  let A : Ideal R := Ideal.span {(t : R)}
  let B : Ideal R := Ideal.span {(t : R) + s}
  have hsS : s ∈ S := LinearMap.mem_range_self f _
  by_contra hle
  have hAtom := isSimpleModule_iff_isAtom.mp hs
  have hd : Disjoint S A := by
    rw [disjoint_iff, inf_comm]
    exact (hAtom.le_iff.mp (inf_le_right : A ⊓ S ≤ S)).resolve_right
      (fun heq => hle (heq ▸ inf_le_left))
  have hdB : Disjoint B S := by
    rw [disjoint_iff_inf_le]
    rintro y ⟨hyB, hyS⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hyB
    have hrs : r * s ∈ S := S.mul_mem_left _ hsS
    have hrtS : r * (t : R) ∈ S := by
      have hh := S.sub_mem hyS hrs
      rwa [mul_add, add_sub_cancel_right] at hh
    have hrtA : r * (t : R) ∈ A := A.mul_mem_left _ (Ideal.mem_span_singleton_self _)
    have hrt : r * (t : R) = 0 := hd.le_bot ⟨hrtS, hrtA⟩
    have hrs0 : r * s = 0 := by
      have hr : r • t = 0 := Subtype.ext hrt
      simpa only [map_smul, smul_eq_mul, s, map_zero] using congrArg f hr
    rw [mul_add, hrt, hrs0, add_zero]
    exact Submodule.zero_mem _
  obtain ⟨a, b, ha, hb, hab⟩ := IkedaNakayama.isAnnSplitRing_of_p106_left hin B S hdB
  have hbs : s * a = s := by
    have hh := congrArg (s * ·) hab
    simpa [mul_add, hb s hsS] using hh.symm
  have htB := ha _ (Ideal.mem_span_singleton_self ((t : R) + s))
  apply no_multiplier hin hs hno t ht (-a)
  change (t : R) * -a = s
  rw [mul_neg, ← hbs]
  exact neg_eq_iff_add_eq_zero.mpr (by simpa [add_mul] using htB)

private theorem range_le_span_of_mul_ne_zero (hin : P_106.left R) {I : Ideal R} {f : I →ₗ[R] R}
    (hs : IsSimpleModule R (LinearMap.range f)) (hno : ¬ Extends f)
    {e : R} {t : I} (ht : e * f t ≠ 0) :
    LinearMap.range f ≤ Ideal.span {e} := by
  let S : Ideal R := LinearMap.range f
  let s := f t
  let Q : Ideal R := Ideal.span {e}
  have hsS : s ∈ S := LinearMap.mem_range_self f _
  have hs0 : s ≠ 0 := fun h => ht (by rw [show f t = 0 from h, mul_zero])
  by_contra hle
  have hzero (x : I) (hx : (x : R) ∈ Q) : f x = 0 := by
    by_contra hfx
    exact hle ((atom_le_span hin hs hno x hfx).trans (Ideal.span_singleton_le_iff_mem _ |>.mpr hx))
  obtain ⟨w, hw⟩ := IsSimpleModule.toSpanSingleton_surjective R
    (show (⟨e * s, S.mul_mem_left _ hsS⟩ : S) ≠ 0 from fun h => ht (congrArg Subtype.val h))
    ⟨s - (t : R) * s, S.sub_mem hsS (S.mul_mem_left _ hsS)⟩
  have hw' : w * (e * s) = s - (t : R) * s := congrArg Subtype.val hw
  set z := (t : R) + w * e with hz
  have hzs : z * s = s := by rw [hz, add_mul, mul_assoc, hw']; abel
  obtain ⟨a, b, ha, hb, hab⟩ := (hin (Ideal.span {z}) Q s).mp fun x hx => by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx.1
    have hrtQ : r * (t : R) ∈ Q := by
      have hh := Q.sub_mem hx.2 (Q.mul_mem_left (r * w) (Ideal.mem_span_singleton_self e))
      rwa [← hr, hz, mul_add, mul_assoc r, add_sub_cancel_right] at hh
    have hrt0 := hzero (r • t) hrtQ
    rw [← hr, mul_assoc, hzs]
    simpa only [map_smul, smul_eq_mul] using hrt0
  apply no_multiplier hin hs hno t hs0 b
  have hh : z * a = 0 := ha _ (Ideal.mem_span_singleton_self _)
  have he' : e * b = 0 := hb _ (Ideal.mem_span_singleton_self _)
  conv_lhs at hzs => rw [hab]
  rw [mul_add, hh, zero_add, hz, add_mul, mul_assoc, he', mul_zero, add_zero] at hzs
  exact hzs

/-- The simple image of a failed extension is a two-sided ideal. -/
theorem right_closed_range (hin : P_106.left R) {I : Ideal R} {f : I →ₗ[R] R}
    (hs : IsSimpleModule R (LinearMap.range f)) (hno : ¬ Extends f)
    (a : R) {s : R} (hmem : s ∈ LinearMap.range f) : s * a ∈ LinearMap.range f := by
  let S : Ideal R := LinearMap.range f
  obtain ⟨H, ⟨H', hcomp⟩, hsH, hess⟩ := IkedaNakayama.isCSRing_of_p106_left hin S
  obtain ⟨e, _, hH, hH'⟩ := exists_isIdempotentElem_of_isCompl hcomp
  have heS (v : S) : e * v.val = v.val := by
    by_contra hv
    have hn : (1 - e) * v.val ≠ 0 := by
      rw [sub_mul, one_mul, sub_ne_zero]
      exact fun heq => hv heq.symm
    obtain ⟨t, ht⟩ := v.property
    have hle := range_le_span_of_mul_ne_zero hin hs hno (t := t) (ht ▸ hn)
    have hdis : Disjoint S (Ideal.span {1 - e}) := hcomp.disjoint.mono
      hsH (le_of_eq hH'.symm)
    have hz : v.val = 0 := hdis.le_bot ⟨v.property, hle v.property⟩
    exact hv (by simp [hz])
  let j := (LinearMap.mulRight R a).comp S.subtype
  let T : Ideal R := LinearMap.range j
  by_contra ha
  have hj0 : j ≠ 0 := fun h =>
    ha (by rw [show s * a = 0 from congrArg (fun g : S →ₗ[R] R => g ⟨s, hmem⟩) h]; exact S.zero_mem)
  have hj := LinearMap.injective_of_ne_zero hj0
  have hT : IsSimpleModule R T := (LinearEquiv.ofInjective j hj).isSimpleModule_iff.mp hs
  have hTS : ¬ T ≤ S := fun h => ha (h (LinearMap.mem_range_self j ⟨s, hmem⟩))
  have hd : Disjoint T S := by
    rw [disjoint_iff]
    exact ((isSimpleModule_iff_isAtom.mp hT).le_iff.mp (inf_le_left : T ⊓ S ≤ T)).resolve_right
      (fun heq => hTS (heq ▸ inf_le_right))
  let G : Ideal R := LinearMap.range (S.subtype - j)
  have hGS : Disjoint G S := by
    rw [disjoint_iff_inf_le]
    rintro y ⟨⟨v, rfl⟩, hy⟩
    have hjS : j v ∈ S := by
      change v.val - j v ∈ S at hy
      simpa only [sub_sub_cancel] using S.sub_mem v.property hy
    have hjv : j v = 0 := hd.le_bot ⟨LinearMap.mem_range_self j _, hjS⟩
    rw [show v = 0 from hj (hjv.trans (map_zero j).symm), map_zero]
    exact Submodule.zero_mem _
  obtain ⟨b, c, hb, hc, hbc⟩ := IkedaNakayama.isAnnSplitRing_of_p106_left hin G S hGS
  have hinv (v : S) : j v * b = v.val := by
    have hz := hb _ (LinearMap.mem_range_self (S.subtype - j) v)
    change (v.val - j v) * b = 0 at hz
    have hv := congrArg (v.val * ·) hbc
    rw [mul_one, mul_add, hc _ v.property, add_zero] at hv
    rwa [sub_mul, ← hv, sub_eq_zero, eq_comm] at hz
  let g := j.comp f.rangeRestrict
  have hgr : LinearMap.range g = T := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact LinearMap.mem_range_self j _
    · rintro ⟨v, rfl⟩
      obtain ⟨t, ht⟩ := v.property
      exact ⟨t, congrArg j (Subtype.ext ht)⟩
  have hgsimple : IsSimpleModule R (LinearMap.range g) := hgr ▸ hT
  obtain ⟨t, ht⟩ := hmem
  have hgt : g t ≠ 0 := by
    change f t * a ≠ 0
    rw [ht]
    exact fun h => ha (h ▸ S.zero_mem)
  have hgno : ¬ Extends g := by
    rintro ⟨F, hF⟩
    have hc' : (t : R) * F 1 = g t := by
      rw [← hF _ t.property, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have hmul := congrArg (· * b) hc'
    rw [mul_assoc] at hmul
    exact no_multiplier hin hs hno t (fun h => hgt (by simp [g, j, h])) (F 1 * b)
      (hmul.trans (hinv (f.rangeRestrict t)))
  have het : e * g t ≠ 0 := by
    rwa [show e * g t = g t from by
      change e * (f t * a) = f t * a
      rw [← mul_assoc]
      exact congrArg (· * a) (heS (f.rangeRestrict t))]
  have hTspan : T ≤ H := hH ▸ hgr ▸ range_le_span_of_mul_ne_zero hin hgsimple hgno het
  have hne : T ≠ ⊥ := (isSimpleModule_iff_isAtom.mp hT).ne_bot
  exact hess T hTspan hne (disjoint_iff.mp hd.symm)

end INSimpleTests
end DartLean

end

section

/-! ## Opposite scalar action on a two-sided simple ideal in an FPF ring

If the right scalar action on a two-sided simple left ideal misses an endomorphism,
take the opposite left ideal generated by a basis over the division ring of endomorphisms.
This is proper by the coordinate corresponding to the missed endomorphism. Its cyclic
quotient is faithful, but the basis forces its trace to annihilate the original ideal,
contrary to FPF.
-/

namespace DartLean
namespace INSimpleTests

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- Right multiplication acts on a two-sided ideal by left-module endomorphisms. -/
def rightAction (S : Ideal R) (hS : ∀ a : R, ∀ {s}, s ∈ S → s * a ∈ S) :
    Rᵐᵒᵖ →+* Module.End R S where
  toFun a := ((LinearMap.mulRight R a.unop).comp S.subtype).codRestrict S
    (fun s => hS a.unop s.property)
  map_one' := by ext; simp
  map_mul' a b := by ext; exact (mul_assoc _ _ _).symm
  map_zero' := by ext; simp
  map_add' a b := by ext; exact mul_add _ _ _

theorem rightAction_surjective (hfpf : P_79.right R) (S : Ideal R) [IsSimpleModule R S]
    (hS : ∀ a : R, ∀ {s}, s ∈ S → s * a ∈ S) :
    Function.Surjective (rightAction S hS) := by
  classical
  let D := Module.End R S
  let ρ := rightAction S hS
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  let b := Module.Free.chooseBasis D S
  obtain ⟨i₀⟩ : Nonempty (Module.Free.ChooseBasisIndex D S) := b.index_nonempty
  let L : Ideal Rᵐᵒᵖ := Ideal.span (Set.range fun i => op (b i).val)
  have coord (x : Rᵐᵒᵖ) (hx : x ∈ L) :
      ∃ (hxS : x.unop ∈ S), b.coord i₀ ⟨x.unop, hxS⟩ ∈ ρ.range := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨(b i).property, ?_⟩
      change b.coord i₀ (b i) ∈ ρ.range
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact ρ.range.one_mem
      · exact ρ.range.zero_mem
    | zero =>
      refine ⟨S.zero_mem, ?_⟩
      change b.coord i₀ 0 ∈ ρ.range
      rw [map_zero]
      exact ρ.range.zero_mem
    | add x y _ _ hx hy =>
      obtain ⟨hxS, hxC⟩ := hx
      obtain ⟨hyS, hyC⟩ := hy
      exact ⟨S.add_mem hxS hyS, by
        change b.coord i₀ (⟨x.unop, hxS⟩ + ⟨y.unop, hyS⟩) ∈ ρ.range
        rw [map_add]
        exact ρ.range.add_mem hxC hyC⟩
    | smul a x _ hx =>
      obtain ⟨hxS, hxC⟩ := hx
      refine ⟨hS a.unop hxS, ?_⟩
      change b.coord i₀ (ρ a • ⟨x.unop, hxS⟩) ∈ ρ.range
      rw [map_smul, smul_eq_mul]
      exact ρ.range.mul_mem ⟨a, rfl⟩ hxC
  intro d
  by_contra hd
  let v : S := d • b i₀
  have hv : op v.val ∉ L := by
    intro hm
    have hh := (coord _ hm).choose_spec
    change b.coord i₀ v ∈ ρ.range at hh
    have hc : b.coord i₀ (b i₀) = 1 := by simp
    rw [show v = d • b i₀ from rfl, map_smul, hc, smul_eq_mul, mul_one] at hh
    exact hd hh
  have hfaith (r : Rᵐᵒᵖ) (hr : ∀ s, r * s ∈ L) : r = 0 := by
    by_contra hr0
    have hrL : r ∈ L := by simpa using hr 1
    let w : S := ⟨r.unop, (coord r hrL).choose⟩
    have hw : w ≠ 0 := fun h => hr0 (unop_injective (congrArg Subtype.val h))
    obtain ⟨c, hc⟩ := IsSimpleModule.toSpanSingleton_surjective R hw v
    apply hv
    have hcv : c * r.unop = v.val := congrArg Subtype.val hc
    exact (unop_injective (a₁ := r * op c) (a₂ := op v.val) hcv) ▸ hr (op c)
  obtain ⟨n, x, p, y, q, hp, hq, hone⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hfpf L L (fun r hr _ => hfaith r hr)
  have hkill (z : Rᵐᵒᵖ) (hz : ∀ l ∈ L, l * z = 0) (s : S) : z.unop * s.val = 0 := by
    have hm : s ∈ Submodule.span D (Set.range b) := b.span_eq ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨i, rfl⟩ := hs
      exact congrArg unop (hz _ (Ideal.subset_span ⟨i, rfl⟩))
    | zero => simp
    | add s t _ _ hs ht =>
      change z.unop * (s.val + t.val) = 0
      rw [mul_add, hs, ht, add_zero]
    | smul d s _ hs =>
      change z.unop * (d s).val = 0
      have hh0 : z.unop • s = 0 := Subtype.ext hs
      have h := congrArg Subtype.val (d.map_smul z.unop s)
      change (d (z.unop • s)).val = z.unop * (d s).val at h
      rw [hh0, map_zero] at h
      exact h.symm
  have hv0 : (b i₀).val ≠ 0 := fun h => b.ne_zero i₀ (Subtype.ext h)
  apply hv0
  have hh := congrArg (fun r : Rᵐᵒᵖ => op (b i₀).val * r) hone
  rw [mul_one, Finset.mul_sum] at hh
  have hzero : (∑ i, op (b i₀).val * (x i * p i + y i * q i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    have hp0 := hkill (p i) (hp i) ((x i).unop • b i₀)
    have hq0 := hkill (q i) (hq i) ((y i).unop • b i₀)
    have hpp : op (b i₀).val * x i * p i = 0 := by
      apply unop_injective
      change (p i).unop * ((x i).unop * (b i₀).val) = 0
      exact hp0
    have hqq : op (b i₀).val * y i * q i = 0 := by
      apply unop_injective
      change (q i).unop * ((y i).unop * (b i₀).val) = 0
      exact hq0
    rw [hpp, hqq, add_zero]
  rw [hzero] at hh
  exact congrArg unop hh.symm

end INSimpleTests
end DartLean

end

section

namespace DartLean
namespace INSimpleTests

open IdealHomExtension MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem finite_left_ann (hfpf : P_79.right R) (S : Ideal R) [IsSimpleModule R S] :
    ∃ (n : ℕ) (s : Fin n → S), ∀ b : R, (∀ i, b * (s i).val = 0) → ∀ v : S, b * v.val = 0 := by
  let e := (RingEquiv.opOp R).symm
  let : Module Rᵐᵒᵖᵐᵒᵖ S := Module.compHom S e.toRingHom
  have : IsSimpleModule Rᵐᵒᵖᵐᵒᵖ S :=
    isSimpleModule_of_surjective_smul e.toRingHom e.surjective (fun _ _ => rfl) inferInstance
  let j : S →ₗ[Rᵐᵒᵖᵐᵒᵖ] Rᵐᵒᵖ :=
    { toFun s := op s.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨n, s, h⟩ := FPFKaschSemilocal.exists_finite_ann hfpf S j (op_injective.comp Subtype.val_injective)
  exact ⟨n, s, fun b hb v => congrArg Subtype.val
    (h (e.symm b) (fun i => Subtype.ext (hb i)) v)⟩

private theorem exists_projection_vector {S : Ideal R} [IsSimpleModule R S] (hfpf : P_79.right R)
    (hS : ∀ a : R, ∀ {s}, s ∈ S → s * a ∈ S)
    {E : Type u} [AddCommGroup E] [Module Rᵐᵒᵖ E] (hE : Module.Injective Rᵐᵒᵖ E)
    (j : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] E) (t : R) (s : S) (hs : ∀ c : R, t * c ≠ s.val) :
    ∃ v : E, op t • v = 0 ∧ op s.val • v = j (op s.val) ∧
      ∀ w : S, ∃ y : S, op w.val • v = j (op y.val) := by
  let D := Module.End R S
  let ρ := rightAction S hS
  let : Module Rᵐᵒᵖ S := Module.compHom S ρ
  let L : Ideal Rᵐᵒᵖ := Ideal.span {op t}
  let U : Submodule D S :=
    { carrier := {u | op u.val ∈ L}
      zero_mem' := L.zero_mem
      add_mem' hu hv := L.add_mem hu hv
      smul_mem' d u hu := by
        obtain ⟨a, rfl⟩ := rightAction_surjective hfpf S hS d
        exact L.mul_mem_left a hu }
  have hsU : s ∉ U := by
    intro hm
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (show op s.val ∈ L from hm)
    exact hs r.unop (congrArg unop hr)
  have hn : U.mkQ s ≠ 0 := fun h => hsU ((Submodule.Quotient.mk_eq_zero U).mp h)
  let : Module.Free D (S ⧸ U) := Module.Free.of_divisionRing D _
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero D hn
  let p := (LinearMap.toSpanSingleton D S s).comp
    ((LinearMap.mulRight D (l (U.mkQ s))⁻¹).comp (l.comp U.mkQ))
  have hps : p s = s := by
    change (l (U.mkQ s) * (l (U.mkQ s))⁻¹) • s = s
    rw [mul_inv_cancel₀ hl, one_smul]
  have hp0 (w : S) (hw : w ∈ U) : p w = 0 := by
    have hz : U.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hw
    simp [p, hz]
  let inc : S →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    { toFun s := op s.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let pj : S →ₗ[Rᵐᵒᵖ] E :=
    { toFun s := j (op (p s).val)
      map_add' a b := by
        rw [map_add]
        change j (op (p a).val + op (p b).val) = j (op (p a).val) + j (op (p b).val)
        exact j.map_add _ _
      map_smul' a w := by
        change j (op (p (ρ a • w)).val) = a • j (op (p w).val)
        rw [map_smul]
        exact j.map_smul a _ }
  let ψ := L.mkQ.comp inc
  let F : (S ⧸ ψ.ker) →ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ L) := ψ.ker.liftQ ψ le_rfl
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
    exact le_rfl
  let π := ψ.ker.liftQ pj (fun w hw => by
    change L.mkQ (op w.val) = 0 at hw
    have h := hp0 w ((Submodule.Quotient.mk_eq_zero L).mp hw)
    change j (op (p w).val) = 0
    rw [h]; exact map_zero j)
  obtain ⟨k, hk⟩ := hE.out F hF π
  let G := k.comp L.mkQ
  let v := G 1
  have hG (a : Rᵐᵒᵖ) : a • v = G a := by
    rw [← G.map_smul]; change G (a * 1) = G a; rw [mul_one]
  have hval (w : S) : G (op w.val) = j (op (p w).val) := hk (ψ.ker.mkQ w)
  exact ⟨v, by
    rw [hG]
    change k (L.mkQ (op t)) = 0
    rw [show L.mkQ (op t) = 0 from (Submodule.Quotient.mk_eq_zero L).mpr
      (Ideal.mem_span_singleton_self _), map_zero],
    by rw [hG, hval, hps],
    fun w => ⟨p w, (hG _).trans (hval _)⟩⟩

private theorem left_simple_injective (hin : P_106.left R) (hfpf : P_79.right R) : P_107.left R := by
  classical
  intro I f hs
  by_contra hno
  let S : Ideal R := LinearMap.range f
  let : IsSimpleModule R S := hs
  have hS (a : R) {s : R} (h : s ∈ S) : s * a ∈ S := right_closed_range hin hs hno a h
  obtain ⟨n, s, hsAnn⟩ := finite_left_ann hfpf S
  choose t ht using fun i => (s i).property
  obtain ⟨E, _, _, j, hj⟩ := exists_isInjectiveHull (R := Rᵐᵒᵖ) Rᵐᵒᵖ
  have hex (i : Fin n) : ∃ v : E, op (t i).val • v = 0 ∧
      op (s i).val • v = j (op (s i).val) ∧ ∀ w : S, ∃ y : S, op w.val • v = j (op y.val) := by
    by_cases h : (s i).val = 0
    · exact ⟨0, by simp, by simp [h], fun _ => ⟨0, by simp⟩⟩
    exact exists_projection_vector hfpf hS hj.injective_module j (t i).val (s i)
      (fun c htc => no_multiplier hin hs hno (t i) (fun hft => h ((ht i).symm.trans hft)) c
        (htc.trans (ht i).symm))
  choose v htV hsV hwV using hex
  let M := Submodule.span Rᵐᵒᵖ (insert (j 1) (Set.range v))
  have : Module.Finite Rᵐᵒᵖ M := Module.Finite.iff_fg.mpr
    ⟨insert (j 1) (Finset.univ.image v), by
      simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      rfl⟩
  let ι := j.codRestrict M fun a => by
    have he : j a = a • j 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [he]
    exact M.smul_mem a (Submodule.subset_span (Set.mem_insert _ _))
  have : FaithfulSMul Rᵐᵒᵖ M :=
    FPFDeltaStar.faithfulSMul_of_injective (show Function.Injective ι from
      fun _ _ h => hj.injective_map (congrArg Subtype.val h))
  let m (i : Fin n) : M := ⟨v i, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  have hι (g : M →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (b : Rᵐᵒᵖ) : g (ι b) = b * g (ι 1) := by
    rw [show ι b = b • ι 1 by rw [← map_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  have hkill (g : M →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (w : S) : op w.val * g (ι 1) = 0 := by
    apply unop_injective
    apply hsAnn (g (ι 1)).unop _ w
    intro i
    have hz : op (t i).val • m i = 0 := Subtype.ext (htV i)
    have h0 := congrArg (fun z : M => (g z).unop) hz
    rw [map_smul, map_zero] at h0
    have hy : (g (m i)).unop • t i = 0 := Subtype.ext h0
    have hf := congrArg f hy
    rw [map_smul, map_zero, ht i] at hf
    have hw : op (s i).val • m i = ι (op (s i).val) := Subtype.ext (hsV i)
    have h := congrArg g hw
    rw [map_smul, hι] at h
    exact (congrArg unop h).symm.trans hf
  have hkill' (g : M →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (i : Fin n) (w : S) :
      op w.val * g (m i) = 0 := by
    obtain ⟨y, hy⟩ := hwV i w
    have h : op w.val • m i = ι (op y.val) := Subtype.ext hy
    have hh := congrArg g h
    rw [map_smul, hι] at hh
    exact hh.trans (hkill g y)
  have htrace (g : M →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (w : S) (z : M) : op w.val * g z = 0 := by
    obtain ⟨x, hx⟩ := z
    induction hx using Submodule.span_induction generalizing w with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
      · exact hkill g w
      · exact hkill' g i w
    | zero => change op w.val * g 0 = 0; rw [map_zero, mul_zero]
    | add x y hx hy hx' hy' =>
      change op w.val * g (⟨x, hx⟩ + ⟨y, hy⟩) = 0
      rw [map_add, mul_add, hx' w, hy' w, add_zero]
    | smul a x hx hx' =>
      change op w.val * g (a • (⟨x, hx⟩ : M)) = 0
      rw [map_smul, smul_eq_mul, ← mul_assoc]
      exact hx' ⟨a.unop * w.val, S.mul_mem_left a.unop w.property⟩
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (isSimpleModule_iff_isAtom.mp hs).ne_bot
  obtain ⟨k, G, hG⟩ := hfpf M inferInstance inferInstance
  obtain ⟨z, hz⟩ := hG 1
  apply hw0
  apply op_injective
  calc op w = op w * G z := by rw [hz, mul_one]
    _ = 0 := by
      rw [← Finset.univ_sum_single z, map_sum, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ =>
        htrace (G ∘ₗ LinearMap.single Rᵐᵒᵖ (fun _ => M) i) ⟨w, hw⟩ (z i)

end INSimpleTests

variable {R : Type u} [Ring R]

/-- Right Ikeda–Nakayama and left FPF imply right simple-injectivity. -/
@[dart_ring_theorem]
theorem T_101842 : P_106.right R ∧ P_79.left R → P_107.right R :=
  fun ⟨hIN, hFPF⟩ => INSimpleTests.left_simple_injective hIN ((RingProperty.left_iff_right_op R).mp hFPF)

/-- The opposite-ring version. -/
theorem T_101842_left : P_106.left R ∧ P_79.right R → P_107.left R :=
  fun ⟨hIN, hFPF⟩ => INSimpleTests.left_simple_injective hIN hFPF

end DartLean

end
