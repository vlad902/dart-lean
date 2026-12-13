module

public import DartLean.Slop.CSContinuous.QuasiContinuousNonsingularSplit
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingTheorems.T_254
import TauCeti.Algebra.Module.FinitePresentation

/-! # Left nonsingular, quasi-continuous, coherent rings are left Ore

The central splitting from Goodearl, *Von Neumann Regular Rings*, §§13.14–13.17, and
Mohamed–Müller, *Continuous and Discrete Modules*, Theorem 2.8, gives an abelian
summand and a regular summand. A regular denominator is invertible on the regular
summand. Coherence makes the left ideal of Ore multipliers finitely generated.
On the abelian summand its generators have central idempotent supports, which allow
them to be patched into one regular multiplier. The held sources supply the
splitting and idempotent invariance used here. The Ore implication uses the
denominator argument below.
-/

@[expose] public section

namespace DartLean

namespace QCNonsingular

variable {R : Type*} [Ring R]

private def denominator (a s : R) : Ideal R :=
  Submodule.comap (LinearMap.mulRight R a) (Ideal.span {s})

private theorem mem_denominator {a s x : R} :
    x ∈ denominator a s ↔ ∃ y : R, y * s = x * a :=
  Ideal.mem_span_singleton'

private theorem fg_denominator (hco : P_87.left R) (a s : R) :
    (denominator a s).FG := by
  let fst := LinearMap.fst R R R
  let snd := LinearMap.snd R R R
  let f := (LinearMap.mulRight R a).comp fst - (LinearMap.mulRight R s).comp snd
  have hf (x y : R) : f (x, y) = x * a - y * s := rfl
  have hfG : f.range.FG := by
    rw [← Submodule.map_top]
    exact (Module.Finite.fg_top : (⊤ : Submodule R (R × R)).FG).map f
  have : Module.FinitePresentation R f.range := hco f.range hfG
  have hker := (Module.FinitePresentation.fg_ker_of_range f).map fst
  suffices heq : denominator a s = Submodule.map fst f.ker by rwa [heq]
  ext x
  rw [mem_denominator, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(x, y), LinearMap.mem_ker.mpr (sub_eq_zero.mpr hy.symm), rfl⟩
  · rintro ⟨⟨z, y⟩, hzy, rfl⟩
    exact ⟨y, (sub_eq_zero.mp ((hf z y).symm.trans (LinearMap.mem_ker.mp hzy))).symm⟩

private theorem essential_span_of_regular (hcs : IsCSRing R) {s : R}
    (hs : ∀ x : R, s * x = 0 → x = 0) : IsEssential (Ideal.span {s}) := by
  obtain ⟨e, he, hess⟩ := exists_idem_isEssentialIn hcs (Ideal.span {s})
  have hse := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
    (hess.le (Ideal.mem_span_singleton_self s))
  have h : e = 1 := sub_eq_zero.mp (hs (e - 1) (by rw [mul_sub, hse, mul_one, sub_self]))
  subst e
  simpa only [Ideal.span_singleton_one, isEssentialIn_top_iff] using hess

private theorem essential_denominator (hcs : IsCSRing R) (a : R) (s : nonZeroDivisors R) :
    IsEssential (denominator a (s : R)) := by
  have hs := isEssentialIn_top_iff.mpr
    (essential_span_of_regular hcs (mem_nonZeroDivisors_iff.mp s.property).1)
  apply isEssential_of_forall_exists_mul
  intro x hx
  by_cases hxa : x * a = 0
  · exact ⟨1, by rwa [one_mul], mem_denominator.mpr ⟨0, by rw [one_mul, hxa, zero_mul]⟩⟩
  · obtain ⟨r, hr, hrs⟩ := exists_smul_mem_of_isEssentialIn hs Submodule.mem_top hxa
    refine ⟨r, fun h => hr (by rw [smul_eq_mul, ← mul_assoc, h, zero_mul]), ?_⟩
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hrs
    exact mem_denominator.mpr ⟨y, by simpa only [smul_eq_mul, mul_assoc] using hy⟩

/-- On the abelian summand, each element has a central support that detects its left
annihilator. -/
private theorem exists_left_support (hcs : IsCSRing R) (hns : IsLeftNonsingular R)
    {h b : R} (hc : h ∈ Set.center R) (hab : IsAbelianAt h) (hb : b * h = b) :
    ∃ p : R, IsIdempotentElem p ∧ p ∈ Set.center R ∧ p * h = p ∧ p * b = b ∧
      ∀ x : R, x * b = 0 ↔ x * p = 0 := by
  obtain ⟨e, he, hann⟩ := exists_isIdempotentElem_leftAnnihilator hns hcs ({b} : Set R)
  have heann (x : R) : x * b = 0 ↔ x * e = x :=
    mem_leftAnnihilator_singleton.symm.trans (hann x)
  have hw : (1 - h) * b = 0 := by
    rw [sub_mul, one_mul, ← (Semigroup.mem_center_iff.mp hc) b, hb, sub_self]
  have hw' : (1 - h) * e = 1 - h := (heann _).mp hw
  have hp : (1 - e) * h = 1 - e := by
    have hzero : (1 - h) * (1 - e) = 0 := by
      rw [mul_sub, mul_one, hw', sub_self]
    rw [← (Semigroup.mem_center_iff.mp (one_sub_mem_center hc)) (1 - e),
      mul_sub, mul_one, sub_eq_zero] at hzero
    exact hzero.symm
  refine ⟨1 - e, he.one_sub, hab _ he.one_sub hp, hp, ?_, ?_⟩
  · rw [sub_mul, one_mul, (heann e).mpr he.eq, sub_zero]
  · intro x
    rw [heann, mul_sub, mul_one, sub_eq_zero, eq_comm]

private theorem mul_eq_zero_comm_on_abelian_summand (hcs : IsCSRing R) (hns : IsLeftNonsingular R)
    {h b : R} (hi : IsIdempotentElem h) (hc : h ∈ Set.center R) (hab : IsAbelianAt h)
    (hb : b * h = b) (x : R) : x * b = 0 ↔ b * x = 0 := by
  have hcomm := Semigroup.mem_center_iff.mp hc
  obtain ⟨p, _, hp, hph, hpb, hbp⟩ := exists_left_support hcs hns hc hab hb
  have hpcomm := Semigroup.mem_center_iff.mp hp
  constructor
  · intro hxb
    have hpx : p * x = 0 := by rw [← hpcomm x, ← hbp x]; exact hxb
    calc b * x = (b * p) * x := by rw [hpcomm b, hpb]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  · intro hbx
    have hxh : x * h * h = x * h := by rw [mul_assoc, hi.eq]
    obtain ⟨q, _, hq, _, hqxh, hxq⟩ := exists_left_support hcs hns hc hab hxh
    have hbq : b * q = 0 := (hxq b).mp (by rw [← mul_assoc, hbx, zero_mul])
    have hqp : q * p = 0 := (hbp q).mp (by rw [← (Semigroup.mem_center_iff.mp hq) b, hbq])
    apply (hbp x).mpr
    calc x * p = (x * h) * p := by rw [mul_assoc, ← hcomm p, hph]
      _ = (q * (x * h)) * p := by rw [hqxh]
      _ = (x * h) * (q * p) := by
        rw [← (Semigroup.mem_center_iff.mp hq) (x * h), mul_assoc]
      _ = 0 := by rw [hqp, mul_zero]

/-- Patch a finite set of generators while annihilation on each previously patched part
remains detectable. -/
private theorem patch_generators (hcs : IsCSRing R) (hns : IsLeftNonsingular R)
    {h : R} (hi : IsIdempotentElem h) (hc : h ∈ Set.center R) (hab : IsAbelianAt h)
    (D : Ideal R) (F : Finset R) (hF : (F : Set R) ⊆ D) :
    ∃ c ∈ D, c * h = c ∧ ∀ x : R, x * c = 0 → ∀ b ∈ F, x * (b * h) = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, D.zero_mem, zero_mul _, by simp⟩
  | @insert b F hbF ih =>
    obtain ⟨c, hcD, hch, hpatch⟩ := ih (fun t ht => hF (Finset.mem_insert_of_mem ht))
    obtain ⟨p, hp, hpc, _, hpc', hcp⟩ := exists_left_support hcs hns hc hab hch
    set r := (1 - p) * (b * h) with hr
    have hbh : b * h ∈ D := by
      rw [(Semigroup.mem_center_iff.mp hc) b]
      exact Ideal.mul_mem_left _ _ (hF (Finset.mem_insert_self _ _))
    have hrD : r ∈ D := Ideal.mul_mem_left _ _ hbh
    have hrh : r * h = r := by rw [hr, mul_assoc, mul_assoc b, hi.eq]
    have hpr : p * r = 0 := by rw [hr, ← mul_assoc, mul_sub, mul_one, hp.eq, sub_self, zero_mul]
    refine ⟨c + r, D.add_mem hcD hrD, by rw [add_mul, hch, hrh], fun x hx t ht => ?_⟩
    have hxc : x * c = 0 := by
      have hh := congrArg (p * ·) hx
      rwa [mul_zero, ← mul_assoc, ← (Semigroup.mem_center_iff.mp hpc) x, mul_assoc, mul_add, hpc',
        hpr, add_zero] at hh
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have hxp := (hcp x).mp hxc
      have hxr : x * r = 0 := by rwa [mul_add, hxc, zero_add] at hx
      simpa only [hr, ← mul_assoc, mul_sub, mul_one, hxp, sub_zero] using hxr
    · exact hpatch x hxc t ht

private theorem exists_regular_on_abelian_summand (hcs : IsCSRing R) (hns : IsLeftNonsingular R)
    {h : R} (hi : IsIdempotentElem h) (hc : h ∈ Set.center R) (hab : IsAbelianAt h)
    {D : Ideal R} (hD : IsEssential D) (hfg : D.FG) :
    ∃ c ∈ D, c * h = c ∧ (∀ x : R, x * c = 0 → x * h = 0) ∧
      (∀ x : R, c * x = 0 → h * x = 0) := by
  obtain ⟨F, hF⟩ := hfg
  have hF' : (F : Set R) ⊆ D := fun b hb => hF ▸ Ideal.subset_span hb
  obtain ⟨c, hcD, hch, hpatch⟩ := patch_generators hcs hns hi hc hab D F hF'
  have hann (b : R) (hb : b * h = b) (x : R) :=
    mul_eq_zero_comm_on_abelian_summand hcs hns hi hc hab hb x
  have hleft (x : R) (hx : x * c = 0) : x * h = 0 := by
    apply hns (x * h)
    apply IsEssential.mono _ hD
    rw [← hF, Ideal.span_le]
    intro b hb
    apply mem_leftAnnihilator_singleton.mpr
    rw [(Semigroup.mem_center_iff.mp hc) x, ← mul_assoc]
    exact (hann (b * h) (by rw [mul_assoc, hi.eq]) x).mp (hpatch x hx b hb)
  refine ⟨c, hcD, hch, hleft, fun x hx => ?_⟩
  rw [← (Semigroup.mem_center_iff.mp hc) x]
  exact hleft x ((hann c hch x).mpr hx)

private theorem complement_mem_denominator {h : R} (hi : IsIdempotentElem h)
    (hc : h ∈ Set.center R) (hreg : ∀ x : R, x * (1 - h) = x → ∃ y : R, x = x * y * x)
    (a : R) (s : nonZeroDivisors R) : 1 - h ∈ denominator a (s : R) := by
  let w := 1 - h
  have hw := hi.one_sub
  have hwcomm := Semigroup.mem_center_iff.mp (one_sub_mem_center hc)
  obtain ⟨y, hy⟩ := hreg ((s : R) * w) (by rw [mul_assoc, hw.eq])
  have hleft : w * y * ((s : R) * w) = w := by
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp s.property).1
    calc
      (s : R) * (w * y * ((s : R) * w) - w) =
          ((s : R) * w) * y * ((s : R) * w) - (s : R) * w := by noncomm_ring
      _ = 0 := by rw [← hy, sub_self]
  have hys : (w * y * w) * (s : R) = w := by
    rwa [hwcomm (s : R), ← mul_assoc] at hleft
  refine mem_denominator.mpr ⟨a * (w * y * w), ?_⟩
  rw [mul_assoc, hys, hwcomm a]

private theorem ore_of_coherent (hqc : QuasiContIC.IsQC R R)
    (hns : IsLeftNonsingular R) (hco : P_87.left R) : P_94.left R := by
  have hcs : IsCSRing R := hqc.c1
  obtain ⟨h, hi, hc, hab, hreg⟩ := exists_isQCSplit hqc hns
  refine ⟨T_254Aux.oreSetOfExists fun a s => ?_⟩
  set D := denominator a (s : R)
  obtain ⟨c, hcD, hch, hcl, hcr⟩ := exists_regular_on_abelian_summand hcs hns hi hc hab
    (essential_denominator hcs a s) (fg_denominator hco a s)
  let w := 1 - h
  have hwD : w ∈ D := complement_mem_denominator hi hc hreg a s
  obtain ⟨y, hy⟩ := mem_denominator.mp (D.add_mem hcD hwD)
  have hwh : w * h = 0 := by rw [sub_mul, one_mul, hi.eq, sub_self]
  have hcw : c * w = 0 := by rw [mul_sub, mul_one, hch, sub_self]
  have hdh : (c + w) * h = c := by rw [add_mul, hch, hwh, add_zero]
  have hdw : (c + w) * w = w := by rw [add_mul, hcw, hi.one_sub.eq, zero_add]
  refine ⟨⟨c + w, mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩⟩, y, hy.symm⟩
  · intro x hx
    have hc' : c * x = 0 := by
      rw [← hdh, mul_assoc, ← (Semigroup.mem_center_iff.mp hc) x, ← mul_assoc, hx, zero_mul]
    have hw' : w * x = 0 := by
      rw [← hdw, mul_assoc, ← (Semigroup.mem_center_iff.mp (one_sub_mem_center hc)) x,
        ← mul_assoc, hx, zero_mul]
    calc x = h * x + w * x := by rw [← add_mul, add_sub_cancel, one_mul]
      _ = 0 := by rw [hcr x hc', hw', add_zero]
  · intro x hx
    have hc' : x * c = 0 := by rw [← hdh, ← mul_assoc, hx, zero_mul]
    have hw' : x * w = 0 := by rw [← hdw, ← mul_assoc, hx, zero_mul]
    calc x = x * h + x * w := by rw [← mul_add, add_sub_cancel, mul_one]
      _ = 0 := by rw [hcl x hc', hw', add_zero]

end QCNonsingular

/-- A left nonsingular, left coherent, left quasi-continuous ring is left Ore. -/
@[dart_ring_theorem]
theorem T_102095 {R : Type*} [Ring R] :
    P_73.left R ∧ P_87.left R ∧ P_109.left R → P_94.left R :=
  fun ⟨hns, hco, hqc⟩ =>
    QCNonsingular.ore_of_coherent (QuasiContIC.isQC_of_P_109 hqc) hns hco

/-- A right nonsingular, right coherent, right quasi-continuous ring is right Ore. -/
theorem T_102095_mirror {R : Type*} [Ring R] :
    P_73.right R ∧ P_87.right R ∧ P_109.right R → P_94.right R :=
  T_102095 (R := Rᵐᵒᵖ)

end DartLean
