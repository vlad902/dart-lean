module

public import DartLean.Slop.RingTheorems.T_100652
public import DartLean.Slop.RingTheorems.T_101292
public import DartLean.Slop.RingProperties.P_94.Def
import Mathlib.Algebra.Module.FinitePresentation

@[expose] public section

namespace DartLean.BezoutQCOre

open QuasiContIC

universe u

variable {R : Type u} [Ring R]

private theorem isEssential_range_of_injective (hQC : IsQC R R) (hdf : ModDF R R)
    (f : R →ₗ[R] R) (hf : Function.Injective f) : IsEssential f.range := by
  obtain ⟨S, ⟨T, hST⟩, hS⟩ := hQC.c1 f.range
  have htop : IsCompl (⊤ : Submodule R R) ⊥ := isCompl_top_bot
  obtain ⟨e⟩ := nonempty_equiv_compl_of_essential hQC hdf htop hST
    (isEssentialIn_self _) hS (Submodule.topEquiv.trans (LinearEquiv.ofInjective f hf))
  have hT : T = ⊥ := by
    rw [eq_bot_iff]
    intro t ht
    have hz := e.symm.injective (Subsingleton.elim (e.symm ⟨t, ht⟩) (e.symm 0))
    exact congrArg Subtype.val hz
  exact isEssentialIn_top_iff.mp (show IsEssentialIn f.range ⊤ from
    (by simpa [hT] using hST.sup_eq_top : S = ⊤) ▸ hS)

private theorem regular_factors [IsBezout R] [IsDedekindFiniteMonoid R]
    (hQC : P_109.right R) {s y d : R} (hs : s ∈ nonZeroDivisors R)
    (h : y * d = s) : y ∈ nonZeroDivisors R ∧ d ∈ nonZeroDivisors R := by
  obtain ⟨hsR, hsL⟩ := mem_nonZeroDivisors_iff.mp hs
  have hyL (r : R) (hr : r * y = 0) : r = 0 :=
    hsL r (by rw [← h, ← mul_assoc, hr, zero_mul])
  have hdR (r : R) (hr : d * r = 0) : r = 0 :=
    hsR r (by rw [← h, mul_assoc, hr, mul_zero])
  have hdL (r : R) (hr : r * d = 0) : r = 0 := by
    let K : Ideal R := leftAnnihilator {d}
    have hK : r ∈ K := mem_leftAnnihilator_singleton.mpr hr
    by_contra hn
    have hKne : K ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨r, hK, hn⟩
    have hdis : Ideal.span {y} ⊓ K = ⊥ := by
      rw [eq_bot_iff]
      rintro z ⟨hz, hzK⟩
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      have hb : b = 0 := hsL b (by
        rw [← h, ← mul_assoc]
        exact mem_leftAnnihilator_singleton.mp hzK)
      simp [hb]
    exact BezoutMcCoyCorners.isEssential_span_of_left_regular hyL K hKne hdis
  let f : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := LinearMap.mulRight Rᵐᵒᵖ (MulOpposite.op d)
  have hf : Function.Injective f := LinearMap.ker_eq_bot.mp (by
    rw [eq_bot_iff]
    intro z hz
    exact MulOpposite.unop_injective (hdR _ (congrArg MulOpposite.unop hz)))
  let hdf : IsDedekindFiniteMonoid Rᵐᵒᵖ := MulOpposite.isDedekindFiniteMonoid_iff.mpr inferInstance
  have hEss := isEssential_range_of_injective (isQC_of_P_109 hQC)
    (modDF_of_isDedekindFiniteMonoid hdf) f hf
  have hyR (r : R) (hr : y * r = 0) : r = 0 := by
    let K : Ideal Rᵐᵒᵖ := leftAnnihilator {MulOpposite.op y}
    have hK : MulOpposite.op r ∈ K := mem_leftAnnihilator_singleton.mpr
      (MulOpposite.unop_injective hr)
    by_contra hn
    have hKne : K ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
      ⟨_, hK, fun hz => hn (congrArg MulOpposite.unop hz)⟩
    apply hEss K hKne
    rw [eq_bot_iff]
    rintro z ⟨⟨w, rfl⟩, hz⟩
    have hw : w = 0 := MulOpposite.unop_injective (hsR _ (by
      rw [← h, mul_assoc]
      exact congrArg MulOpposite.unop (mem_leftAnnihilator_singleton.mp hz)))
    simp [hw]
  exact ⟨mem_nonZeroDivisors_iff.mpr ⟨hyR, hyL⟩, mem_nonZeroDivisors_iff.mpr ⟨hdR, hdL⟩⟩

private def rowMap (x y : R) : R × R →ₗ[R] R :=
  (LinearMap.mulRight R x).coprod (LinearMap.mulRight R y)

/-- Over a stably finite ring a surjective endomorphism of the rank-two free module is injective. -/
private theorem row_injective (hstable : IsStablyFiniteRing R) (F : Module.End R (R × R))
    (hF : Function.Surjective F) : Function.Injective F := by
  let df : IsDedekindFiniteMonoid (Module.End R (R × R)) :=
    (MulEquivClass.isDedekindFiniteMonoid_iff
      (LinearEquiv.finTwoArrow R R).conjRingEquiv).mp
      (isStablyFiniteRing_iff_isDedekindFiniteMonoid_moduleEnd.mp hstable 2)
  obtain ⟨G, hG⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
  have hGF : G * F = 1 := mul_eq_one_comm.mp (show F * G = 1 from hG)
  exact Function.LeftInverse.injective (fun z => DFunLike.congr_fun hGF z)

/-- Normal form of an Ore equation in the directly finite case. The two rows span the
free module, a fact also needed to use the denominator on modules over this ring. -/
theorem exists_ore_rows [IsBezout R] [IsDedekindFiniteMonoid R] (hQC : P_109.right R)
    (a s : R) (hs : s ∈ nonZeroDivisors R) :
    ∃ d x y c b α β : R, x * d = a ∧ y * d = s ∧ α * x + β * y = 1 ∧
      c * x + b * y = 0 ∧ c ∈ nonZeroDivisors R ∧
      ∃ t v : R, c * t + b * v = 1 := by
  classical
  let I : Ideal R := Ideal.span {a, s}
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG I ⟨{a, s}, by simp [I]⟩).principal
  have haI : a ∈ I := Ideal.subset_span (by simp)
  have hsI : s ∈ I := Ideal.subset_span (by simp)
  have hdI : d ∈ I := hd ▸ Submodule.mem_span_singleton_self d
  rw [hd, Ideal.mem_span_singleton'] at haI hsI
  obtain ⟨x, hx⟩ := haI
  obtain ⟨y, hy⟩ := hsI
  obtain ⟨hyreg, hdreg⟩ := regular_factors hQC hs hy
  obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.mp hdI
  have hsplit : α * x + β * y = 1 := by
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp hdreg).2
    rw [sub_mul, one_mul, add_mul, mul_assoc, hx, mul_assoc, hy]
    exact sub_eq_zero.mpr hab
  let L := rowMap x y
  have hrow (p : R × R) : L p = p.1 * x + p.2 * y := rfl
  have hsection (q : R) : L (q * α, q * β) = q := by
    rw [hrow]
    rw [mul_assoc, mul_assoc, ← mul_add, hsplit, mul_one]
  have hsurj : Function.Surjective L := fun q => ⟨_, hsection q⟩
  let fst : R × R →ₗ[R] R := LinearMap.fst R R R
  let K : Ideal R := L.ker.map fst
  have hfg : K.FG := (Module.FinitePresentation.fg_ker L hsurj).map fst
  obtain ⟨c, hc⟩ := (IsBezout.isPrincipal_of_FG K hfg).principal
  have hcmem : c ∈ K := hc ▸ Ideal.mem_span_singleton_self c
  obtain ⟨⟨c', b⟩, hb, hcc⟩ := hcmem
  change c' = c at hcc
  subst c'
  have hkernel : c * x + b * y = 0 := hb
  have hfirst (p : R × R) (hp : L p = 0) (hz : p.1 = 0) : p = 0 := by
    have hpy : p.2 * y = 0 := by simpa [hrow, hz] using hp
    exact Prod.ext hz ((mem_nonZeroDivisors_iff.mp hyreg).2 _ hpy)
  let F : Module.End R (R × R) := (rowMap c α).prod (rowMap b β)
  have hF (p : R × R) : F p = (p.1 * c + p.2 * α, p.1 * b + p.2 * β) := rfl
  have hLF (p : R × R) : L (F p) = p.2 := by
    rw [hrow, hF]
    simp only [add_mul, mul_assoc]
    rw [add_add_add_comm, ← mul_add, ← mul_add, hkernel, hsplit, mul_zero, mul_one, zero_add]
  have hFsurj : Function.Surjective F := by
    intro p
    let q := L p
    let z := p - (q * α, q * β)
    have hz : L z = 0 := by simp [z, hsection, q]
    have hzmem : z.1 ∈ K := ⟨z, hz, rfl⟩
    rw [hc, Ideal.mem_span_singleton'] at hzmem
    obtain ⟨r, hr⟩ := hzmem
    have heq : z = (r * c, r * b) := by
      have hzero : z - (r * c, r * b) = 0 := hfirst _ (by
        rw [map_sub, hz, hrow]
        rw [mul_assoc, mul_assoc, ← mul_add, hkernel, mul_zero, sub_zero])
        (by change z.1 - r * c = 0; rw [hr, sub_self])
      exact sub_eq_zero.mp hzero
    refine ⟨(r, q), ?_⟩
    rw [hF]
    exact (sub_eq_iff_eq_add.mp heq).symm
  have hFinj := row_injective (T_100652 ⟨hQC, (inferInstance : IsDedekindFiniteMonoid R)⟩) F hFsurj
  have hcL (p : R) (hp : p * c = 0) : p = 0 := by
    have hpb : p * b = 0 := by
      have hh := hfirst (F (p, 0)) (hLF _) (by simp [hF, hp])
      simpa [hF] using congrArg Prod.snd hh
    have hh : F (p, 0) = F (0, 0) := by simp [hF, hp, hpb]
    exact congrArg Prod.fst (hFinj hh)
  have hcR (z : R) (hz : c * z = 0) : z = 0 := by
    obtain ⟨p, hp⟩ := hFsurj (0, 1)
    have hpy : p.2 = y := by rw [← hLF, hp, hrow]; simp
    have hpα : p.1 * c + y * α = 0 := by
      simpa [hF, hpy] using congrArg Prod.fst hp
    have hα : α * z = 0 := (mem_nonZeroDivisors_iff.mp hyreg).1 _ (by
      simpa [add_mul, mul_assoc, hz] using congrArg (· * z) hpα)
    obtain ⟨p', hp'⟩ := hFsurj (1, 0)
    have hp'α : p'.1 * c + p'.2 * α = 1 := congrArg Prod.fst hp'
    simpa [add_mul, mul_assoc, hz, hα] using (congrArg (· * z) hp'α).symm
  let G := (LinearEquiv.ofBijective F ⟨hFinj, hFsurj⟩).symm
  have hG : G (c, b) = (1, 0) := by
    have hpair : F (1, 0) = (c, b) := by simp [hF]
    rw [← hpair]
    exact G.apply_symm_apply (1, 0)
  have hpair : (c, b) = c • ((1, 0) : R × R) + b • ((0, 1) : R × R) := by simp
  have hcb : c * (G (1, 0)).1 + b * (G (0, 1)).1 = 1 := by
    rw [hpair, map_add, map_smul, map_smul] at hG
    exact congrArg Prod.fst hG
  exact ⟨d, x, y, c, b, α, β, hx, hy, hsplit, hkernel,
    mem_nonZeroDivisors_iff.mpr ⟨hcR, hcL⟩, _, _, hcb⟩

end DartLean.BezoutQCOre
