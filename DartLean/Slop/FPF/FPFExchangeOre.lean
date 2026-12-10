module

public import DartLean.Slop.FPF.FPFExchangeCoreTest
public import DartLean.Slop.FPF.FPFExchangeHullRange
public import DartLean.Slop.FPF.FPFHullTrace
public import DartLean.Slop.FPF.FPFN0Helpers
public import DartLean.Slop.Localization.OreStructureTheorems
public import DartLean.Slop.RingProperties.P_27.Def

@[expose] public section

/-! # Ore conditions from cyclic modules in the injective hull

The two Ore conditions use the same generator of the submodule spanned by the image of
(1) and a single hull element. One uses right multiplication by a denominator on the
hull. The other also uses stable range one and finite detection in simple right modules.
-/

namespace DartLean.FPFExchangeOre

open MulOpposite

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

/-- A multiplier that is injective on the regular module is invertible on its injective
hull when the hull endomorphism quotient is directly finite. -/
theorem isUnit_multiplier {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
    (hdf : IsDedekindFiniteMonoid
      (Module.End R E ⧸ QCNonIBN.singularIdeal R E)) {s : R}
    (hs : ∀ a : R, a * s = 0 → a = 0) : IsUnit (FPFHullTrace.multiplier hι (op s)) := by
  let A := Module.End R E
  let I := QCNonIBN.singularIdeal R E
  let π := Ideal.Quotient.mk I
  let f : A := FPFHullTrace.multiplier hι (op s)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hn
    apply hι.essential_range _ hn
    rw [eq_bot_iff]
    rintro z ⟨⟨r, hr⟩, hz⟩
    have hz' : f (ι r) = 0 := hr ▸ hz
    change FPFHullTrace.multiplier hι (op s) (ι r) = 0 at hz'
    rw [FPFHullTrace.multiplier_apply, unop_op, ← map_zero ι] at hz'
    have hr0 := hs r (hι.injective_map hz')
    exact (Submodule.mem_bot R).mpr (by rw [← hr, hr0, map_zero])
  obtain ⟨g, hg⟩ := hι.injective_module.out f hf LinearMap.id
  have hgf : g * f = 1 := LinearMap.ext hg
  have hπgf : π g * π f = 1 := by rw [← map_mul, hgf, map_one]
  have hfg : π f * π g = 1 := hdf.mul_eq_one_symm hπgf
  have hker : IsEssential (LinearMap.ker (f * g - 1)) := by
    apply QCNonIBN.mem_singularIdeal.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_mul, hfg, map_one, sub_self]
  have hu : IsUnit (f * g) := by
    simpa using InjectiveStablyFinite.isUnit_one_add_of_isEssential_ker hι.injective_module hker
  exact (Module.End.isUnit_iff _).mpr ⟨hf, fun z => by
    obtain ⟨x, hx⟩ := ((Module.End.isUnit_iff _).mp hu).2 z
    exact ⟨g x, hx⟩⟩

private theorem eq_of_smul_eq {v : E} (hv : ∀ a : R, a • v = 0 → a = 0)
    {a b : R} (h : a • v = b • v) : a = b :=
  sub_eq_zero.mp (hv (a - b) (by rw [sub_smul, h, sub_self]))

private theorem coefficients {ι : R →ₗ[R] E} {x v : E}
    (hv : ∀ a : R, a • v = 0 → a = 0)
    (hspan : Submodule.span R ({ι 1, x} : Set E) = Submodule.span R {v}) :
    ∃ a b y z : R, a • v = ι 1 ∧ b • v = x ∧ y * a + z * b = 1 := by
  have h1 : ι 1 ∈ Submodule.span R ({v} : Set E) :=
    hspan ▸ Submodule.subset_span (by simp)
  have hx : x ∈ Submodule.span R ({v} : Set E) :=
    hspan ▸ Submodule.subset_span (by simp)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx
  have hvm : v ∈ Submodule.span R ({ι 1, x} : Set E) :=
    hspan.symm ▸ Submodule.mem_span_singleton_self v
  obtain ⟨y, z, hsum⟩ := Submodule.mem_span_pair.mp hvm
  refine ⟨a, b, y, z, ha, hb, eq_of_smul_eq hv ?_⟩
  rw [add_smul, mul_smul, mul_smul, ha, hb, hsum, one_smul]

/-- Right Ore for a left regular module whose two-generator extensions in the hull are
free cyclic. -/
theorem P_94_right_of_cyclic_hull {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
    (hdf : IsDedekindFiniteMonoid
      (Module.End R E ⧸ QCNonIBN.singularIdeal R E))
    (hcyclic : ∀ x : E, ∃ v : E, (∀ a : R, a • v = 0 → a = 0) ∧
      Submodule.span R ({ι 1, x} : Set E) = Submodule.span R {v}) : P_94.right R := by
  apply PIROre.P_94_left_of_forall_exists
  intro r s hs
  let f := FPFHullTrace.multiplier hι (op s.unop)
  have hf := isUnit_multiplier hι hdf (mem_nonZeroDivisors_iff.mp
    (unop_mem_nonZeroDivisors hs)).2
  obtain ⟨w, hw⟩ := ((Module.End.isUnit_iff _).mp hf).2 (ι 1)
  let g := FPFHullTrace.multiplier hι (op r.unop)
  let x := g w
  have hsx : s.unop • x = ι r.unop := by
    change s.unop • g w = ι r.unop
    rw [← map_smul]
    have hsw : s.unop • w = ι 1 := by
      apply ((Module.End.isUnit_iff _).mp hf).1
      change f (s.unop • w) = f (ι 1)
      rw [map_smul, hw, FPFHullTrace.multiplier_apply, unop_op, one_mul, ← map_smul,
        smul_eq_mul, mul_one]
    rw [hsw, FPFHullTrace.multiplier_apply, unop_op, one_mul]
  obtain ⟨v, hv, hspan⟩ := hcyclic x
  obtain ⟨a, b, y, z, ha, hb, hab⟩ := coefficients hv hspan
  have heq : s.unop * b = r.unop * a := eq_of_smul_eq hv (by
    rw [mul_smul, mul_smul, hb, ha, hsx, ← map_smul, smul_eq_mul, mul_one])
  have hareg : a ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩
    · intro c hc
      have hbc : b * c = 0 := (mem_nonZeroDivisors_iff.mp (unop_mem_nonZeroDivisors hs)).1 _ (by
        rw [← mul_assoc, heq, mul_assoc, hc, mul_zero])
      rw [← one_mul c, ← hab, add_mul, mul_assoc, mul_assoc, hc, hbc, mul_zero, mul_zero, add_zero]
    · intro c hc
      have hzero : (c * a) • v = 0 := by rw [hc, zero_smul]
      rw [mul_smul, ha, ← map_smul, smul_eq_mul, mul_one] at hzero
      exact hι.injective_map (by simpa using hzero)
  exact ⟨op a, op_mem_nonZeroDivisors hareg, op b, unop_injective heq.symm⟩

/-- The factor on the left of a regular element cannot have a right annihilator.
The other factor is assumed to act injectively by right multiplication. The proof uses
a finite presentation whose generators record the finite core test in a maximal right ideal. -/
private theorem mem_nonZeroDivisors_leftFactor (h79 : P_79.left R)
    (htest : ∀ H : Ideal Rᵐᵒᵖ, H.IsMaximal → ∃ (n : ℕ) (r : Fin n → Rᵐᵒᵖ),
      ∀ t : Rᵐᵒᵖ, (∀ i, t * r i ∈ H) → ∀ a : Rᵐᵒᵖ, t * a ∈ H)
    {d p : R} (hs : d * p ∈ nonZeroDivisors R)
    (hp : ∀ a : R, a * p = 0 → a = 0) : d ∈ nonZeroDivisors R := by
  classical
  refine mem_nonZeroDivisors_iff.mpr ⟨?_, fun a ha =>
    (mem_nonZeroDivisors_iff.mp hs).2 a (by rw [← mul_assoc, ha, zero_mul])⟩
  intro x hx
  by_contra hx0
  let I : Ideal Rᵐᵒᵖ := leftAnnihilator {op x}
  have hI0 : I ≠ ⊤ := by
    intro h
    have h1 : (1 : Rᵐᵒᵖ) ∈ I := h ▸ Submodule.mem_top
    exact hx0 (by simpa using h1 (op x) (by simp))
  obtain ⟨H, hH, hIH⟩ := Ideal.exists_le_maximal I hI0
  obtain ⟨n, r, hr⟩ := htest H hH
  let B := Option (Fin n)
  let e (i : B) : B → R := fun j => if i = j then 1 else 0
  let ρ (i : Fin n) : B → R := p • e (some i) - (x * (r i).unop) • e none
  let N := Submodule.span R (Set.range ρ)
  let M := (B → R) ⧸ N
  have faith : FaithfulSMul R M := by
    refine ⟨fun {a b} hab => sub_eq_zero.mp ?_⟩
    have hab0 : (a - b) • N.mkQ (e none) = 0 := by rw [sub_smul, hab, sub_self]
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hab0
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hab0
    have hc0 (i : Fin n) : c i = 0 := by
      apply hp
      have h := congrFun hc (some i)
      have hd (j : Fin n) : (c j • ρ j) (some i) = if j = i then c i * p else 0 := by
        by_cases hji : j = i
        · subst j
          simp [ρ, e, Pi.smul_apply, smul_eq_mul]
        · have hs : (some j : B) ≠ some i := fun h => hji (Option.some.inj h)
          simp [ρ, e, hji, hs, Pi.smul_apply, smul_eq_mul]
      simpa [Finset.sum_apply, hd, e] using h
    simpa [hc0, e, Pi.smul_apply, smul_eq_mul] using congrFun hc none |>.symm
  have hmap (g : M →ₗ[R] R) : ∀ z, op (g z) ∈ FPFN0.core H := by
    let f := g ∘ₗ N.mkQ
    have hrel (i : Fin n) : p * f (e (some i)) = x * (r i).unop * f (e none) := by
      have hzero : f (ρ i) = 0 :=
        show g (N.mkQ (ρ i)) = 0 by
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2
            (Submodule.subset_span ⟨i, rfl⟩), map_zero]
      exact sub_eq_zero.mp (by simpa [ρ, map_sub, map_smul, smul_eq_mul] using hzero)
    have hsome (i : Fin n) : f (e (some i)) = 0 :=
      (mem_nonZeroDivisors_iff.mp hs).1 _ (by rw [mul_assoc, hrel, ← mul_assoc, ← mul_assoc, hx,
        zero_mul, zero_mul])
    have hnone : op (f (e none)) ∈ FPFN0.core H := by
      refine FPFN0.mem_core.mpr (hr _ fun i => hIH ?_)
      intro y hy
      obtain rfl : y = op x := by simpa using hy
      apply unop_injective
      simp only [unop_mul, unop_op, unop_zero]
      simpa [hsome, ← mul_assoc] using (hrel i).symm
    have he (i : B) : op (f (e i)) ∈ FPFN0.core H := by
      cases i with
      | none => exact hnone
      | some i => rw [hsome, op_zero]; exact (FPFN0.core H).zero_mem
    intro z
    obtain ⟨w, rfl⟩ := N.mkQ_surjective z
    change op (f w) ∈ FPFN0.core H
    rw [LinearMap.pi_apply_eq_sum_univ]
    change opAddEquiv (∑ i, w i • f (e i)) ∈ FPFN0.core H
    rw [map_sum]
    exact sum_mem fun i _ => (FPFN0.core H).mul_mem_right _ _ (he i)
  obtain ⟨k, f, hf⟩ := h79 M (Module.Finite.quotient R N) faith
  obtain ⟨z, hz⟩ := hf 1
  have hsum : ∑ i, LinearMap.single R (fun _ : Fin k => M) i (z i) = z :=
    Finset.univ_sum_single _
  have hone : (1 : Rᵐᵒᵖ) ∈ FPFN0.core H := by
    rw [← op_one, ← hz, ← hsum, map_sum]
    change opAddEquiv (∑ i, _) ∈ FPFN0.core H
    rw [map_sum]
    exact sum_mem fun i _ => hmap (f ∘ₗ LinearMap.single R (fun _ : Fin k => M) i) (z i)
  have h1 : (1 : Rᵐᵒᵖ) ∈ H := by simpa using FPFN0.mem_core.mp hone 1
  exact hH.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- A stable-range-one adjustment turns a unimodular pair with regular first entry
into a left Ore equation for that pair. -/
private theorem exists_left_multiple_of_unimodular (hsr : P_27 R) {d b y z : R}
    (hd : d ∈ nonZeroDivisors R) (hpair : y * d + z * b = 1) :
    ∃ t ∈ nonZeroDivisors R, ∃ a : R, t * b = a * d := by
  obtain ⟨k, hk⟩ := hsr d (z * b) y hpair
  let c := k * z
  have hw : IsUnit (d + c * b) := by simpa [c, mul_assoc] using hk
  obtain ⟨w, hw⟩ := hw
  let a := b * (↑w⁻¹ : R)
  let d' := d * (↑w⁻¹ : R)
  let t := 1 - a * c
  have haw : a * (w : R) = b := by simp [a, mul_assoc]
  have hdt : d' = 1 - c * a := by
    have hsum : d' + c * a = 1 := by
      change d * (↑w⁻¹ : R) + c * (b * (↑w⁻¹ : R)) = 1
      rw [← mul_assoc c, ← add_mul, ← hw, Units.mul_inv]
    exact eq_sub_of_add_eq hsum
  have htb : t * b = a * d := by
    calc t * b = b - a * (c * b) := by simp [t, sub_mul, mul_assoc]
      _ = a * ((w : R) - c * b) := by rw [mul_sub, haw]
      _ = a * d := by rw [hw, add_sub_cancel_right]
  have hta : t * a = a * d' := by
    simp only [a, d', ← mul_assoc t, htb]
    simp only [← mul_assoc]
  have hct : c * t = d' * c := by rw [hdt]; simp [t, mul_sub, sub_mul, mul_assoc]
  have hd' : d' ∈ nonZeroDivisors R := mul_mem hd w⁻¹.isUnit.mem_nonZeroDivisors
  refine ⟨t, mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩, a, htb⟩
  · intro x hx
    have hcx : c * x = 0 := (mem_nonZeroDivisors_iff.mp hd').1 _ (by
      rw [← mul_assoc, ← hct, mul_assoc, hx, mul_zero])
    simpa [t, sub_mul, mul_assoc, hcx] using hx
  · intro x hx
    have hxa : x * a = 0 := (mem_nonZeroDivisors_iff.mp hd').2 _ (by
      rw [mul_assoc, ← hta, ← mul_assoc, hx, zero_mul])
    simpa [t, mul_sub, ← mul_assoc, hxa] using hx

/-- Left Ore follows from cyclic hull extensions, stable range one, and finite detection
in the simple right modules. -/
theorem P_94_left_of_cyclic_hull {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
    (h79 : P_79.left R) (hsr : P_27 R)
    (hdf : IsDedekindFiniteMonoid
      (Module.End R E ⧸ QCNonIBN.singularIdeal R E))
    (hcyclic : ∀ x : E, ∃ v : E, (∀ a : R, a • v = 0 → a = 0) ∧
      Submodule.span R ({ι 1, x} : Set E) = Submodule.span R {v})
    (htest : ∀ H : Ideal Rᵐᵒᵖ, H.IsMaximal → ∃ (n : ℕ) (r : Fin n → Rᵐᵒᵖ),
      ∀ t : Rᵐᵒᵖ, (∀ i, t * r i ∈ H) → ∀ a : Rᵐᵒᵖ, t * a ∈ H) : P_94.left R := by
  apply PIROre.P_94_left_of_forall_exists
  intro r s hs
  let f := FPFHullTrace.multiplier hι (op s)
  have hf := (Module.End.isUnit_iff _).mp
    (isUnit_multiplier hι hdf (mem_nonZeroDivisors_iff.mp hs).2)
  obtain ⟨x, hx⟩ := hf.2 (ι r)
  obtain ⟨v, hv, hspan⟩ := hcyclic x
  obtain ⟨d, b, y, z, hd, hb, hdb⟩ := coefficients hv hspan
  have hdv : d • f v = ι s := by
    rw [← map_smul, hd, FPFHullTrace.multiplier_apply, unop_op, one_mul]
  have hbv : b • f v = ι r := by rw [← map_smul, hb]; exact hx
  let p := y * s + z * r
  have hpv : f v = ι p := by
    calc
      f v = (y * d + z * b) • f v := by rw [hdb, one_smul]
      _ = y • ι s + z • ι r := by rw [add_smul, mul_smul, mul_smul, hdv, hbv]
      _ = ι p := by rw [← map_smul, ← map_smul, ← map_add]; rfl
  have hdp : d * p = s := hι.injective_map (by
    rw [← smul_eq_mul, map_smul, ← hpv, hdv])
  have hbp : b * p = r := hι.injective_map (by
    rw [← smul_eq_mul, map_smul, ← hpv, hbv])
  have hp : ∀ a : R, a * p = 0 → a = 0 := by
    intro a ha
    apply hv a
    apply hf.1
    rw [map_smul, hpv, ← map_smul, smul_eq_mul, ha, map_zero, map_zero]
  have hreg := mem_nonZeroDivisors_leftFactor h79 htest (hdp.symm ▸ hs) hp
  obtain ⟨t, ht, a, ha⟩ := exists_left_multiple_of_unimodular hsr hreg hdb
  exact ⟨t, ht, a, by rw [← hbp, ← hdp, ← mul_assoc, ha, mul_assoc]⟩

/-- The simple Artinian right primitive quotients give finite detection in
the simple right modules. -/
theorem exists_core_test_of_exchange {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
    (h47 : P_47 R) (h79 : P_79.left R) (H : Ideal Rᵐᵒᵖ) (hH : H.IsMaximal) :
    ∃ (n : ℕ) (r : Fin n → Rᵐᵒᵖ),
      ∀ t : Rᵐᵒᵖ, (∀ i, t * r i ∈ H) → ∀ a : Rᵐᵒᵖ, t * a ∈ H := by
  have := FPFExchangeHull.primitive_semisimple_op hι h47 h79 H hH
  apply exists_core_test_of_artinian H (Module.annihilator Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ H))
  intro a ha
  have h := Module.mem_annihilator.mp ha (H.mkQ 1)
  rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  exact h

/-- The two Ore tests share the same cyclic hull hypothesis. Stable range one and
the primitive quotient tests supply the additional input for the same-side Ore test. -/
theorem bilateral_of_cyclic_hull {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
    (h47 : P_47 R) (h79 : P_79.left R)
    (hcyclic : ∀ x : E, ∃ v : E, (∀ a : R, a • v = 0 → a = 0) ∧
      Submodule.span R ({ι 1, x} : Set E) = Submodule.span R {v}) :
    P_94.left R ∧ P_94.right R := by
  let Q := Module.End R E ⧸ QCNonIBN.singularIdeal R E
  obtain ⟨e, he, hab, hfull⟩ := FPFHullTrace.exists_full_abelianIdem hι h79
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
    (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hι.injective_module)
  let : IsStablyFiniteRing Q := (P_42.symmetric_iff Q).mpr
    (FPFHullInvariant.isStablyFiniteRing_of_full_abelian hreg he hab hfull)
  have hdf : IsDedekindFiniteMonoid Q := inferInstance
  obtain ⟨k, -, hk⟩ := FPFHullInvariant.exists_pow_eq_zero_of_full_abelian hreg he hab hfull
  have hsr := FPFExchangeHull.stableRange hι h47 hk
  exact ⟨P_94_left_of_cyclic_hull hι h79 hsr hdf hcyclic (exists_core_test_of_exchange hι h47 h79),
    P_94_right_of_cyclic_hull hι hdf hcyclic⟩

end DartLean.FPFExchangeOre
