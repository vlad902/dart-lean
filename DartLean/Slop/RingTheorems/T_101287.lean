module

public import DartLean.Slop.Divisibility.BezoutOreHelpers
public import DartLean.Slop.RingTheorems.T_101222
public import Mathlib.Algebra.Module.Projective

@[expose] public section

/-! # Left Bézout and finite right uniform dimension imply left Ore

A normalized presentation `α x + β y = 1` with `y` regular gives a split row map
`(p, q) ↦ p x + q y`. Its kernel is cyclic because projection to the first coordinate is
injective on the kernel, which is finitely generated. A generator together with the
splitting row gives a surjective endomorphism of the free module of rank two. Finite
uniform dimension forces that split surjection to be injective. The generator of the
original row map's kernel then has regular first coordinate.

Finite right uniform dimension gives both finite left uniform dimension by `T_101222_right`
and regularity of the normalized coefficient `y` by `BezoutOre.H_of_P_85_right`.
The Ore argument is a direct proof.
-/

namespace DartLean

namespace BezoutOre

variable {R : Type*} [Ring R]

private theorem injective_of_split_surjective {M : Type*} [AddCommGroup M] [Module R M]
    (hdim : HasFiniteUniformDimension R M) (f g : M →ₗ[R] M)
    (hfg : Function.LeftInverse f g) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hker
  have hdis : Disjoint g.range f.ker := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ hx
    change f (g x) = 0 at hx
    rw [hfg x] at hx
    simp [hx]
  obtain ⟨n, E, hn, hE, -⟩ := exists_isUniformSum_udim hdim
  have hchain : HasIndepChain n g.range := by
    have h := (hE.hasIndepChain.mono (le_top : E ≤ ⊤)).map hfg.injective
    rwa [Submodule.map_top] at h
  have hlt := CampsDicks.udimIn_lt_udimIn_sup hdim hdis hker
  exact ((hn ▸ hasIndepChain_le_udimIn hchain : udim R M ≤ udimIn g.range).trans_lt
    (hlt.trans_le (udimIn_le_udim _))).false

/-- A normalized left Bézout relation with regular second coefficient has a relation
whose first coefficient is regular. -/
private theorem exists_regular_relation [IsBezout R] (hdim : HasFiniteUniformDimension R R)
    {x y α β : R} (h1 : α * x + β * y = 1) (hyL : ∀ z, z * y = 0 → z = 0)
    (hyR : ∀ z, y * z = 0 → z = 0) :
    ∃ c ∈ nonZeroDivisors R, ∃ b, c * x + b * y = 0 := by
  let f : R × R →ₗ[R] R :=
    (LinearMap.mulRight R x).coprod (LinearMap.mulRight R y)
  let g : R →ₗ[R] R × R :=
    (LinearMap.mulRight R α).prod (LinearMap.mulRight R β)
  have hf (v : R × R) : f v = v.1 * x + v.2 * y := rfl
  have hg (r : R) : g r = (r * α, r * β) := rfl
  have hfg (r : R) : f (g r) = r := by
    rw [hf, hg]
    change r * α * x + r * β * y = r
    rw [mul_assoc, mul_assoc, ← mul_add, h1, mul_one]
  let p : R × R →ₗ[R] R × R := LinearMap.id - g.comp f
  have hp (v : R × R) : f (p v) = 0 := by
    change f (v - g (f v)) = 0
    rw [map_sub, hfg, sub_self]
  have hpker : p.range = f.ker := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact hp v
    · intro v hv
      change f v = 0 at hv
      exact ⟨v, by change v - g (f v) = v; rw [hv, map_zero, sub_zero]⟩
  let J : Ideal R := f.ker.map (LinearMap.fst R R R)
  have hJ : J.FG := by
    change (f.ker.map _).FG
    rw [← hpker, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top.map p).map _
  obtain ⟨c, hc⟩ := (IsBezout.isPrincipal_of_FG J hJ).principal
  obtain ⟨v, hv, hvc⟩ : c ∈ J := hc ▸ Ideal.mem_span_singleton_self c
  have hvc' : v.1 = c := hvc
  have hv' : f v = 0 := hv
  have hker (w : R × R) (hw : f w = 0) : ∃ r : R, r • v = w := by
    have hwJ : w.1 ∈ J := ⟨w, hw, rfl⟩
    rw [hc] at hwJ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hwJ
    have hr' : (r • v).1 = w.1 := by change r * v.1 = w.1; rw [hvc', hr]
    have hz : f (r • v) = 0 := by rw [map_smul, hv', smul_zero]
    have he : (r • v).2 * y = w.2 * y := by
      rw [hf, hr'] at hz
      rw [hf] at hw
      exact add_left_cancel (hz.trans hw.symm)
    have he2 := hyL ((r • v).2 - w.2) (by rw [sub_mul, he, sub_self])
    exact ⟨r, Prod.ext hr' (sub_eq_zero.mp he2)⟩
  let F : R × R →ₗ[R] R × R :=
    (LinearMap.toSpanSingleton R (R × R) v).coprod g
  have hF (w : R × R) : F w = w.1 • v + g w.2 := rfl
  have hfF (w : R × R) : f (F w) = w.2 := by
    rw [hF, map_add, map_smul, hv', hfg, smul_zero, zero_add]
  have hsurj : Function.Surjective F := by
    intro w
    obtain ⟨r, hr⟩ := hker (p w) (hp w)
    refine ⟨(r, f w), ?_⟩
    rw [hF]
    change r • v + g (f w) = w
    rw [hr]
    change w - g (f w) + g (f w) = w
    exact sub_add_cancel _ _
  obtain ⟨G, hG⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hinj := injective_of_split_surjective (hasFiniteUniformDimension_prod hdim hdim) F G
    (fun w => LinearMap.congr_fun hG w)
  have hcL (r : R) (hr : r * c = 0) : r = 0 := by
    have hz : (r • v).1 = 0 := by change r * v.1 = 0; rw [hvc', hr]
    have hw : f (r • v) = 0 := by rw [map_smul, hv', smul_zero]
    have hn : (r • v).2 = 0 := hyL _ (by rwa [hf, hz, zero_mul, zero_add] at hw)
    have hrF : F (r, 0) = 0 := by rw [hF, Prod.snd, map_zero, add_zero]; exact Prod.ext hz hn
    exact congrArg Prod.fst (hinj (hrF.trans F.map_zero.symm))
  have hcR (w : R) (hw : c * w = 0) : w = 0 := by
    obtain ⟨z, hz⟩ := hsurj (0, 1)
    have hzy : z.2 = y := by rw [← hfF, hz, hf]; simp
    have hd : y * (α * w) = 0 := by
      have hz1 : z.1 * c + z.2 * α = 0 := by
        have h := congrArg Prod.fst hz
        rw [hF, hg] at h
        change z.1 * v.1 + z.2 * α = 0 at h
        rwa [hvc'] at h
      have h := congrArg (· * w) hz1
      rw [add_mul, mul_assoc, hw, mul_zero, zero_add, mul_assoc, hzy, zero_mul] at h
      exact h
    have hαw := hyR _ hd
    obtain ⟨z, hz⟩ := hsurj (1, 0)
    have hz1 : z.1 * c + z.2 * α = 1 := by
      have h := congrArg Prod.fst hz
      rw [hF, hg] at h
      change z.1 * v.1 + z.2 * α = 1 at h
      rwa [hvc'] at h
    have h := congrArg (· * w) hz1
    rw [add_mul, mul_assoc, hw, mul_zero, zero_add, mul_assoc, hαw, mul_zero, one_mul] at h
    exact h.symm
  exact ⟨c, mem_nonZeroDivisors_iff.mpr ⟨hcR, hcL⟩, v.2, by simpa only [hf, hvc'] using hv'⟩

/-- In a left Bézout ring of finite left uniform dimension, the left Ore condition
follows if regularity of `d` and `y * d` forces the right annihilator of `y` to vanish. -/
theorem P_94_left_of_saturation (hdim : HasFiniteUniformDimension R R) [IsBezout R]
    (H : ∀ d y : R, d ∈ nonZeroDivisors R → y * d ∈ nonZeroDivisors R →
      ∀ w : R, y * w = 0 → w = 0) : P_94.left R := by
  refine ⟨T_254Aux.oreSetOfExists fun a s => ?_⟩
  obtain ⟨hsR, hsL⟩ := mem_nonZeroDivisors_iff.mp s.property
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {a} ⊔ Ideal.span {(s : R)})
    ((Submodule.fg_span_singleton a).sup (Submodule.fg_span_singleton _))).principal
  have hmem : ∀ z, z ∈ Ideal.span {a} ⊔ Ideal.span {(s : R)} ↔ ∃ c, c * d = z := fun z => by
    rw [hd]; exact Ideal.mem_span_singleton'
  obtain ⟨x, hx⟩ := (hmem a).mp (Submodule.mem_sup_left (Ideal.mem_span_singleton_self a))
  obtain ⟨y, hy⟩ := (hmem s).mp (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  obtain ⟨m₁, hm₁, m₂, hm₂, hαβ⟩ := Submodule.mem_sup.mp ((hmem d).mpr ⟨1, one_mul d⟩)
  obtain ⟨α, rfl⟩ := Ideal.mem_span_singleton'.mp hm₁
  obtain ⟨β, rfl⟩ := Ideal.mem_span_singleton'.mp hm₂
  have hdR : ∀ w, d * w = 0 → w = 0 := fun w hw =>
    hsR w (by rw [← hy, mul_assoc, hw, mul_zero])
  have hyL : ∀ z, z * y = 0 → z = 0 := fun z hz =>
    hsL z (by rw [← hy, ← mul_assoc, hz, zero_mul])
  have hdL : ∀ w, w * d = 0 → w = 0 := by
    intro w hw
    by_contra hw0
    obtain ⟨p, q, hpq, hne⟩ := exists_mul_eq_mul_ne_zero hdim hyL hw0
    have : p = 0 := hsL p (by rw [← hy, ← mul_assoc, hpq, mul_assoc, hw, mul_zero])
    exact hne (by rw [this, zero_mul])
  have hdreg : d ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff.mpr ⟨hdR, hdL⟩
  have hyd : y * d ∈ nonZeroDivisors R := by rw [hy]; exact s.property
  have hyR : ∀ w, y * w = 0 → w = 0 := H d y hdreg hyd
  have h1 : α * x + β * y = 1 := by
    have : (α * x + β * y - 1) * d = 0 := by
      calc (α * x + β * y - 1) * d = α * (x * d) + β * (y * d) - d := by noncomm_ring
        _ = 0 := by rw [hx, hy, hαβ, sub_self]
    exact sub_eq_zero.mp (hdL _ this)
  obtain ⟨c, hc, b, hcb⟩ := exists_regular_relation hdim h1 hyL hyR
  refine ⟨⟨c, hc⟩, -b, ?_⟩
  change c * a = -b * ↑s
  rw [← hx, ← hy, ← mul_assoc, ← mul_assoc, neg_mul, eq_neg_of_add_eq_zero_left hcb]

end BezoutOre

/-- A left Bézout ring of finite right uniform dimension is left Ore. -/
@[dart_ring_theorem]
theorem T_101287 {R : Type*} [Ring R] :
    P_67.left R ∧ P_85.right R → P_94.left R := by
  rintro ⟨hb, hdim⟩
  have : IsBezout R := hb
  exact BezoutOre.P_94_left_of_saturation (T_101222_right ⟨hb, hdim⟩)
    (BezoutOre.H_of_P_85_right hdim)

/-- A right Bézout ring of finite left uniform dimension is right Ore. -/
theorem T_101287_right {R : Type*} [Ring R] :
    P_67.right R ∧ P_85.left R → P_94.right R :=
  fun ⟨hb, hdim⟩ => T_101287 (R := Rᵐᵒᵖ) ⟨hb, (RingProperty.left_iff_right_op R).mp hdim⟩

end DartLean
