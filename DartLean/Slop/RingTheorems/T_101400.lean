module

public import DartLean.Slop.Distributive.OreDomainDistributive
public import DartLean.Slop.RingTheorems.T_59
public import DartLean.Slop.RingTheorems.T_100218
public import DartLean.Slop.Distributive.DistributivePiRegularHelpers

@[expose] public section

/-! # Right distributivity, left semiheredity and left Ore imply left distributivity

The principal annihilator idempotent makes every nonzero element of a Pierce stalk
the image of a regular element. The stalk therefore is a domain and inherits the
left Ore condition. Dual bases descend to the stalk, so the domain theorem applies.
Stephenson's criterion then patches over the centre; the domain case is
`OreDomainDistributive.P_104_left_of_P_71_left`.

This is a project proof. The domain-case literature (Tuganbaev 1998; Brungs 1976;
Gräter 1983; Alajbegović–Dubrovin 1990) does not give the general implication with zero divisors.
-/

namespace DartLean
namespace DistributivePierceOre

open MulOpposite AbelianSAMax DistribPiReg

universe u
variable {R : Type u} [Ring R]

local notation "Z" => Subring.center R

private theorem support (hab : P_40 R) (hr : P_72.left R) (a : R) :
    ∃ e : Z, IsIdempotentElem e ∧ (e : R) * a = 0 ∧ a + (e : R) ∈ nonZeroDivisors R := by
  have : IsReduced R := (P_10_and_P_72_right_of_P_72_left_of_P_40 hr hab).1
  obtain ⟨e, he, hann⟩ := P_72_left_iff_exists_isIdempotentElem.mp hr a
  have hmem (r : R) : r * a = 0 ↔ r ∈ Ideal.span {e} := by
    rw [← hann, mem_leftAnnihilator_singleton]
  have hea := (hmem e).mpr (Ideal.mem_span_singleton_self e)
  have hec : e ∈ Subring.center R := by
    rw [Subring.mem_center_iff]
    intro r
    exact (hab e he r).symm
  have hleft (z : R) (hz : z * (a + e) = 0) : z = 0 := by
    have hze := congrArg (· * e) hz
    have hae : a * e = 0 := (ReducedAnn.mul_eq_zero_comm).mp hea
    rw [zero_mul, mul_add, add_mul, mul_assoc, hae, mul_zero, mul_assoc, he.eq,
      zero_add] at hze
    rw [mul_add, hze, add_zero] at hz
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ((hmem z).mp hz)
    rwa [mul_assoc, he.eq] at hze
  exact ⟨⟨e, hec⟩, Subtype.ext he.eq, hea,
    mem_nonZeroDivisors_iff.mpr ⟨fun z hz => hleft z ((ReducedAnn.mul_eq_zero_comm).mp hz), hleft⟩⟩

variable (𝔪 : Ideal (Subring.center R))
local notation "Q" => R ⧸ pierceIdeal 𝔪
local notation "π" => Ideal.Quotient.mk (pierceIdeal 𝔪)

private theorem map_regular {s : R} (hs : s ∈ nonZeroDivisors R) :
    π s ∈ nonZeroDivisors Q := by
  rw [mem_nonZeroDivisors_iff] at hs ⊢
  constructor
  · intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
    obtain ⟨e, heM, he, heq⟩ := hy
    have hxe : s * (x - x * (e : R)) = 0 := by rw [mul_sub, ← mul_assoc, heq, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨e, heM, he, (sub_eq_zero.mp (hs.1 _ hxe)).symm⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
    obtain ⟨e, heM, he, heq⟩ := hy
    have hec := (Subring.mem_center_iff.mp e.property) s
    rw [mul_assoc, hec, ← mul_assoc] at heq
    have hxe : (x - x * (e : R)) * s = 0 := by rw [sub_mul, heq, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨e, heM, he, (sub_eq_zero.mp (hs.2 _ hxe)).symm⟩

private theorem exists_regular_preimage (hM : 𝔪.IsMaximal) (hab : P_40 R) (hr : P_72.left R)
    {x : Q} (hx : x ≠ 0) :
    ∃ a : R, a ∈ nonZeroDivisors R ∧ π a = x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨e, he, hea, har⟩ := support hab hr a
  have heM : e ∈ 𝔪 := by
    by_contra hn
    apply hx
    have hh := congrArg π hea
    rwa [map_mul, mk_eq_one_of_notMem hM.isPrime he hn, one_mul, map_zero] at hh
  exact ⟨a + e, har, by rw [map_add, mk_eq_zero_of_mem he heM, add_zero]⟩

private theorem domain (hM : 𝔪.IsMaximal) (hab : P_40 R) (hr : P_72.left R) :
    IsDomain Q := by
  have h1 : (1 : Q) ≠ 0 := by
    intro h
    rw [← map_one π, Ideal.Quotient.eq_zero_iff_mem] at h
    obtain ⟨e, heM, _, heq⟩ := h
    rw [one_mul] at heq
    exact hM.ne_top ((Ideal.eq_top_iff_one _).2 (show (1 : Z) ∈ 𝔪 from
      (Subtype.ext heq : e = 1) ▸ heM))
  let : Nontrivial Q := ⟨1, 0, h1⟩
  let : NoZeroDivisors Q := ⟨fun {x y} hxy => by
    by_cases hx : x = 0
    · exact Or.inl hx
    · obtain ⟨a, ha, rfl⟩ := exists_regular_preimage 𝔪 hM hab hr hx
      exact Or.inr ((mem_nonZeroDivisors_iff.mp (map_regular 𝔪 ha)).1 _ hxy)⟩
  exact NoZeroDivisors.to_isDomain Q

private theorem ore (hM : 𝔪.IsMaximal) (hab : P_40 R) (hr : P_72.left R)
    (h94 : P_94.left R) : P_94.left Q := by
  let : IsDomain Q := domain 𝔪 hM hab hr
  refine SerialOre.P_94_left_of_forall_exists fun r s hs => ?_
  obtain ⟨a, ha, rfl⟩ := exists_regular_preimage 𝔪 hM hab hr (nonZeroDivisors.coe_ne_zero ⟨s, hs⟩)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨h⟩ := h94
  let : OreLocalization.OreSet (nonZeroDivisors R) := h
  let a' : nonZeroDivisors R := ⟨a, ha⟩
  refine ⟨π (h.oreDenom b a' : R), map_regular 𝔪 (h.oreDenom b a').property,
    π (h.oreNum b a'), ?_⟩
  simpa only [map_mul] using congrArg π (h.ore_eq b a')

/-- A linear form vanishes modulo the stalk ideal on any vector killed by the
quotient, since a central idempotent in the kernel fixes that vector. -/
private theorem map_form_eq {J : Ideal R} (f : J →ₗ[R] R) {x y : J}
    (h : π (x : R) = π (y : R)) : π (f x) = π (f y) := by
  have hmem := Ideal.Quotient.eq.mp h
  obtain ⟨e, heM, he, hfix⟩ := hmem
  have hsmul : (e : R) • (x - y) = x - y := by
    apply Subtype.ext
    change (e : R) * ((x : R) - (y : R)) = (x : R) - (y : R)
    rw [← (Subring.mem_center_iff.mp e.property) _, hfix]
  apply Ideal.Quotient.eq.mpr
  refine ⟨e, heM, he, ?_⟩
  rw [← map_sub, (Subring.mem_center_iff.mp e.property), ← smul_eq_mul, ← map_smul, hsmul]

private theorem semihereditary (h71 : P_71.left R) : P_71.left Q := by
  classical
  intro I hI
  obtain ⟨s, hs⟩ := hI
  let v : s → R := fun i => Function.surjInv
    (Ideal.Quotient.mk_surjective (I := pierceIdeal 𝔪)) (i : Q)
  have hv (i : s) : π (v i) = (i : Q) :=
    Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := pierceIdeal 𝔪)) _
  let J : Ideal R := Ideal.span (Set.range v)
  have hm : J.map π = I := by
    rw [Ideal.map_span, ← hs, ← Set.range_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      change π (v i) ∈ (s : Set Q)
      rw [hv]
      exact i.property
    · intro hx
      exact ⟨⟨x, hx⟩, hv ⟨x, hx⟩⟩
  have hJ (x : J) : π (x : R) ∈ I := hm ▸ Ideal.mem_map_of_mem π x.property
  let q : J → I := fun x => ⟨π (x : R), hJ x⟩
  have hq : Function.Surjective q := by
    intro y
    have hmem : (y : Q) ∈ J.map π := by rw [hm]; exact y.property
    obtain ⟨x, hx, hxy⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hmem
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have : Module.Projective R J := h71 _ (Submodule.fg_span (Set.finite_range v))
  obtain ⟨f, hf⟩ := OreDomainDistributive.exists_dual_basis v
  let g (i : s) (y : I) : Q := π (f i (Function.surjInv hq y))
  have hg (i : s) (x : J) : g i (q x) = π (f i x) :=
    map_form_eq 𝔪 (f i) (congrArg Subtype.val (Function.surjInv_eq hq (q x)))
  let gi (i : s) : I →ₗ[Q] Q := {
    toFun := g i
    map_add' y z := by
      obtain ⟨x, rfl⟩ := hq y
      obtain ⟨w, rfl⟩ := hq z
      have hqadd : q (x + w) = q x + q w := Subtype.ext (map_add π _ _)
      rw [← hqadd, hg, hg, hg, map_add, map_add]
    map_smul' c y := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨x, rfl⟩ := hq y
      have hqsmul : q (a • x) = π a • q x := Subtype.ext (map_mul π _ _)
      rw [← hqsmul, hg, hg, map_smul, smul_eq_mul, map_mul]
      rfl
    }
  have hgi (i : s) (x : J) : gi i (q x) = π (f i x) := hg i x
  let fr : (s → Q) →ₗ[Q] I := ∑ i,
    (LinearMap.proj i : (s → Q) →ₗ[Q] Q).smulRight ⟨(i : Q), hs ▸ Ideal.subset_span i.property⟩
  let re : I →ₗ[Q] (s → Q) := LinearMap.pi gi
  refine Module.Projective.of_split re fr ?_
  ext y
  obtain ⟨x, rfl⟩ := hq y
  change (fr (re (q x)) : Q) = π (x : R)
  have hh := congrArg π (hf x)
  rw [map_sum] at hh
  simp only [map_mul, hv] at hh
  simpa only [fr, re, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    LinearMap.pi_apply, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, hgi] using hh.symm

theorem distributive (hd : P_104.right R) (h71 : P_71.left R) (h94 : P_94.left R) :
    P_104.left R := by
  have hab : P_40 R := (P_40.symmetric_iff R).mpr (P_40_of_distrib (R := Rᵐᵒᵖ) hd)
  have hr := T_59 h71
  refine DuoDistributive.distrib_of_exists_mul_mem fun x y => ?_
  let A : Ideal R := Submodule.comap (LinearMap.mulRight R y) (Ideal.span {x})
  let B : Ideal R := Submodule.comap (LinearMap.mulRight R x) (Ideal.span {y})
  let N := A ⊔ B
  suffices hN : (1 : R) ∈ N by
    obtain ⟨c, hc, d, hh, he⟩ := Submodule.mem_sup.mp hN
    refine ⟨c, hc, ?_⟩
    rw [← he, add_sub_cancel_left]
    exact hh
  by_contra hn
  let C := N.comap (Subring.center R).subtype
  have hC : C ≠ ⊤ := fun h => hn ((Ideal.eq_top_iff_one C).mp h)
  obtain ⟨m, hm, hCm⟩ := Ideal.exists_le_maximal C hC
  let πm := Ideal.Quotient.mk (pierceIdeal m)
  have hdom : IsDomain (R ⧸ pierceIdeal m) := domain m hm hab hr
  have hd' := PIRDistributive.P_104_right_of_surjective πm Ideal.Quotient.mk_surjective hd
  have hD := OreDomainDistributive.P_104_left_of_P_71_left ⟨hdom, ore m hm hab hr h94, hd', semihereditary m h71⟩
  obtain ⟨c', a', b', hca, hcb⟩ := DistributiveHelpers.exists_stephenson hD (πm y) (πm x)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
  obtain ⟨e, -, hem, he⟩ := exists_of_mk_eq_zero hm (z := c * y - a * x)
    (by change πm (c * y - a * x) = 0; rw [map_sub, map_mul, map_mul, hca, sub_self])
  obtain ⟨f, -, hfm, hf⟩ := exists_of_mk_eq_zero hm (z := (1 - c) * x - b * y)
    (by change πm ((1 - c) * x - b * y) = 0; rw [map_sub, map_mul, map_sub, map_one, map_mul, hcb, sub_self])
  have hcentral (p : Z) (r : R) : r * (p : R) = (p : R) * r :=
    (Subring.mem_center_iff.mp p.property) r
  have hpA : ((e * f : Z) : R) * c ∈ A := by
    change (((e : R) * (f : R)) * c) * y ∈ Ideal.span {x}
    have he' : (e : R) * (c * y - a * x) = 0 := by rw [← hcentral e _, he]
    have hmain : (((e : R) * (f : R)) * c) * y =
        (((e : R) * (f : R)) * a) * x := by
      rw [hcentral f, mul_assoc (f : R) (e : R), mul_assoc (f : R) (e : R),
        mul_assoc (f : R), mul_assoc (f : R), mul_assoc (e : R), mul_assoc (e : R)]
      congr 1
      exact sub_eq_zero.mp (by rwa [mul_sub] at he')
    rw [hmain]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x)
  have hpB : ((e * f : Z) : R) * (1 - c) ∈ B := by
    change (((e : R) * (f : R)) * (1 - c)) * x ∈ Ideal.span {y}
    have hf' : (f : R) * ((1 - c) * x - b * y) = 0 := by rw [← hcentral f _, hf]
    have hmain : (((e : R) * (f : R)) * (1 - c)) * x =
        (((e : R) * (f : R)) * b) * y := by
      simp only [mul_assoc]
      congr 1
      exact sub_eq_zero.mp (by rwa [mul_sub] at hf')
    rw [hmain]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self y)
  have hpm : e * f ∈ m := hCm (show ((e * f : Z) : R) ∈ N from
    Submodule.mem_sup.mpr ⟨_, hpA, _, hpB, by rw [← mul_add, add_sub_cancel, mul_one]⟩)
  exact (hm.isPrime.mem_or_mem hpm).elim hem hfm

end DistributivePierceOre

/-- Right distributivity, left semiheredity and left Ore imply left distributivity. -/
@[dart_ring_theorem]
theorem T_101400 {R : Type u} [Ring R] :
    P_104.right R ∧ P_71.left R ∧ P_94.left R → P_104.left R :=
  fun ⟨hd, h71, h94⟩ => DistributivePierceOre.distributive hd h71 h94

/-- Left distributivity, right semiheredity and right Ore imply right distributivity. -/
theorem T_101400_mirror {R : Type u} [Ring R] :
    P_104.left R ∧ P_71.right R ∧ P_94.right R → P_104.right R :=
  fun ⟨hd, h71, h94⟩ => T_101400 (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R hd, h71, h94⟩

/-- For a right distributive, left semihereditary ring, left Ore and left distributivity
are equivalent. -/
theorem T_101400_iff {R : Type u} [Ring R] (hd : P_104.right R) (h71 : P_71.left R) :
    P_94.left R ↔ P_104.left R :=
  ⟨fun h94 => T_101400 ⟨hd, h71, h94⟩,
    fun hdl => DistributiveHelpers.P_94_left_of_P_72_left hdl (T_59 h71)⟩

end DartLean
