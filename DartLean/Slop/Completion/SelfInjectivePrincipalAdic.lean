module

public import DartLean.Slop.Injectivity.SelfInjective
public import DartLean.Slop.ChainConditions.LocalACCP
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section

/-! # Principal adic topologies on a self-injective commutative local ring with ACCP

Self-injectivity makes every principal ideal `(a)` adically precomplete, and over a local ring
with ACCP a nonunit `a` also gives a Hausdorff adic topology. A Baire category argument in that
complete metrizable topology then produces, for every nonnilpotent nonunit `a`, a square-zero
element killed by no power of `a`.
-/

namespace DartLean.LocalACCP

section Completion

open LinearMap

variable {R : Type*} [CommRing R]

private theorem eq_mul_eval_one (f : R →ₗ[R] R) (r : R) : f r = r * f 1 := by
  simpa only [smul_eq_mul, mul_one] using f.map_smul r (1 : R)

private def powerTorsion (a : R) (n : ℕ) : Ideal R :=
  ker (lsmul R R (a ^ n))

private theorem mem_powerTorsion {a x : R} {n : ℕ} :
    x ∈ powerTorsion a n ↔ a ^ n * x = 0 := Iff.rfl

private theorem powerTorsion_mono (a : R) : Monotone (powerTorsion a) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [mem_powerTorsion, pow_succ', mul_assoc, mem_powerTorsion.mp hx, mul_zero]

private theorem mem_powerTorsion_sup {a x : R} :
    x ∈ (⨆ n, powerTorsion a n) ↔ ∃ n : ℕ, a ^ n * x = 0 := by
  rw [Submodule.mem_iSup_of_directed _ (powerTorsion_mono a).directed_le]
  simp only [mem_powerTorsion]

private theorem dvd_of_kills_powerTorsion (h : Module.Baer R R) {a z : R} {n : ℕ}
    (hz : ∀ x, a ^ n * x = 0 → x * z = 0) : a ^ n ∣ z := by
  have hmem : z ∈ (Ideal.span {a ^ n}).annihilator.annihilator := by
    rw [Submodule.mem_annihilator]
    intro x hx
    rw [Submodule.mem_annihilator_span] at hx
    have hx' := hx ⟨a ^ n, Set.mem_singleton _⟩
    simpa only [smul_eq_mul, mul_comm z x] using
      (hz x (by simpa only [smul_eq_mul, mul_comm (a ^ n) x] using hx'))
  rwa [annihilator_annihilator_span_singleton h, Ideal.mem_span_singleton] at hmem

private theorem eq_zero_of_kills_all_torsion [IsLocalRing R] (h : Module.Injective R R)
    (hacc : P_88.left R) {a z : R} (ha : ¬ IsUnit a)
    (hz : z ∈ (⨆ n, powerTorsion a n : Ideal R).annihilator) :
    z = 0 := by
  let T : Ideal R := ⨆ n, powerTorsion a n
  refine eq_zero_of_mul_surj hacc ha (S := T.annihilator) ?_ hz
  intro x hx _
  let f : R × T →ₗ[R] R := (lsmul R R a).coprod T.subtype
  let g : R × T →ₗ[R] R := (lsmul R R x).coprod 0
  have hker : f.ker ≤ g.ker := by
    rintro ⟨r, s⟩ hrs
    change a * r + (s : R) = 0 at hrs
    change x * r + 0 = 0
    rw [add_zero]
    obtain ⟨n, hn⟩ := mem_powerTorsion_sup.mp s.property
    have hrT : r ∈ T := mem_powerTorsion_sup.mpr ⟨n + 1, by
      have he : a * r = -(s : R) := eq_neg_of_add_eq_zero_left hrs
      rw [pow_succ, mul_assoc, he, mul_neg, hn, neg_zero]⟩
    exact (Submodule.mem_annihilator.mp hx) r hrT
  let fq := f.ker.liftQ f le_rfl
  let gq := f.ker.liftQ g hker
  obtain ⟨F, hF⟩ := h.out fq (ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ rfl)) gq
  have hF' (p : R × T) : F (f p) = g p := hF (f.ker.mkQ p)
  refine ⟨F 1, Submodule.mem_annihilator.mpr (fun s hs => ?_), ?_⟩
  · have hzero := hF' (0, ⟨s, hs⟩)
    change F (a * 0 + s) = x * 0 + 0 at hzero
    rw [mul_zero, mul_zero, zero_add, add_zero, eq_mul_eval_one] at hzero
    simpa only [smul_eq_mul, mul_comm] using hzero
  · have hval := hF' (1, 0)
    change F (a * 1 + 0) = x * 1 + 0 at hval
    rwa [mul_one, add_zero, mul_one, add_zero, eq_mul_eval_one] at hval

/-- Injectivity gives completeness for the topology defined by a single element. -/
theorem isPrecomplete_span_singleton (h : Module.Baer R R) (a : R) :
    IsPrecomplete (Ideal.span {a}) R := by
  classical
  rw [isPrecomplete_iff]
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  intro f hf
  let G (n : ℕ) : R →ₗ.[R] R := ⟨powerTorsion a n,
    (lsmul R R (f n)).comp (powerTorsion a n).subtype⟩
  have hG : Monotone G := by
    intro i j hij
    refine ⟨powerTorsion_mono a hij, ?_⟩
    intro x y he
    change f i * (x : R) = f j * (y : R)
    have hx : a ^ i * (x : R) = 0 := mem_powerTorsion.mp x.property
    have he' : (x : R) = y := he
    rw [← he', ← sub_eq_zero, ← sub_mul]
    obtain ⟨c, hc⟩ := hf hij
    rw [hc, mul_comm (a ^ i), mul_assoc, hx, mul_zero]
  let F := LinearPMap.sSup (Set.range G) hG.directed_le.directedOn_range
  obtain ⟨F', hF'⟩ := h F.domain F.toFun
  refine ⟨F' 1, fun i => dvd_of_kills_powerTorsion h fun x hx => ?_⟩
  have hx' : x ∈ (G i).domain := mem_powerTorsion.mpr hx
  have hi : G i ∈ Set.range G := Set.mem_range_self i
  have he := hF' x ((LinearPMap.le_sSup _ hi).1 hx')
  have hval : F.toFun ⟨x, (LinearPMap.le_sSup _ hi).1 hx'⟩ = f i * x :=
    LinearPMap.sSup_apply _ hi ⟨x, hx'⟩
  rw [hval, eq_mul_eval_one] at he
  rw [mul_sub, mul_comm x (f i), he, sub_self]

/-- Over a self-injective local ACCP ring, every nonunit defines a Hausdorff adic topology. -/
theorem isHausdorff_span_singleton [IsLocalRing R] (h : Module.Injective R R)
    (hacc : P_88.left R) {a : R} (ha : ¬ IsUnit a) :
    IsHausdorff (Ideal.span {a}) R := by
  refine ⟨fun x hx => eq_zero_of_kills_all_torsion h hacc ha ?_⟩
  rw [Submodule.mem_annihilator]
  intro y hy
  obtain ⟨n, hn⟩ := mem_powerTorsion_sup.mp hy
  have hxd := hx n
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hxd
  obtain ⟨c, rfl⟩ := hxd
  rw [smul_eq_mul, mul_right_comm, hn, zero_mul]

/-- A nonnilpotent nonunit in a self-injective local ring has square-zero elements
on which arbitrarily high powers still act nontrivially. -/
theorem exists_sqZero_pow_mul_ne_zero [IsLocalRing R] (h : Module.Baer R R)
    {a : R} (ha : ¬ IsUnit a) (hnil : ¬ IsNilpotent a) (n : ℕ) :
    ∃ z : R, z * z = 0 ∧ a ^ n * z ≠ 0 := by
  let k := n + 1
  obtain ⟨y, hy, hy'⟩ : ∃ y : R, a ^ (k + k) * y = 0 ∧ a ^ (n + k) * y ≠ 0 := by
    by_contra! hcon
    obtain ⟨c, hc⟩ := dvd_of_kills_powerTorsion h (n := k + k) (z := a ^ (n + k))
      (fun x hx => by simpa only [mul_comm x] using hcon x hx)
    have hpow : k + k = n + k + 1 := by dsimp [k]; omega
    rw [hpow, pow_succ, mul_assoc] at hc
    have hu : IsUnit (1 - a * c) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ <|
      (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.maximalIdeal R).mul_mem_right c
        ((IsLocalRing.mem_maximalIdeal _).mpr ha))
    have hz : a ^ (n + k) * (1 - a * c) = 0 := by rw [mul_sub, mul_one, ← hc, sub_self]
    exact hnil ⟨_, hu.mul_right_cancel (by simpa only [zero_mul] using hz)⟩
  refine ⟨a ^ k * y, ?_, ?_⟩
  · rw [mul_mul_mul_comm, ← pow_add, ← mul_assoc, hy, zero_mul]
  · rwa [← mul_assoc, ← pow_add]

end Completion

section Baire

open Filter Set
open scoped Topology Uniformity

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Every nonnilpotent nonunit in a self-injective local ACCP ring admits a square-zero element
that survives in the localization at its powers. -/
theorem exists_sqZero_forall_pow_mul_ne_zero (h : Module.Injective R R) (hacc : P_88.left R)
    {a : R} (ha : ¬ IsUnit a) (hnil : ¬ IsNilpotent a) :
    ∃ z : R, z * z = 0 ∧ ∀ n : ℕ, a ^ n * z ≠ 0 := by
  classical
  by_contra! hcon
  let I : Ideal R := Ideal.span {a}
  let : WithIdeal R := ⟨I⟩
  have hadic : IsAdic I := rfl
  have hpre : IsPrecomplete I R := isPrecomplete_span_singleton (Module.Baer.of_injective h) a
  have : CompleteSpace R := hadic.isPrecomplete_iff.mp hpre
  have : T2Space R := hadic.isHausdorff_iff.mp (isHausdorff_span_singleton h hacc ha)
  have := hadic.hasBasis_nhds_zero.isCountablyGenerated
  have : (𝓤 R).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace R := UniformSpace.pseudoMetricSpace R
  let S : Set R := {z | z * z = 0}
  have hclosed : IsClosed S := isClosed_eq (continuous_id.mul continuous_id) continuous_const
  have : CompleteSpace S := hclosed.isComplete.completeSpace_coe
  have : Nonempty S := ⟨⟨0, zero_mul 0⟩⟩
  let T (n : ℕ) : Set S := {z | a ^ n * (z : R) = 0}
  have hT (n : ℕ) : IsClosed (T n) :=
    isClosed_eq (continuous_const.mul continuous_subtypeVal) continuous_const
  have hcover : ⋃ n, T n = univ := eq_univ_iff_forall.mpr fun z =>
    mem_iUnion.mpr (hcon z z.property)
  obtain ⟨N, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hT hcover
  have hzT : a ^ N * (z : R) = 0 := interior_subset hz
  have hnhds : interior (T N) ∈ 𝓝 z := IsOpen.mem_nhds isOpen_interior hz
  obtain ⟨U, hU, hsub⟩ := (mem_nhds_subtype S z _).mp hnhds
  obtain ⟨k, _, hk⟩ := (hadic.hasBasis_nhds (z : R)).mem_iff.mp hU
  obtain ⟨w, hw, hwne⟩ :=
    exists_sqZero_pow_mul_ne_zero (Module.Baer.of_injective h) ha hnil (N + (k + N))
  let v : R := a ^ (k + N) * w
  have hvI : v ∈ I ^ k := by
    change a ^ (k + N) * w ∈ I ^ k
    rw [pow_add, mul_assoc]
    exact (I ^ k).mul_mem_right _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self a) _)
  have hvv : v * v = 0 := by
    simp only [v, mul_mul_mul_comm (a ^ (k + N)) w, hw, mul_zero]
  have hzv : (z : R) * v = 0 := by
    dsimp [v]
    rw [pow_add]
    calc
      (z : R) * (a ^ k * a ^ N * w) = a ^ k * w * (a ^ N * (z : R)) := by ring
      _ = 0 := by rw [hzT, mul_zero]
  have hsq : (z : R) + v ∈ S := by
    change ((z : R) + v) * ((z : R) + v) = 0
    have hvz : v * (z : R) = 0 := by rwa [mul_comm]
    simp only [add_mul, mul_add, show (z : R) * z = 0 from z.property, hzv, hvz, hvv, add_zero]
  let q : S := ⟨(z : R) + v, hsq⟩
  have hq : q ∈ interior (T N) := hsub (hk ⟨v, hvI, rfl⟩)
  have hzero : a ^ N * (q : R) = 0 := interior_subset hq
  exact hwne (by simpa only [q, v, mul_add, hzT, zero_add, ← mul_assoc, ← pow_add] using hzero)

end Baire

end DartLean.LocalACCP
