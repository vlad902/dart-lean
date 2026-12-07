module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingTheorems.T_100120
public import DartLean.Slop.Distributive.DistributiveUniform
public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.Annihilators.ReducedAnnihilator

@[expose] public section

universe u

namespace DartLean

/-! # `T_100913` — reduced ∧ distributive ∧ finite uniform dimension ⟹ CS (same side)

**Citation** (`T_100913/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer 1998, Proposition 5.15, (4) ⟹ (7): a reduced right finite-dimensional right distributive
ring is a finite direct product of right Ore domains, and such a product is right CS (a right
ideal `⊕ Iᵢ` is essential in `eR`, `e` the central idempotent supported where `Iᵢ ≠ 0`).

**Proof formalized** (left-handed, `ReducedDistribCS.P_110_left_of_isReduced`; a direct
annihilator argument, not via the product decomposition).  Let `R` be reduced, left
distributive, of finite left uniform dimension, and `L` a left ideal.
1. In a reduced left distributive ring, `I ∩ J = 0` (left ideals) forces `I J = 0`
   (Stephenson: `a x = x`, `a y = 0`, so `x y = a x y = 0`).
2. Put `C = ann L`, `B = ann C`.  Then `L ⊆ B`, `B ∩ C = 0`, `L` is essential in `B`, and
   `B + C` is essential in `R` (all by step 1 and reducedness).
3. Finite uniform dimension + distributivity: every left ideal `N` contains `x` with `Rx`
   essential in `N` (an essential finite uniform sum `U₁ ⊕ ⋯ ⊕ Uₙ`, then
   `R(x₁ + ⋯ + xₙ) = Rx₁ ⊕ ⋯ ⊕ Rxₙ`).  Take such `x ∈ B`, `y ∈ C`.
4. `z = x + y` has `l(z) = 0` (`Rr ∩ B = Rr ∩ C = 0` for `r z = 0`, then distributivity and
   step 2).  Stephenson gives `a` with `a x = x`, `a y = 0`; then `(a² - a) z = 0`, so `a` is an
   idempotent, central (`P_40_of_distrib`).
5. `a C = 0` and `(1 - a) B = 0` (essentiality of `Ry` in `C`, `Rx` in `B`), so `Ra ⊆ B`,
   `L ⊆ Ra`, and `L` is essential in the summand `Ra`.
-/

namespace ReducedDistribCS

open MulOpposite ReducedAnn

variable {R : Type u} [Ring R]

/-- Left distributive: `Rx ∩ Ry = 0 ⟹ R(x + y) = Rx + Ry`. -/
theorem span_add_eq_sup (hd : P_104.left R) {x y : R}
    (h : Disjoint (Ideal.span {x} : Ideal R) (Ideal.span {y})) :
    (Ideal.span {x + y} : Ideal R) = Ideal.span {x} ⊔ Ideal.span {y} := by
  obtain ⟨t, ht1, ht2⟩ := DistributiveUniform.exists_mul_eq_zero_of_disjoint hd h
  have hx : x ∈ (Ideal.span {x + y} : Ideal R) := Ideal.mem_span_singleton'.mpr ⟨1 - t, by
    rw [mul_add, ht2, add_zero, sub_mul, one_mul, ht1, sub_zero]⟩
  have hy : y ∈ (Ideal.span {x + y} : Ideal R) := by
    simpa using Submodule.sub_mem (Ideal.span {x + y}) (Ideal.subset_span (Set.mem_singleton _)) hx
  refine le_antisymm ?_ (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    ((Ideal.span_singleton_le_iff_mem _).mpr hy))
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Submodule.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
    (Ideal.mem_sup_right (Ideal.subset_span rfl))

/-- Left distributive: a finite uniform sum contains an essential cyclic left ideal. -/
theorem exists_span_isEssentialIn_of_isUniformSum (hd : P_104.left R) :
    ∀ {n : ℕ} {E : Ideal R}, IsUniformSum n E → ∃ x ∈ E, IsEssentialIn (Ideal.span {x}) E
  | 0, E, hE => by
    rw [isUniformSum_zero_iff.mp hE]
    exact ⟨0, Submodule.zero_mem _, by
      rw [Ideal.span_singleton_eq_bot.mpr rfl]; exact isEssentialIn_self ⊥⟩
  | n + 1, E, hE => by
    obtain ⟨U, A, hU, hA, hUA, rfl⟩ := hE
    obtain ⟨y, hyA, hy⟩ := exists_span_isEssentialIn_of_isUniformSum hd hA
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.ne_bot
    have hxU' : (Ideal.span {x} : Ideal R) ≤ U := (Ideal.span_singleton_le_iff_mem U).mpr hxU
    have hxess : IsEssentialIn (Ideal.span {x}) U :=
      hU.isEssentialIn hxU' (by rwa [Ne, Ideal.span_singleton_eq_bot])
    refine ⟨x + y, Submodule.add_mem _ (Submodule.mem_sup_left hxU)
      (Submodule.mem_sup_right hyA), ?_⟩
    rw [span_add_eq_sup hd (hUA.mono hxU' hy.le)]
    exact hxess.sup_disjoint hy hUA

/-- Left distributive + finite left uniform dimension: every left ideal `N` contains `x` with
`Rx` essential in `N`. -/
theorem exists_span_isEssentialIn (hd : P_104.left R) (hf : P_85.left R) (N : Ideal R) :
    ∃ x ∈ N, IsEssentialIn (Ideal.span {x}) N := by
  obtain ⟨n, E, hE, hEN⟩ := exists_isUniformSum_isEssentialIn (R := R) (M := R) hf N
  obtain ⟨x, hxE, hx⟩ := exists_span_isEssentialIn_of_isUniformSum hd hE
  exact ⟨x, hEN.le hxE, hx.trans hEN⟩

/-- A central element `f` killing a generator `g` of an essential cyclic left ideal of `N`
kills nothing in `N` it fixes: `v ∈ N`, `f v = v` ⟹ `v = 0`. -/
theorem eq_zero_of_central {f g v : R} (hc : ∀ r : R, f * r = r * f)
    {N : Ideal R} (hg : IsEssentialIn (Ideal.span {g}) N) (hfg : f * g = 0) (hvN : v ∈ N)
    (hfv : f * v = v) : v = 0 := by
  by_contra hv0
  refine hg.2 (Ideal.span {v}) ((Ideal.span_singleton_le_iff_mem N).mpr hvN)
    (by rwa [Ne, Ideal.span_singleton_eq_bot]) ?_
  rw [eq_bot_iff]
  rintro u ⟨hu1, hu2⟩
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hu1
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hu2
  have h1 : f * (q * g) = 0 := by rw [← mul_assoc, hc q, mul_assoc, hfg, mul_zero]
  have h2 : f * (q * g) = q * g := by rw [← hp, ← mul_assoc, hc p, mul_assoc, hfv]
  exact (Submodule.mem_bot R).mpr (h2.symm.trans h1)

variable [IsReduced R]

/-- Reduced + left distributive: disjoint left ideals multiply to zero. -/
theorem mul_eq_zero_of_disjoint (hd : P_104.left R) {I J : Ideal R} (h : Disjoint I J)
    {x y : R} (hx : x ∈ I) (hy : y ∈ J) : x * y = 0 := by
  obtain ⟨t, ht1, ht2⟩ := DistributiveUniform.exists_mul_eq_zero_of_disjoint hd
    (h.mono ((Ideal.span_singleton_le_iff_mem I).mpr hx)
      ((Ideal.span_singleton_le_iff_mem J).mpr hy))
  have hax : (1 - t) * x = x := by rw [sub_mul, one_mul, ht1, sub_zero]
  rw [← hax, DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero ht2 x]

/-- `Ra ∩ Rx = 0` when `a x = 0` (reduced). -/
theorem span_inf_span_eq_bot {r x : R} (h : r * x = 0) :
    (Ideal.span {r} : Ideal R) ⊓ Ideal.span {x} = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hv1, hv2⟩
  obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hv1
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hv2
  refine (Submodule.mem_bot R).mpr (IsReduced.eq_zero _ ⟨2, ?_⟩)
  rw [pow_two]
  nth_rewrite 2 [← hq]
  rw [mul_assoc, ← mul_assoc r, DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero h q, mul_zero]

/-- **T_100913, left-handed core**: reduced ∧ left distributive ∧ finite left uniform dimension ⟹
left CS. -/
theorem P_110_left_of_isReduced (hd : P_104.left R) (hf : P_85.left R) : P_110.left R := by
  have hab := P_40_of_distrib hd
  have hdist : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := hd
  intro L _
  set C : Ideal R := Submodule.annihilator L with hC
  set B : Ideal R := Submodule.annihilator C with hB
  have hmemC : ∀ c, c ∈ C ↔ ∀ l ∈ L, c * l = 0 := fun c => by
    simp only [hC, Submodule.mem_annihilator, smul_eq_mul]
  have hmemB : ∀ b, b ∈ B ↔ ∀ c ∈ C, b * c = 0 := fun b => by
    simp only [hB, Submodule.mem_annihilator, smul_eq_mul]
  have hLB : L ≤ B := fun l hl =>
    (hmemB l).mpr fun c hc => mul_eq_zero_symm ((hmemC c).mp hc l hl)
  have hBC : Disjoint B C := by
    rw [Submodule.disjoint_def]
    intro x hxB hxC
    exact IsReduced.eq_zero x ⟨2, by rw [pow_two]; exact (hmemB x).mp hxB x hxC⟩
  -- `L` is essential in `B`.
  have hLess : IsEssentialIn L B := by
    refine ⟨hLB, fun K hKB hK0 hLK => hK0 ?_⟩
    rw [eq_bot_iff]
    intro k hk
    have hkC : k ∈ C := (hmemC k).mpr fun l hl =>
      mul_eq_zero_of_disjoint hd (disjoint_iff.mpr hLK).symm hk hl
    exact (Submodule.mem_bot R).mpr ((Submodule.disjoint_def.mp hBC) k (hKB hk) hkC)
  -- `B ⊔ C` is essential in `R`.
  have hBCess : ∀ K : Ideal R, (B ⊔ C) ⊓ K = ⊥ → K = ⊥ := by
    intro K hcon
    rw [eq_bot_iff]
    intro k hk
    have hKB : Disjoint K B := ((disjoint_iff.mpr hcon).mono_left le_sup_left).symm
    have hKC : Disjoint K C := ((disjoint_iff.mpr hcon).mono_left le_sup_right).symm
    have hkC : k ∈ C := (hmemC k).mpr fun l hl =>
      mul_eq_zero_of_disjoint hd hKB hk (hLB hl)
    exact (Submodule.mem_bot R).mpr ((Submodule.disjoint_def.mp hKC) k hk hkC)
  obtain ⟨x, hxB, hx⟩ := exists_span_isEssentialIn hd hf B
  obtain ⟨y, hyC, hy⟩ := exists_span_isEssentialIn hd hf C
  -- `l(x + y) = 0`.
  have hreg : ∀ r : R, r * (x + y) = 0 → r = 0 := by
    intro r hr
    have hrx : r * x = 0 := by
      refine (Submodule.disjoint_def.mp hBC) _ (B.mul_mem_left r hxB) ?_
      have hsum : r * x + r * y = 0 := by rwa [mul_add] at hr
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact C.neg_mem (C.mul_mem_left r hyC)
    have hry : r * y = 0 := by
      rw [mul_add, hrx, zero_add] at hr; exact hr
    have hside : ∀ {N : Ideal R} {g : R}, IsEssentialIn (Ideal.span {g}) N → r * g = 0 →
        (Ideal.span {r} : Ideal R) ⊓ N = ⊥ := by
      intro N g hg hrg
      by_contra hne
      refine hg.2 _ inf_le_right hne ?_
      rw [eq_bot_iff, ← span_inf_span_eq_bot hrg]
      exact fun v ⟨hv1, hv2⟩ => ⟨hv2.1, hv1⟩
    have h0 := hBCess (Ideal.span {r}) (by
      rw [inf_comm, hdist, hside hx hrx, hside hy hry, sup_bot_eq])
    exact Ideal.span_singleton_eq_bot.mp h0
  obtain ⟨t, ht1, ht2⟩ := DistributiveUniform.exists_mul_eq_zero_of_disjoint hd
    (hBC.mono ((Ideal.span_singleton_le_iff_mem B).mpr hxB)
      ((Ideal.span_singleton_le_iff_mem C).mpr hyC))
  set a := 1 - t with ha_def
  have hax : a * x = x := by rw [ha_def, sub_mul, one_mul, ht1, sub_zero]
  have hay : a * y = 0 := ht2
  have he : IsIdempotentElem a := by
    have := hreg (a * a - a) (by
      rw [sub_mul, mul_add, mul_add, mul_assoc, mul_assoc, hax, hay, hax]
      simp)
    exact sub_eq_zero.mp this
  have hc : ∀ r : R, a * r = r * a := hab a he
  have hc' : ∀ r : R, (1 - a) * r = r * (1 - a) := fun r => by
    rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  have haB : a ∈ B := (hmemB a).mpr fun c hc0 =>
    eq_zero_of_central hc hy hay (C.mul_mem_left a hc0) (by rw [← mul_assoc, he.eq])
  have h1aL : ∀ l ∈ L, (1 - a) * l = 0 := fun l hl =>
    eq_zero_of_central hc' hx (by rw [sub_mul, one_mul, hax, sub_self])
      (B.mul_mem_left _ (hLB hl)) (by rw [← mul_assoc, he.one_sub.eq])
  have hspanB : (Ideal.span {a} : Ideal R) ≤ B := (Ideal.span_singleton_le_iff_mem B).mpr haB
  refine ⟨Ideal.span {a}, ⟨_, IsIdempotentElem.isCompl_span_singleton_one_sub he⟩, fun l hl => ?_,
    fun K hK hK0 => hLess.2 K (hK.trans hspanB) hK0⟩
  have hl' : l = l * a := by
    have := h1aL l hl
    rw [sub_mul, one_mul, sub_eq_zero] at this
    rw [← hc]; exact this
  rw [hl']
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

end ReducedDistribCS

variable {R : Type u} [Ring R]

/-- **T_100913** (DaRT side codes `0 ∧ 3 ∧ 3 ⟹ 3`): *reduced ∧ right distributive ∧ finite right
uniform dimension ⟹ right CS* (Tuganbaev 1998, Prop. 5.15 (4) ⟹ (7)). -/
@[dart_ring_theorem]
theorem T_100913 : P_10 R ∧ P_104.right R ∧ P_85.right R → P_110.right R := by
  rintro ⟨hred, hd, hf⟩
  have : IsReduced R := hred
  exact ReducedDistribCS.P_110_left_of_isReduced (R := Rᵐᵒᵖ) hd hf

/-- Mirror of **T_100913**: *reduced ∧ left distributive ∧ finite left uniform dimension ⟹ left CS*. -/
theorem T_100913_left : P_10 R ∧ P_104.left R ∧ P_85.left R → P_110.left R := by
  rintro ⟨hred, hd, hf⟩
  have : IsReduced R := hred
  exact ReducedDistribCS.P_110_left_of_isReduced hd hf

end DartLean
