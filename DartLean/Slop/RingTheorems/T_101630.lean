module

public import DartLean.Slop.Distributive.DistributiveNoetherianDuo
public import DartLean.Slop.Distributive.DistributiveUniformDimHelpers
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingTheorems.T_100078
public import DartLean.Slop.RingTheorems.T_100982
public import DartLean.Slop.RingTheorems.T_146
public import DartLean.Slop.RingTheorems.T_166

@[expose] public section

/-! # Right unique generation from left distributivity and annihilator ACC

The singular ideal is nilpotent, with reduced quotient. Clearing denominators
in the saturations at maximal left ideals shows that zero products in the
quotient lift to zero products of bounded powers. The annihilator ACC then
gives finite uniform dimension in the quotient. A central idempotent supporting
the defect of a generator change permits correcting the multiplier to a unit.

The nilpotent singular ideal and the maximal-ideal structure are due to
Tuganbaev, *Semidistributive Modules and Rings*, 7.7(1) and 9.2.
The saturation and generator arguments prove the stated implication directly.
-/

namespace DartLean
namespace DistributiveUniqueGeneration

open DistributiveNoetherianDuo
open MulOpposite

variable {R : Type*} [Ring R]

private theorem mul_eq_zero_of_mul_sq_eq_zero [IsReduced R] {s a : R}
    (h : s * (a * a) = 0) : s * a = 0 := by
  have h' := ReducedAnn.mul_eq_zero_symm (show (s * a) * a = 0 by rwa [mul_assoc])
  apply IsNilpotent.eq_zero (⟨2, ?_⟩ : IsNilpotent (s * a))
  rw [pow_two, mul_assoc, h', mul_zero]

private theorem pow_mul_pow_eq_zero
    (hd : P_104.left R) (N : Ideal R) [N.IsTwoSided] [IsReduced (R ⧸ N)]
    {d : ℕ} (hN : N ^ d = 0) {a b : R} (hab : a * b ∈ N) :
    a ^ d * b ^ d = 0 := by
  let q := Ideal.Quotient.mk N
  by_contra hn
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (leftAnnihilator {a ^ d * b ^ d})
    (fun h => hn (by
      have hh : (1 : R) ∈ leftAnnihilator {a ^ d * b ^ d} := h ▸ Submodule.mem_top
      simpa using mem_leftAnnihilator_singleton.mp hh))
  have hg := good_of_distrib hd hM
  have liftPower (x : R) (s : R) (hs : s ∉ M) (hx : s * x ∈ N) :
      ∀ k : ℕ, ∃ t ∉ M, t * x ^ k ∈ N ^ k := by
    intro k
    induction k with
    | zero => exact ⟨1, hg.one, by simp [Submodule.pow_zero, Ideal.one_eq_top]⟩
    | succ k ih =>
      obtain ⟨t, ht, htx⟩ := ih
      obtain ⟨u, v, hu, huv⟩ := hg.ore (s * x) t ht
      have hv : v * t ∈ N := by
        rw [← huv]
        exact N.mul_mem_left u hx
      -- Reversibility in the quotient lets t clear v modulo N. Multiplying
      -- the old numerator by t * v increases its ideal power by one.
      have htv : t * v ∈ N := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_mul]
        exact ReducedAnn.mul_eq_zero_symm (by
          rw [← map_mul]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hv)
      refine ⟨t * u * s, hg.mul (hg.mul ht hu) hs, ?_⟩
      have hcalc : t * u * s * x ^ (k + 1) = (t * v) * (t * x ^ k) := by
        rw [pow_succ']
        calc
          _ = t * (u * (s * x)) * x ^ k := by noncomm_ring
          _ = _ := by rw [huv]; noncomm_ring
      rw [hcalc, Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul htv htx
  have hz : q a * q b = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hab
  obtain ⟨α, c, e, h1, h2⟩ := DistributiveHelpers.exists_stephenson hd a b
  have hA : α * a ∈ N := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul]
    apply mul_eq_zero_of_mul_sq_eq_zero
    rw [← mul_assoc, ← map_mul, h1, map_mul, mul_assoc, ReducedAnn.mul_eq_zero_symm hz, mul_zero]
  have hB : (1 - α) * b ∈ N := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul]
    apply mul_eq_zero_of_mul_sq_eq_zero
    rw [← mul_assoc, ← map_mul, h2, map_mul, mul_assoc, hz, mul_zero]
  by_cases hα : α ∉ M
  · obtain ⟨t, ht, htA⟩ := liftPower a α hα hA d
    have hzero : t * a ^ d = 0 := by simpa [hN] using htA
    exact ht (hle (mem_leftAnnihilator_singleton.mpr (by rw [← mul_assoc, hzero, zero_mul])))
  · have hα' : 1 - α ∉ M := fun h => hg.one (by simpa using M.add_mem h (not_not.mp hα))
    obtain ⟨t, ht, htB⟩ := liftPower b (1 - α) hα' hB d
    have hzero : t * b ^ d = 0 := by simpa [hN] using htB
    obtain ⟨u, v, hu, huv⟩ := hg.ore (a ^ d) t ht
    exact hu (hle (mem_leftAnnihilator_singleton.mpr (by rw [← mul_assoc, huv, mul_assoc, hzero, mul_zero])))

private theorem finite_quotient (hd : P_104.left R) (hacc : P_89.left R)
    (N : Ideal R) [N.IsTwoSided] [IsReduced (R ⧸ N)]
    {d : ℕ} (hN : N ^ d = 0) :
    P_85.left (R ⧸ N) := by
  rintro ⟨I, hI, hind⟩
  let q := Ideal.Quotient.mk N
  choose x hx hx0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hI i)
  choose a ha using fun i => Ideal.Quotient.mk_surjective (x i)
  let f (n : ℕ) : Set R := leftAnnihilator {r | ∃ i ≥ n, r = a i ^ d}
  obtain ⟨n, hn⟩ := hacc f (fun n => ⟨_, rfl⟩)
    (fun n x hx r hr => by
      obtain ⟨i, hi, rfl⟩ := hr
      exact hx _ ⟨i, by omega, rfl⟩)
  have hz : ∀ i j, i ≠ j → a i ^ d * a j ^ d = 0 := by
    intro i j hij
    apply pow_mul_pow_eq_zero hd N hN
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, ha, ha]
    obtain ⟨s, hs₁, hs₂⟩ := DistributiveUniformDim.exists_sep_pair (distrib_quot hd N)
      (x := x j) (y := x i) ((hind.pairwiseDisjoint hij.symm).mono
        ((Ideal.span_singleton_le_iff_mem _).mpr (hx j))
        ((Ideal.span_singleton_le_iff_mem _).mpr (hx i)))
    have hxs : x i * s = x i := by
      have : (s - 1) * x i = 0 := by rw [sub_mul, one_mul, hs₂, sub_self]
      have := ReducedAnn.mul_eq_zero_symm this
      rwa [mul_sub, mul_one, sub_eq_zero] at this
    calc
      x i * x j = (x i * s) * x j := by rw [hxs]
      _ = 0 := by rw [mul_assoc, hs₁, mul_zero]
  have hmem : a n ^ d ∈ f (n + 1) := by
    rintro r ⟨j, hj, rfl⟩
    exact hz _ _ (by omega)
  have hsq := hn hmem _ ⟨n, le_rfl, rfl⟩
  apply hx0 n
  apply IsNilpotent.eq_zero
  refine ⟨d + d, ?_⟩
  rw [pow_add, ← ha, ← map_pow, ← map_mul, hsq, map_zero]

private theorem exists_annihilator_of_saturation [IsReduced R]
    (hacc : P_89.left R) {M : Ideal R} (g : Good M) :
    ∃ t ∉ M, ∀ z ∈ H g, t * z = 0 := by
  let A (t : R) : LeftAnnihilatorPoset R :=
    ⟨leftAnnihilator {t}, {t}, rfl⟩
  let S : Set (LeftAnnihilatorPoset R) := {I | ∃ t ∉ M, I = A t}
  obtain ⟨_, ⟨t, ht, rfl⟩, hmax⟩ :=
    (wellFoundedGT_leftAnnihilatorPoset hacc).has_min S ⟨A 1, 1, g.one, rfl⟩
  refine ⟨t, ht, ?_⟩
  rintro z ⟨s, hs, hsz⟩
  obtain ⟨u, v, hu, huv⟩ := g.ore s t ht
  have hle : A t ≤ A (v * t) := fun x hx =>
    mem_leftAnnihilator_singleton.mpr (ReducedAnn.mul_eq_zero_symm (by
      rw [mul_assoc, ReducedAnn.mul_eq_zero_symm (mem_leftAnnihilator_singleton.mp hx), mul_zero]))
  have heq : A t = A (v * t) := by
    by_contra hne
    exact hmax _ ⟨u * s, g.mul hu hs, by rw [huv]⟩ (lt_of_le_of_ne hle hne)
  apply ReducedAnn.mul_eq_zero_symm
  have hh : z ∈ (A (v * t)).val := mem_leftAnnihilator_singleton.mpr
    (ReducedAnn.mul_eq_zero_symm (by rw [← huv, mul_assoc, hsz, mul_zero]))
  rw [← heq] at hh
  exact mem_leftAnnihilator_singleton.mp hh

private theorem exists_support [IsReduced R] (hd : P_104.left R) (hacc : P_89.left R) (w : R) :
    ∃ e : R, IsIdempotentElem e ∧ e * w = w ∧
      ∀ x : R, x * e = x → x * w = 0 → x = 0 := by
  let A := leftAnnihilator ({w} : Set R)
  let B := leftAnnihilator (A : Set R)
  have hs : A ⊔ B = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have g := good_of_distrib hd hM
    obtain ⟨t, ht, hkill⟩ := exists_annihilator_of_saturation hacc g
    by_cases hA : A ≤ H g
    · exact ht (hle (Submodule.mem_sup_right (show t ∈ B from fun z hz => hkill z (hA hz))))
    · obtain ⟨y, hy, hy'⟩ := IsConcreteLE.not_le_iff_exists.mp hA
      have hB : B ≤ H g := fun x hx => (H_prime hd g (show x * y ∈ H g from by
        rw [hx y hy]; exact zero_mem _)).resolve_right hy'
      have hw : w ∈ B := fun z hz =>
        ReducedAnn.mul_eq_zero_symm (mem_leftAnnihilator_singleton.mp hz)
      exact ht (hle (Submodule.mem_sup_left (mem_leftAnnihilator_singleton.mpr (hkill w (hB hw)))))
  obtain ⟨a, ha, e, he, hae⟩ := Submodule.mem_sup.mp (hs ▸ Submodule.mem_top : (1 : R) ∈ _)
  have he' : IsIdempotentElem e := by
    change e * e = e
    simpa [mul_add, he a ha] using (congrArg (e * ·) hae)
  refine ⟨e, he', ?_, fun x hxe hxw => ?_⟩
  · simpa [add_mul, mem_leftAnnihilator_singleton.mp ha] using congrArg (· * w) hae
  · rw [← hxe, ReducedAnn.mul_eq_zero_symm (he x (mem_leftAnnihilator_singleton.mpr hxw))]

private theorem mul_eq_zero_of_supported
    (hd : P_104.left R) (hacc : P_89.left R) (N : Ideal R) [N.IsTwoSided]
    (hnil : ∀ x ∈ N, IsNilpotent x) {e w : R}
    (he : IsIdempotentElem e) (hc : ∀ x, Commute e x)
    (hreg : ∀ x, x * Ideal.Quotient.mk N e = x → x * Ideal.Quotient.mk N w = 0 → x = 0) :
    ∀ x, x * e = x → x * w = 0 → x = 0 := by
  let q := Ideal.Quotient.mk N
  have hN (x : R) (hx : x * e = x) (h : x * w ∈ N) : x ∈ N := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hreg
    · rw [← map_mul, hx]
    · rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hlift (n : R) (hn : n ∈ N) (hne : n * e = n) :
      ∃ y ∈ N, y * e = y ∧ y * w = n := by
    obtain ⟨p, c, d, hp, hd'⟩ := DistributiveHelpers.exists_stephenson hd w n
    have hpeN : p * e ∈ N := hN _ (by rw [mul_assoc, he.eq]) (by
      rw [mul_assoc, (hc w).eq, ← mul_assoc, hp, mul_assoc, hne]
      exact N.mul_mem_left _ hn)
    have hdeN : d * e ∈ N := hN _ (by rw [mul_assoc, he.eq]) (by
      rw [mul_assoc, (hc w).eq, ← mul_assoc, ← hd', mul_assoc, hne]
      exact N.mul_mem_left _ hn)
    obtain ⟨v, hv⟩ := (hnil _ hpeN).isUnit_one_sub
    have hn' : (v : R) * n = (d * e) * w := by
      calc
        (v : R) * n = ((1 - p) * n) * e := by
          rw [hv, sub_mul, mul_assoc, (hc n).eq, hne, mul_assoc, hne, sub_mul]
        _ = _ := by rw [hd', mul_assoc, ← (hc w).eq, ← mul_assoc]
    refine ⟨↑v⁻¹ * (d * e), N.mul_mem_left _ hdeN, ?_, ?_⟩
    · rw [mul_assoc, mul_assoc, he.eq]
    · rw [mul_assoc, ← hn', Units.inv_mul_cancel_left]
  have liftPow (k : ℕ) (n : R) (hn : n ∈ N) (hne : n * e = n) :
      ∃ y ∈ N, y * e = y ∧ y * w ^ k = n := by
    induction k generalizing n with
    | zero => exact ⟨n, hn, hne, by simp⟩
    | succ k ih =>
      obtain ⟨z, hz, hze, hzw⟩ := hlift n hn hne
      obtain ⟨y, hy, hye, hyz⟩ := ih z hz hze
      exact ⟨y, hy, hye, by rw [pow_succ, ← mul_assoc, hyz, hzw]⟩
  let A (k : ℕ) : LeftAnnihilatorPoset R :=
    ⟨leftAnnihilator {w ^ k}, {w ^ k}, rfl⟩
  let f : ℕ →o LeftAnnihilatorPoset R :=
    ⟨A, monotone_nat_of_le_succ (fun k x hx =>
      mem_leftAnnihilator_singleton.mpr (by rw [pow_succ, ← mul_assoc,
        mem_leftAnnihilator_singleton.mp hx, zero_mul]))⟩
  let := wellFoundedGT_leftAnnihilatorPoset hacc
  obtain ⟨k, hk⟩ := WellFoundedGT.monotone_chain_condition f
  intro x hxe hx
  obtain ⟨y, -, -, hyx⟩ := liftPow k x (hN x hxe (hx ▸ N.zero_mem)) hxe
  have hy : y ∈ (f (k + 1)).val := mem_leftAnnihilator_singleton.mpr
    (by rw [pow_succ, ← mul_assoc, hyx, hx])
  rw [← hk (k + 1) (by omega)] at hy
  exact hyx.symm.trans (mem_leftAnnihilator_singleton.mp hy)

theorem right_ugp (hd : P_104.left R) (hacc : P_89.left R) : P_157.right R := by
  let N := (singularIdeal R).asIdeal
  let q := Ideal.Quotient.mk N
  obtain ⟨hnil, hmem⟩ := T_100982.isNilpotent_singular_and_mem_iff hd hacc
  have hNdef : N = singularSubmodule R R := SetLike.coe_injective (coe_singularIdeal R)
  have hn : ∀ x : R, x ∈ N ↔ IsNilpotent x := hNdef ▸ hmem
  have hJ : N ≤ Ring.jacobson R := CenterTopRegular.le_jacobson_of_forall_isNilpotent fun x hx => (hn x).mp hx
  have hker : ∀ x ∈ RingHom.ker q, IsNilpotent x := fun x hx =>
    (hn x).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  let : IsReduced (R ⧸ N) := ⟨fun z hz => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨n, hxn⟩ := hz
    have hx : IsNilpotent (x ^ n) := (hn _).mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_pow]))
    obtain ⟨m, hm⟩ := hx
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ((hn _).mpr ⟨n * m, ?_⟩)
    rwa [pow_mul]⟩
  have hdQ := distrib_quot hd N
  let : IsDedekindFiniteMonoid (R ⧸ N) := T_146 (T_166 (Or.inl hdQ))
  obtain ⟨d, hpow⟩ := hnil
  have hpowN : N ^ d = 0 := by rw [hNdef]; exact hpow
  have haccQ := (T_100078_left ⟨isLeftNonsingular_of_isReduced (R := R ⧸ N) inferInstance,
    finite_quotient hd hacc N hpowN⟩).1
  intro a b hab
  obtain ⟨u, hu⟩ := (hab ▸ (show a ∈ {x : Rᵐᵒᵖ | ∃ r : Rᵐᵒᵖ, x = r * a}
    from ⟨1, (one_mul a).symm⟩))
  obtain ⟨v, hv⟩ := (hab.symm ▸ (show b ∈ {x : Rᵐᵒᵖ | ∃ r : Rᵐᵒᵖ, x = r * b}
    from ⟨1, (one_mul b).symm⟩))
  have ha : a.unop = b.unop * u.unop := congrArg unop hu
  have hb : b.unop = a.unop * v.unop := congrArg unop hv
  let w := 1 - u.unop * v.unop
  have hbzero : b.unop * w = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← ha, ← hb, sub_self]
  obtain ⟨E, hE, hEw, hreg⟩ := exists_support hdQ haccQ (q w)
  obtain ⟨e, he, heq⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent q hker E
    (Ideal.Quotient.mk_surjective E) hE
  have hc : ∀ x : R, Commute e x := T_166 (Or.inl hd) e he
  have hbE : b.unop * e = 0 := mul_eq_zero_of_supported (w := w) hd hacc N
    (fun x hx => (hn x).mp hx) he hc (by rwa [heq]) _ (by rw [mul_assoc, he.eq])
    (by rw [mul_assoc, (hc w).eq, ← mul_assoc, hbzero, zero_mul])
  let D := 1 - e
  have hD : D * D = D := he.one_sub.eq
  have hDe : D * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have heD : e * D = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have hDc (x : R) : D * x = x * D := by rw [sub_mul, mul_sub, one_mul, mul_one, (hc x).eq]
  let U := u.unop * D + e
  let V := v.unop * D + e
  have hUV : U * V = u.unop * v.unop * D + e := by
    dsimp [U, V]
    calc
      _ = u.unop * (D * v.unop) * D + u.unop * (D * e) + (e * v.unop) * D + e * e :=
        by noncomm_ring
      _ = _ := by
        rw [hDc, mul_assoc u.unop (v.unop * D), mul_assoc v.unop D, hD, ← mul_assoc,
          hDe, mul_zero, add_zero, (hc v.unop).eq, mul_assoc v.unop, heD, mul_zero, add_zero, he.eq]
  have hwD : q (w * D) = 0 := by
    change q (w * (1 - e)) = 0
    rw [map_mul, map_sub q 1 e, map_one, heq, mul_sub, mul_one, ← (T_166 (Or.inl hdQ) E hE _), hEw, sub_self]
  have huvQ : q U * q V = 1 := by
    rw [← map_mul, hUV, show u.unop * v.unop * D + e = 1 - w * D by
      dsimp [w, D]; noncomm_ring, map_sub, map_one, hwD, sub_zero]
  have vuQ := IsDedekindFiniteMonoid.mul_eq_one_symm huvQ
  have hUU : IsUnit U := isUnit_of_mul_sub_one_mem_jacobson (v := V)
    (hJ (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_mul, map_one, huvQ, sub_self])))
    (hJ (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_mul, map_one, vuQ, sub_self])))
  refine ⟨op U, hUU.op, unop_injective ?_⟩
  change a.unop = b.unop * U
  rw [ha, show b.unop * U = b.unop * u.unop by
    dsimp [U, D]
    rw [mul_add, hbE, add_zero, mul_sub, mul_one, mul_sub, ← (hc u.unop).eq,
      ← mul_assoc, hbE, zero_mul, sub_zero]]

end DistributiveUniqueGeneration

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101630 : P_89.left R ∧ P_104.left R → P_157.right R :=
  fun ⟨hacc, hd⟩ => DistributiveUniqueGeneration.right_ugp hd hacc

theorem T_101630_right : P_89.right R ∧ P_104.right R → P_157.left R := fun ⟨hacc, hd⟩ =>
  (RingProperty.left_iff_right_op R).mpr (T_101630 (R := Rᵐᵒᵖ) ⟨hacc, hd⟩)

end DartLean
