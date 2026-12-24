module

public import DartLean.Slop.Distributive.DistributiveRightGoldie
public import DartLean.Slop.Divisibility.PIRMininjective
public import DartLean.Slop.RingProperties.P_90.Meta
public import DartLean.Slop.RingTheorems.T_100982
public import DartLean.Slop.RingTheorems.T_101950
public import DartLean.Slop.RingTheorems.T_101310
public import DartLean.Slop.Distributive.Saturation
public import DartLean.Slop.RingTheorems.T_146
public import DartLean.Slop.RingTheorems.T_166
public import DartLean.Slop.RingProperties.P_157.Def

@[expose] public section

/-! # Annihilator DCC in distributive rings

Distributive rings with annihilator DCC have finitely many completely prime
factors covering both kinds of zero divisor, and their opposite-side
generation and mininjectivity reduce to Stephenson's criterion on those
factors.

-/

-- (merged from DartLean/Slop/Distributive/DistributiveDCCLocal.lean)

section

/-! # Opposite-side generation and mininjectivity on distributive factors

The factor argument uses Stephenson's criterion (*Modules whose lattice of submodules is
distributive*, 1974, Theorem 1.6). For a completely prime ideal inside the Jacobson radical,
Mazurek's comparison (*Distributive rings with Goldie dimension one*, 1991, Lemma 3.1)
gives surjectivity of regular multipliers on the ideal. The annihilator-chain argument
makes these multipliers injective. For a factor with a minimal right ideal, locality gives
a chain of left ideals. The descent of point annihilators in a nonzero idempotent radical
is the opposite-ring form of Ferrero–Törner, *Rings with annihilator chain conditions and
right distributive rings* (1993), Lemma 7(ii).
-/

namespace DartLean.DistributiveDCCLocal

open MulOpposite DistributiveUniformDim

variable {R : Type*} [Ring R]

/-- If the elements killed by powers of `s` lie in the Jacobson radical,
DCC on left annihilators makes right multiplication by `s` injective. -/
private theorem eq_zero_of_mul_eq_zero_of_torsion_le_jacobson
    (hd : P_104.left R) (hDCC : P_90.left R) {s x : R}
    (hJ : ∀ y : R, (∃ n : ℕ, y * s ^ n = 0) → y ∈ Ring.jacobson R)
    (hxs : x * s = 0) : x = 0 := by
  apply op_injective
  refine DistributiveRightGoldie.eq_zero_of_surjOn (R := Rᵐᵒᵖ)
    ((RingProperty.left_iff_right_op R).mp hd) (T_120.mpr hDCC)
    (M := {y | ∃ n : ℕ, y.unop * s ^ n = 0}) (c := op s) (fun y hy => ?_) ?_ ?_
  · obtain ⟨n, hn⟩ := hy
    obtain ⟨a, c, d, h₁, h₂⟩ := DistributiveHelpers.exists_stephenson hd y.unop s
    have hJ' : 1 - a ∈ Ring.jacobson R := hJ _ ⟨n + 1, by
      rw [pow_succ', ← mul_assoc, h₂, mul_assoc, hn, mul_zero]⟩
    have ha : IsUnit a := by
      simpa only [sub_sub_cancel] using TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hJ'
    obtain ⟨u, rfl⟩ := ha
    let b := (↑u⁻¹ : R) * c
    have hb : b * s = y.unop := by
      rw [show b = (↑u⁻¹ : R) * c from rfl, mul_assoc, ← h₁, Units.inv_mul_cancel_left]
    refine ⟨op b, ⟨n + 1, by
      change b * s ^ (n + 1) = 0
      rw [pow_succ', ← mul_assoc, hb, hn]⟩, unop_injective hb⟩
  · exact ⟨1, by simpa using hxs⟩
  · exact unop_injective hxs

/-- In a left chain ring with DCC on left annihilators, any element with a
nonzero left annihilator is nilpotent. -/
private theorem isNilpotent_of_mul_eq_zero_of_local
    [IsLocalRing R] (hd : P_104.left R) (hDCC : P_90.left R) {s x : R}
    (hx : x ≠ 0) (hxs : x * s = 0) : IsNilpotent s := by
  by_contra hn
  apply hx
  apply eq_zero_of_mul_eq_zero_of_torsion_le_jacobson hd hDCC _ hxs
  rintro y ⟨n, hy⟩
  apply IsLocalRing.mem_jacobson_of_not_isUnit
  rintro ⟨u, rfl⟩
  exact hn ⟨n, (Units.isUnit u).mul_left_cancel (hy.trans (mul_zero (↑u : R)).symm)⟩

private theorem eq_zero_of_mul_eq_zero (hd : P_104.left R) (hDCC : P_90.left R)
    {P : Set R} (hP : IsCP P) (hPJ : P ⊆ Ring.jacobson R) {s x : R}
    (hs : s ∉ P) (hxs : x * s = 0) : x = 0 := by
  apply eq_zero_of_mul_eq_zero_of_torsion_le_jacobson hd hDCC _ hxs
  rintro y ⟨n, hy⟩
  exact hPJ ((hP.mem_or_mem (hy.symm ▸ hP.zero_mem)).resolve_right
    (fun h => hs (hP.mem_of_pow_mem n h)))

/-- Opposite unique generation on one completely prime factor. -/
theorem right_ugp (hd : P_104.left R) (hDCC : P_90.left R)
    {P : Set R} (hP : IsCP P) (hPJ : P ⊆ Ring.jacobson R) : P_157.right R := by
  intro a b hab
  obtain ⟨u, hu⟩ := (hab ▸ (show a ∈ {x : Rᵐᵒᵖ | ∃ r : Rᵐᵒᵖ, x = r * a}
    from ⟨1, (one_mul a).symm⟩))
  obtain ⟨v, hv⟩ := (hab.symm ▸ (show b ∈ {x : Rᵐᵒᵖ | ∃ r : Rᵐᵒᵖ, x = r * b}
    from ⟨1, (one_mul b).symm⟩))
  by_cases ha0 : a = 0
  · exact ⟨1, isUnit_one, by simp [ha0, show b = 0 by simpa [ha0] using hv]⟩
  have ha : a.unop = b.unop * u.unop := congrArg unop hu
  have hb : b.unop = a.unop * v.unop := congrArg unop hv
  have ha0' : a.unop ≠ 0 := fun h => ha0 (unop_injective h)
  have hb0' : b.unop ≠ 0 := fun h => ha0' (by simp [ha, h])
  have hj₁ : 1 - u.unop * v.unop ∈ P := by
    by_contra hn
    apply hb0'
    apply eq_zero_of_mul_eq_zero hd hDCC hP hPJ hn
    rw [mul_sub, mul_one, ← mul_assoc, ← ha, ← hb, sub_self]
  have hj₂ : 1 - v.unop * u.unop ∈ P := by
    by_contra hn
    apply ha0'
    apply eq_zero_of_mul_eq_zero hd hDCC hP hPJ hn
    rw [mul_sub, mul_one, ← mul_assoc, ← hb, ← ha, sub_self]
  have hu' := isUnit_of_mul_sub_one_mem_jacobson (v := v.unop)
    (by simpa [neg_sub] using (Ring.jacobson R).neg_mem (hPJ hj₁))
    (by simpa [neg_sub] using (Ring.jacobson R).neg_mem (hPJ hj₂))
  exact ⟨u, hu'.op, hu⟩

private theorem eq_bot_of_jacobson_sq_eq (hd : P_104.left R) (hDCC : P_90.left R)
    [IsLocalRing R] (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    (hsq : Ring.jacobson R ^ 2 = Ring.jacobson R) : Ring.jacobson R = ⊥ := by
  classical
  let J := Ring.jacobson R
  let ann (x : R) : LeftAnnSets R := ⟨leftAnnihilator {x}, {x}, rfl⟩
  have hfactor (x : R) (hx : x ∈ J) : ∃ a ∈ J, ∃ b ∈ J, x = a * b := by
    have hh : x ∈ J * J := by
      change x ∈ Ring.jacobson R * Ring.jacobson R
      have he : Ring.jacobson R ^ 2 = Ring.jacobson R * Ring.jacobson R := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
      rwa [← he, hsq]
    refine Submodule.mul_induction_on hh (fun a ha b hb => ⟨a, ha, b, hb, rfl⟩) ?_
    rintro r s ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hD, rfl⟩
    rcases (UniserialNoeth.lc_of_P76 (DistributiveCrossNoeth.P_76_left_of_local hd)) b d with
      ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨a * t + c, J.add_mem (J.mul_mem_right t ha) hc, d, hD,
        by rw [ht, add_mul, mul_assoc]⟩
    · exact ⟨a + c * t, J.add_mem ha (J.mul_mem_right t hc), b, hb,
        by rw [ht, add_mul, mul_assoc]⟩
  by_contra hJ
  obtain ⟨z, hzJ, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨_, ⟨x, hxJ, hx0, rfl⟩, hmin⟩ :=
    (wellFoundedLT_leftAnnSets hDCC).has_min
      {I | ∃ x ∈ J, x ≠ 0 ∧ I = ann x} ⟨ann z, z, hzJ, hz0, rfl⟩
  obtain ⟨a, haJ, b, hbJ, rfl⟩ := hfactor x hxJ
  have ha0 : a ≠ 0 := fun h => hx0 (by rw [h, zero_mul])
  have hle : ann a ≤ ann (a * b) := fun t ht =>
    mem_leftAnnihilator_singleton.mpr (by rw [← mul_assoc, mem_leftAnnihilator_singleton.mp ht, zero_mul])
  obtain ⟨i, hi⟩ := hnil b hbJ
  obtain ⟨t, ht0, hta⟩ := T_100982.exists_mul_ne_zero_mul_eq_zero hd b i a ha0 (by rw [hi, mul_zero])
  have ht : t ∈ (ann (a * b)).val := mem_leftAnnihilator_singleton.mpr (by rwa [← mul_assoc])
  exact hmin _ ⟨a, haJ, ha0, rfl⟩ (lt_of_le_not_ge hle fun h => ht0 (mem_leftAnnihilator_singleton.mp (h ht)))

private theorem jacobson_nilpotent_of_local (hd : P_104.left R) (hDCC : P_90.left R)
    [IsLocalRing R] (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) :
    ∃ n : ℕ, Ring.jacobson R ^ n = ⊥ := by
  by_cases hsq : Ring.jacobson R ^ 2 = Ring.jacobson R
  · exact ⟨1, by rw [Submodule.pow_one, eq_bot_of_jacobson_sq_eq hd hDCC hnil hsq]⟩
  let J := Ring.jacobson R
  obtain ⟨p, hp, hp'⟩ : ∃ p ∈ J, p ∉ J ^ 2 := by
    apply not_le_iff_exists_mem_notMem.mp
    exact fun h => hsq (le_antisymm (Ideal.pow_le_self (by decide)) h)
  have hchain := UniserialNoeth.lc_of_P76 (DistributiveCrossNoeth.P_76_left_of_local hd)
  have hJ : J = Ideal.span {p} := le_antisymm
    (fun x hx => by
      obtain ⟨r, hr⟩ := PIRMininjective.exists_mul_eq_of_depth hchain (s := 1) hp'
        (y := x) (by rwa [Submodule.pow_one])
      exact Ideal.mem_span_singleton'.mpr ⟨r, hr.symm⟩)
    ((Ideal.span_singleton_le_iff_mem _).mpr hp)
  obtain ⟨n, hn⟩ := hnil p hp
  have : (Ideal.span {p} : Ideal R).IsTwoSided := hJ ▸ inferInstanceAs J.IsTwoSided
  exact ⟨n, by rw [show Ring.jacobson R = J from rfl, hJ, Ideal.span_singleton_pow, hn,
    Ideal.span_singleton_zero]⟩

/-- A local left distributive ring with annihilator DCC is right
mininjective. A nonzero right socle forces every element of the radical
to have a nonzero left annihilator, hence to be nilpotent. -/
private theorem right_mininjective_of_local [IsLocalRing R]
    (hd : P_104.left R) (hDCC : P_90.left R) : P_179.right R := by
  by_cases h : ∃ k : R, IsAtom (Ideal.span {op k} : Ideal Rᵐᵒᵖ)
  · obtain ⟨k, hk⟩ := h
    have hk0 : k ≠ 0 := fun h => hk.1 (by simp [h])
    obtain ⟨n, he⟩ := jacobson_nilpotent_of_local hd hDCC fun s hs =>
      isNilpotent_of_mul_eq_zero_of_local hd hDCC hk0
        (PIRMininjective.mul_eq_zero_of_isAtom hk hs)
    exact PIRMininjective.P_179_right_of_local_chain
      (UniserialNoeth.lc_of_P76 (DistributiveCrossNoeth.P_76_left_of_local hd)) he
  · apply P_179_left_iff_elementwise.mpr
    intro k hk
    exact (h ⟨k.unop, by simpa using hk⟩).elim

/-- Opposite mininjectivity on one completely prime factor with nil prime radical. -/
theorem right_mininjective (hd : P_104.left R) (hDCC : P_90.left R)
    {P : Set R} (hP : IsCP P) (hPJ : P ⊆ Ring.jacobson R)
    (hnil : ∀ x ∈ P, IsNilpotent x) : P_179.right R := by
  by_cases h : ∃ k : R, IsAtom (Ideal.span {op k} : Ideal Rᵐᵒᵖ)
  · obtain ⟨k, hk⟩ := h
    have hk0 : k ≠ 0 := fun h => hk.1 (by simp [h])
    have : Nontrivial R := ⟨⟨k, 0, hk0⟩⟩
    have : IsDedekindFiniteMonoid R := T_146 (T_166 (Or.inl hd))
    have unit_of_not_mem {x : R} (hx : x ∉ P) : IsUnit x := by
      have hkx : k * x ≠ 0 := fun h =>
        hk0 (eq_zero_of_mul_eq_zero hd hDCC hP hPJ hx h)
      have hs : (Ideal.span {op (k * x)} : Ideal Rᵐᵒᵖ) = Ideal.span {op k} :=
        eq_span_of_isAtom hk (Ideal.mem_span_singleton'.mpr ⟨op x, rfl⟩)
          (fun h => hkx (op_injective h))
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp
        (hs.symm ▸ Ideal.mem_span_singleton_self (op k))
      have hkv : (k * x) * v.unop = k := congrArg unop hv
      have hJ : 1 - x * v.unop ∈ Ring.jacobson R := by
        apply hPJ
        by_contra hn
        apply hk0
        apply eq_zero_of_mul_eq_zero hd hDCC hP hPJ hn
        rw [mul_sub, mul_one, ← mul_assoc, hkv, sub_self]
      have hu := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hJ
      exact isUnit_of_mul_isUnit_left (by simpa only [sub_sub_cancel] using hu : IsUnit (x * v.unop))
    have mem_of_nonunit {x : R} (hx : ¬ IsUnit x) : x ∈ P := by
      by_contra hn
      exact hx (unit_of_not_mem hn)
    have : IsLocalRing R := IsLocalRing.of_nonunits_add fun x y hx hy =>
      (hnil _ (hP.add_mem (mem_of_nonunit hx) (mem_of_nonunit hy))).not_isUnit
    exact right_mininjective_of_local hd hDCC
  · apply P_179_left_iff_elementwise.mpr
    intro k hk
    exact (h ⟨k.unop, by simpa using hk⟩).elim

end DartLean.DistributiveDCCLocal

end

-- (merged from DartLean/Slop/Distributive/DistributiveDCCFactors.lean)

section

/-! # Completely prime factors of a distributive ring with annihilator DCC

Finite uniform dimension gives a finite family of completely prime ideals covering both
kinds of zero divisor, using the uniform ideal construction in Tuganbaev,
*Semidistributive Modules and Rings*, 1998. Semicommutativity supplies the second kind
of ideal by allowing an inserted multiplier in a zero product.

If a regular element lies in a minimal completely prime ideal, saturation at a
maximal ideal containing it produces a nilpotent product with a coefficient outside
the maximal ideal. Such coefficients have essential left annihilators. Stephenson's
criterion gives further coefficients together with nilpotent differences. The
descending chain condition then reduces the annihilator of the resulting powers
to finitely many generators, which can be killed one at a time without killing
all the powers.
-/

namespace DartLean.DistributiveDCCFactors

open MulOpposite DistributiveUniformDim SymDistACCP

universe u

variable {R : Type u} [Ring R]

/-- A left distributive ring with DCC on left annihilators is semicommutative: it is Armendariz,
has ACC on right annihilators and has finite left uniform dimension. -/
theorem P_32_of_P_104_left_of_P_90_left (hd : P_104.left R) (hDCC : P_90.left R) : P_32 R :=
  T_101950 ⟨DistributiveArmendariz.P_155_of_P_104_left hd, T_120.mpr hDCC,
    DistributiveUniform.P_85_left_of_P_90_left hd hDCC⟩

private def killsUniform (hd : P_104.left R) (U : Ideal R) : Set R :=
  {s | ∃ x ∈ hat hd U, x ≠ 0 ∧ s * x = 0}

private theorem isCP_killsUniform (hd : P_104.left R) (hsc : P_32 R)
    {U : Ideal R} (hU : IsUniformSubmodule U) : IsCP (killsUniform hd U) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.1
  refine ⟨⟨x, le_hat U hx, hx0, zero_mul _⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨x, hx, hx0, hax⟩ ⟨y, hy, hy0, hby⟩
    obtain ⟨r, s, he, he0⟩ := exists_common_of_mem_hat hU hx hx0 hy hy0
    exact ⟨r * x, (hat hd U).mul_mem_left r hx, he0, by
      rw [add_mul, ← mul_assoc, hsc _ _ hax r, he, ← mul_assoc, hsc _ _ hby s, zero_add]⟩
  · rintro r a ⟨x, hx, hx0, hax⟩
    exact ⟨x, hx, hx0, by rw [mul_assoc, hax, mul_zero]⟩
  · rintro r a ⟨x, hx, hx0, hax⟩
    exact ⟨x, hx, hx0, hsc _ _ hax a⟩
  · rintro ⟨x, _, hx0, hx⟩
    exact hx0 (by simpa using hx)
  · rintro a b ⟨x, hx, hx0, habx⟩
    by_cases hbx : b * x = 0
    · exact Or.inr ⟨x, hx, hx0, hbx⟩
    · exact Or.inl ⟨b * x, (hat hd U).mul_mem_left b hx, hbx, by rwa [← mul_assoc]⟩

private theorem finite_zero_divisor_cover (hd : P_104.left R) (hsc : P_32 R)
    (h85 : P_85.left R) :
    ∃ F : Finset (Set R), (∀ Q ∈ F, IsCP Q) ∧
      ∀ a : R, a ∉ nonZeroDivisors R → ∃ Q ∈ F, a ∈ Q := by
  classical
  obtain ⟨s, hs, hmeet⟩ := exists_uniform_finset hd h85
  let F := s.image (T hd) ∪ s.image (killsUniform hd)
  refine ⟨F, ?_, ?_⟩
  · intro Q hQ
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hQ
      exact isCP_T (hs U hU)
    · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hQ
      exact isCP_killsUniform hd hsc (hs U hU)
  · intro a ha
    rcases notMem_nonZeroDivisors_iff.mp ha with ⟨x, hx, hx0⟩ | ⟨x, hx, hx0⟩
    · let K : Ideal R :=
        { carrier := {y | a * y = 0}
          zero_mem' := mul_zero _
          add_mem' := fun {y z} hy hz => by
            change a * (y + z) = 0
            rw [mul_add, hy, hz, add_zero]
          smul_mem' := fun r {y} hy => by
            change a * (r * y) = 0
            exact (mul_assoc _ _ _).symm.trans (hsc _ _ hy r) }
      obtain ⟨U, hU, hKU⟩ := hmeet K
        ((Submodule.ne_bot_iff K).mpr ⟨x, hx, hx0⟩)
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKU
      exact ⟨killsUniform hd U, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hU), y, hy.2, hy0, hy.1⟩
    · let K := leftAnnihilator ({a} : Set R)
      obtain ⟨U, hU, hKU⟩ := hmeet K
        ((Submodule.ne_bot_iff K).mpr ⟨x, mem_leftAnnihilator_singleton.mpr hx, hx0⟩)
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKU
      exact ⟨T hd U, Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hU), y, hy.2, hy0, mem_leftAnnihilator_singleton.mp hy.1⟩

/-- An element of the minimal completely prime ideal under a maximal left ideal has a
nilpotent outside multiple. This is the saturation argument in the reduced quotient. -/
private theorem exists_mul_isNilpotent_of_mem_minCP (hd : P_104.left R) (hDCC : P_90.left R)
    {Q : Set R} (hQ : IsMinCP Q) {M : Ideal R} (hM : M.IsMaximal) (hQM : Q ⊆ M)
    {x : R} (hx : x ∈ Q) : ∃ s ∉ M, IsNilpotent (s * x) := by
  let data := DistributiveArmendariz.satData hd hM
  let saturated := DistributiveSemiNoetherian.saturate data (DistributiveSemiNoetherian.cpIntersection R)
  let hsides : (cpIdeal hQ.1).IsTwoSided := ⟨fun r hx => hQ.1.mul_right r hx⟩
  have hprimeQ : (cpIdeal hQ.1).IsPrime :=
    ⟨fun ht => hQ.1.one_not_mem ((Ideal.eq_top_iff_one _).mp ht), fun h => hQ.1.mem_or_mem h⟩
  have hprime := DistributiveSemiNoetherian.isPrime_saturate_cpIntersection data hM
  have hS : IsCP (saturated : Set R) :=
    ⟨saturated.zero_mem, fun ha hb => saturated.add_mem ha hb,
      fun a {_} h => saturated.mul_mem_left a h, fun b h => saturated.mul_mem_right b h,
      fun h => hprime.ne_top ((Ideal.eq_top_iff_one _).mpr h), fun h => hprime.mem_or_mem h⟩
  have hle : (saturated : Set R) ⊆ Q := by
    rintro a ⟨s, hs, hsa⟩
    exact (hQ.1.mem_or_mem
      (DistributiveSemiNoetherian.mem_cpIntersection.mp hsa (cpIdeal hQ.1) hsides hprimeQ)).resolve_left
      (fun h => hs (hQM h))
  have hx' : x ∈ saturated := by
    change x ∈ (saturated : Set R)
    rw [hQ.2 _ hS hle]
    exact hx
  obtain ⟨s, hs, hsx⟩ := hx'
  refine ⟨s, hs, isNilpotent_of_P_34 (T_195 (P_32_of_P_104_left_of_P_90_left hd hDCC)) fun P hP => ?_⟩
  let I := cpIdeal hP.1
  have ht : I.IsTwoSided := ⟨fun r hz => hP.1.mul_right r hz⟩
  have hp : I.IsPrime :=
    ⟨fun he => hP.1.one_not_mem ((Ideal.eq_top_iff_one _).mp he), fun he => hP.1.mem_or_mem he⟩
  exact DistributiveSemiNoetherian.mem_cpIntersection.mp hsx I ht hp

/-- A regular right factor does not change a left annihilator, so nilpotence
of a product with such a factor forces the leading factor to be left singular. -/
private theorem isEssential_leftAnnihilator_of_mul_isNilpotent
    (hd : P_104.left R) {s x : R} (hx : x ∈ nonZeroDivisors R)
    (hnil : IsNilpotent (s * x)) : IsEssential (leftAnnihilator {s}) := by
  refine (T_100982.isEssential_leftAnnihilator hd hnil).mono ?_
  intro y hy
  apply mem_leftAnnihilator_singleton.mpr
  apply (mem_nonZeroDivisors_iff.mp hx).2
  rw [mul_assoc]
  exact mem_leftAnnihilator_singleton.mp hy

private theorem pow_mul_eq_zero_of_pow_eq_zero
    (hsc : P_32 R) (a b : R) (n : ℕ) (z : R) (h : a ^ n * z = 0) :
    (a * b) ^ n * z = 0 := by
  induction n generalizing z with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, mul_assoc, mul_assoc]
    exact ih _ (by simpa only [pow_succ, mul_assoc] using hsc _ _ h b)

/-- In a semicommutative left distributive ring with left annihilator DCC,
a regular element in a maximal ideal cannot have a nilpotent left multiple
with coefficient outside that maximal ideal. -/
private theorem not_exists_mul_isNilpotent (hd : P_104.left R) (hDCC : P_90.left R)
    {x : R} (hxreg : x ∈ nonZeroDivisors R) {M : Ideal R} (hM : M.IsMaximal)
    (hxM : x ∈ M) : ¬ ∃ s ∉ M, IsNilpotent (s * x) := by
  classical
  let B : Set R := {s | s ∉ M ∧ IsNilpotent (s * x)}
  let G : Set R := {g | ∃ s ∈ B, ∃ t ∈ B, ∃ e : ℕ,
    (s * (1 - t)) ^ e = 0 ∧ g = s ^ (e + 1)}
  have hsc := P_32_of_P_104_left_of_P_90_left hd hDCC
  have h34 := T_195 hsc
  have hMcp := isCP_of_isMaximal hd hM
  have hstep {s : R} (hs : s ∈ B) :
      ∃ t ∈ B, ∃ e : ℕ, (s * (1 - t)) ^ e = 0 := by
    obtain ⟨a, c, d, h₁, h₂⟩ := DistributiveHelpers.exists_stephenson hd s x
    have htM : 1 - a ∉ M := by
      intro ht
      apply hs.1
      have haS : a * s ∈ M := h₁ ▸ M.mul_mem_left c hxM
      have htS : (1 - a) * s ∈ M := hMcp.mul_right _ ht
      convert M.add_mem haS htS using 1
      noncomm_ring
    have hn (P : Set R) (hP : IsMinCP P) : s ∈ P ∨ x ∈ P := by
      obtain ⟨n, hn⟩ := hs.2
      exact hP.1.mem_or_mem (hP.1.mem_of_pow_mem n (hn ▸ hP.1.zero_mem))
    have htx : IsNilpotent ((1 - a) * x) :=
      isNilpotent_of_P_34 h34 fun P hP => (hn P hP).elim
        (fun h => h₂ ▸ hP.1.mul_left d h) (fun h => hP.1.mul_left _ h)
    have hsa : IsNilpotent (s * a) := isNilpotent_of_P_34 h34 fun P hP => by
      rcases hn P hP with h | h
      · exact hP.1.mul_right _ h
      · rcases hP.1.mem_or_mem (h₁ ▸ hP.1.mul_left c h) with ha | hs
        · exact hP.1.mul_left s ha
        · exact hP.1.mul_right a hs
    obtain ⟨e, he⟩ := hsa
    exact ⟨1 - a, ⟨htM, htx⟩, e, by simpa only [sub_sub_cancel] using he⟩
  have hann (a : R) (ha : a ∈ leftAnnihilator G)
      {s t : R} (ht : t ∈ B) {e : ℕ} (he : (s * (1 - t)) ^ e = 0) : a * s ^ e = 0 := by
    obtain ⟨u, hu, j, hj⟩ := hstep ht
    have hat : a * t ^ (j + 1) = 0 := ha _ ⟨t, ht, u, hu, j, hj, rfl⟩
    have hpow : (s * (1 - t ^ (j + 1))) ^ e = 0 := by
      have hh := pow_mul_eq_zero_of_pow_eq_zero hsc (s * (1 - t))
        (∑ i ∈ Finset.range (j + 1), t ^ i) e 1 (by simpa using he)
      simpa only [mul_one, mul_assoc, mul_neg_geom_sum] using hh
    let c := s * (1 - t ^ (j + 1))
    have hcong (n : ℕ) : a * c ^ n = a * s ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, ← mul_assoc, ih]
        dsimp only [c]
        have hz : a * s ^ n * s * t ^ (j + 1) = 0 := by
          simpa only [mul_assoc] using hsc _ _ hat (s ^ n * s)
        rw [← mul_assoc, mul_sub, mul_one, hz, sub_zero, mul_assoc]
    rw [← hcong e, show c ^ e = 0 from hpow, mul_zero]
  rintro ⟨s, hsM, hsx⟩
  have hs : s ∈ B := ⟨hsM, hsx⟩
  obtain ⟨t, ht, e, he⟩ := hstep hs
  have hG : s ^ (e + 1) ∈ G := ⟨s, hs, t, ht, e, he, rfl⟩
  have hG0 : s ^ (e + 1) ≠ 0 :=
    fun h => hsM (hMcp.mem_of_pow_mem (e + 1) (h ▸ M.zero_mem))
  obtain ⟨F, hFG, hF⟩ := AnnihilatorTransfer.exists_finset_leftAnnihilator_eq
    (T_120.mpr hDCC) G
  have greedy (F' : Finset R) (hF' : (F' : Set R) ⊆ G) :
      ∃ a : R, a ∈ leftAnnihilator (F' : Set R) ∧ a ∉ leftAnnihilator G := by
    induction F' using Finset.induction_on with
    | empty =>
      refine ⟨1, by simp, fun h => hG0 ?_⟩
      simpa using h _ hG
    | @insert g E hg ih =>
      obtain ⟨a, haE, haG⟩ := ih (fun r hr => hF' (Finset.mem_insert_of_mem hr))
      by_cases hag : a * g = 0
      · exact ⟨a, fun r hr => (Finset.mem_insert.mp hr).elim
          (fun h => h.symm ▸ hag) (fun h => haE r h), haG⟩
      obtain ⟨v, hv, w, hw, n, hn, rfl⟩ := hF' (Finset.mem_insert_self g E)
      have hnz : a * v ^ n ≠ 0 := fun h => hag (by rw [pow_succ, ← mul_assoc, h, zero_mul])
      have hess := isEssential_leftAnnihilator_of_mul_isNilpotent hd hxreg hv.2
      have hne : (Ideal.span {a * v ^ n} : Ideal R) ≠ ⊥ := by simpa using hnz
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hne)
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hz.2
      have hzv := mem_leftAnnihilator_singleton.mp hz.1
      refine ⟨b * a, ?_, fun h => hz0 ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · rw [pow_succ, ← mul_assoc, mul_assoc b a, hzv]
        · rw [mul_assoc, haE _ hr, mul_zero]
      · rw [← mul_assoc, hann _ h hw hn]
  obtain ⟨a, ha, hn⟩ := greedy F hFG
  exact hn (hF ▸ ha)

/-- A minimal completely prime ideal consists of zero divisors. -/
private theorem not_regular_of_mem_minCP (hd : P_104.left R) (hDCC : P_90.left R)
    {Q : Set R} (hQ : IsMinCP Q) {x : R} (hx : x ∈ Q) :
    x ∉ nonZeroDivisors R := by
  intro hxreg
  obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal (cpIdeal hQ.1) fun ht =>
    hQ.1.one_not_mem ((Ideal.eq_top_iff_one _).mp ht)
  exact not_exists_mul_isNilpotent hd hDCC hxreg hM (hQM hx)
    (exists_mul_isNilpotent_of_mem_minCP hd hDCC hQ hM hQM hx)

private theorem finite_minCP (hd : P_104.left R) (hDCC : P_90.left R) :
    {P : Set R | IsMinCP P}.Finite := by
  classical
  have hsc := P_32_of_P_104_left_of_P_90_left hd hDCC
  have h85 := DistributiveUniform.P_85_left_of_P_90_left hd hDCC
  obtain ⟨F, hF, hcover⟩ := finite_zero_divisor_cover hd hsc h85
  let S := {P : Set R // IsMinCP P}
  have hsub (P : S) : ∃ Q ∈ F, P.val ⊆ Q := by
    by_contra! h
    obtain ⟨a, ha, haF⟩ := exists_forall_not_mem P.property.1.zero_mem
      (fun _ hx _ hy => P.property.1.add_mem hx hy)
      (fun x _ y hy => P.property.1.mul_left x hy) F hF h
    obtain ⟨Q, hQ, haQ⟩ := hcover a (not_regular_of_mem_minCP hd hDCC P.property ha)
    exact haF Q hQ haQ
  choose q hq hsubq using hsub
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun P : S => (⟨q P, hq P⟩ : ↥F))
  intro P P' he
  by_contra hn
  have heq : q P = q P' := congrArg Subtype.val he
  obtain ⟨a, ha, ha'⟩ := exists_one_sub_mem hd P.property.1 P'.property.1
    (P.property.not_subset P'.property (fun h => hn (Subtype.ext h)))
    (P'.property.not_subset P.property (fun h => hn (Subtype.ext h.symm)))
  apply (hF _ (hq P)).one_not_mem
  rw [show (1 : R) = a + (1 - a) by abel]
  exact (hF _ (hq P)).add_mem (hsubq P ha) (heq ▸ hsubq P' ha')

/-- Transfer a conclusion on each factor with completely prime nil radical. -/
theorem right_of_factors {P : RingProperty} (hProd : MP_5.{u} P) [Nontrivial R]
    (hd : P_104.left R) (hDCC : P_90.left R)
    (hfactor : ∀ {A : Type u} [Ring A], P_104.left A → P_90.left A →
      ∀ Q : Set A, IsCP Q → Q ⊆ Ring.jacobson A →
      (∀ a ∈ Q, IsNilpotent a) → P.right A) : P.right R := by
  have h34 := T_195 (P_32_of_P_104_left_of_P_90_left hd hDCC)
  obtain ⟨m, Q, e, hQmin, hQall, hco, hcen, hQe, hQe'⟩ :=
    exists_decomposition hd (finite_minCP hd hDCC)
      (fun z hz => isNilpotent_of_P_34 h34 hz)
  have : Nonempty (Fin m) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal R
    obtain ⟨Q₀, hQ₀, -⟩ := exists_isMinCP_subset (isCP_of_isMaximal hd hM)
    obtain ⟨i, -⟩ := hQall Q₀ hQ₀
    exact ⟨i⟩
  let A (i : Fin m) := (hco.idem i).Corner
  refine PIRNIDecomposition.left_of_ringEquiv_pi hProd (fun i => (A i)ᵐᵒᵖ)
    ((RingEquiv.op (hco.ringEquivOfIsMulCentral hcen)).trans (RingEquiv.piMulOpposite A))
      (fun i => ?_)
  let π := (Pi.evalRingHom A i).comp (hco.ringEquivOfIsMulCentral hcen).toRingHom
  have hπ (a : R) : (π a).val = e i * a * e i := rfl
  have hπsurj : Function.Surjective π := fun c => ⟨c.val, Subtype.ext (by
    rw [hπ]
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff (hco.idem i)).mp c.property
    rw [h1, h2])⟩
  have hπe : π (e i) = 1 := Subtype.ext (by rw [hπ, (hco.idem i).eq, (hco.idem i).eq]; rfl)
  have hker : ∀ a, π a = 0 → a ∈ Q i := by
    intro a ha
    have h1 : e i * a * e i = 0 := by rw [← hπ, ha]; rfl
    have h2 : e i * a = 0 := by
      rw [← h1, mul_assoc, ← (hcen i).comm a, ← mul_assoc, (hco.idem i).eq]
    have : a = (1 - e i) * a + e i * a := by noncomm_ring
    rw [this, h2, add_zero]
    exact (hQmin i).1.mul_right _ (hQe i)
  have hnil (a : A i) (ha : a ∈ π '' Q i) : IsNilpotent a := by
    obtain ⟨b, hb, rfl⟩ := ha
    have hb' : IsNilpotent (e i * b) := isNilpotent_of_P_34 h34
      (fun P hP => by
        obtain ⟨j, rfl⟩ := hQall P hP
        by_cases hij : i = j
        · subst j
          exact (hQmin i).1.mul_left _ hb
        · exact (hQmin j).1.mul_right _ (hQe' i j hij))
    simpa [map_mul, hπe] using hb'.map π
  exact hfactor (MP_7_P_104 (hco.idem i) hd) (MP_7_P_90 (hco.idem i) hDCC)
    (π '' Q i) (isCP_image π hπsurj (hQmin i).1 hker)
    (CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := cpIdeal
      (isCP_image π hπsurj (hQmin i).1 hker)) hnil) hnil

end DartLean.DistributiveDCCFactors

end
