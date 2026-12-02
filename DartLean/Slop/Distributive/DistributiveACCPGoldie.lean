module

public import DartLean.Slop.Distributive.SymmetricDistributiveACCP
public import DartLean.Slop.RingProperties.P_36.Meta
public import DartLean.Slop.Distributive.ChainACCP
public import DartLean.Slop.Distributive.DistributiveCrossNoetherian
public import DartLean.Slop.RingTheorems.T_461
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingProperties.P_109.Meta

@[expose] public section

universe u

namespace DartLean

/-! # Left distributive ∧ right ACCP ∧ left Goldie: the structure theorem

Engine of `T_101236` / `T_101237`, written left-handed: `B` has a distributive lattice of left
ideals (`P_104.left`), ACC on principal right ideals (`P_88.right`) and is left Goldie
(`P_86.left`).  Then `B` is a finite product of rings each of which is either a left distributive
domain or a local ring whose maximal ideal is nil; every factor is left uniform, so `B` is
symmetric (`P_36`) and left quasi-continuous (`P_109.left`).

* `DistributiveUniformDim.exists_cp_family` (Tuganbaev 1998, 7.13 + 9.2(1), left-handed): a finite
  family `F` of pairwise incomparable completely prime ideals with nilpotent intersection `N`;
  elements outside `⋃ F` have zero left annihilator (`eq_zero_of_mul_good`, Tuganbaev 9.2(2)).
* Every cp ideal contains a member of `F`, so `F` is exactly the set of minimal cp ideals, and
  `SymDistACCP.exists_decomposition` splits `B` along central idempotents `eᵢ`.
* On the factor `Cᵢ = eᵢ B eᵢ`, the image `Q̄ᵢ` of the `i`-th minimal cp ideal is nil, and every
  element with a nonzero left annihilator lies in `Q̄ᵢ` (`hzd`).
* `isUnit_of_notMem` (the new step): if `Q̄ ≠ 0`, every `t ∉ Q̄` is a unit.  From `Q̄ ⊆ Q̄ t`
  (Stephenson + nilpotence, Tuganbaev 9.1(1)) a nonzero `z ∈ Q̄` gives `z = x₁ t = x₂ t² = ⋯`
  with `xₖ ∈ Q̄`; right ACCP on `x₀ C ⊆ x₁ C ⊆ ⋯` gives `xₙ₊₁ (1 - t c) = 0`, so `1 - t c ∈ Q̄`;
  hence `t` is a unit.  So the factor is local with nil maximal ideal `Q̄`, or `Q̄ = 0` and the
  factor is a domain.
* Local factor: a left chain ring (Stephenson) and symmetric (`SemiperfectDistACCP.P_36_of_local`).
  Domain factor: left uniform by Tuganbaev 5.13(1).  Uniform ⟹ quasi-continuous is `T_461`.
-/

namespace SemiperfectDistACCP

open UniserialNoeth

variable {R : Type u} [Ring R]

/-- A local ring in which every nonzero element is `w pᵏ` (`w` a unit) is symmetric. -/
theorem P_36_of_forall_eq_unit_mul_pow [IsLocalRing R] {p : R}
    (hp : ∀ a : R, a ≠ 0 → ∃ k : ℕ, ∃ w : R, IsUnit w ∧ a = w * p ^ k) : P_36 R := by
  by_cases hpu : IsUnit p
  · -- every nonzero element is a unit: no zero divisors
    have hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0 := by
      intro a b hab
      by_contra h
      push Not at h
      obtain ⟨k, w, hw, rfl⟩ := hp a h.1
      exact h.2 ((hw.mul (hpu.pow k)).mul_right_eq_zero.mp hab)
    intro a b c habc
    rcases hdom _ _ habc with h | h
    · rcases hdom _ _ h with h | h <;> simp [h]
    · simp [h]
  -- every non-unit lies in `R p`
  have hJ : ∀ a : R, ¬IsUnit a → ∃ r, a = r * p := by
    intro a ha
    by_cases ha0 : a = 0
    · exact ⟨0, by rw [ha0, zero_mul]⟩
    obtain ⟨k, w, hw, rfl⟩ := hp a ha0
    rcases k with _ | k
    · exact absurd (by simpa using hw) ha
    · exact ⟨w * p ^ k, by rw [pow_succ, mul_assoc]⟩
  have hcomm : ∀ (n : ℕ) (r : R), ∃ r', p ^ n * r = r' * p ^ n := by
    intro n
    induction n with
    | zero => exact fun r => ⟨r, by simp⟩
    | succ n ih =>
      intro r
      obtain ⟨r₁, hr₁⟩ := hJ (p * r) (not_isUnit_mul_right hpu r)
      obtain ⟨r₂, hr₂⟩ := ih r₁
      exact ⟨r₂, by rw [pow_succ, mul_assoc, hr₁, ← mul_assoc, hr₂, mul_assoc, ← pow_succ]⟩
  have hunit : ∀ (n : ℕ) (v : R), IsUnit v → ∃ v', IsUnit v' ∧ p ^ n * v = v' * p ^ n := by
    intro n v hv
    by_cases hpn : p ^ n = 0
    · exact ⟨1, isUnit_one, by rw [hpn, zero_mul, mul_zero]⟩
    obtain ⟨v', hv'⟩ := hcomm n v
    refine ⟨v', ?_, hv'⟩
    by_contra hnu
    obtain ⟨V, rfl⟩ := hv
    obtain ⟨v'', hv''⟩ := hcomm n ↑V⁻¹
    apply hpn
    refine eq_zero_of_eq_mul (not_isUnit_mul_right hnu v'') ?_
    calc p ^ n = p ^ n * ↑V * ↑V⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = v' * (p ^ n * ↑V⁻¹) := by rw [hv', mul_assoc]
      _ = v' * v'' * p ^ n := by rw [hv'', mul_assoc]
  -- products of "unit times power"
  have hmul : ∀ (u v : R) (i j : ℕ), IsUnit u → IsUnit v →
      ∃ U, IsUnit U ∧ u * p ^ i * (v * p ^ j) = U * p ^ (i + j) := by
    intro u v i j hu hv
    obtain ⟨v', hv', h⟩ := hunit i v hv
    refine ⟨u * v', hu.mul hv', ?_⟩
    rw [pow_add, mul_assoc u, ← mul_assoc (p ^ i), h]
    simp only [mul_assoc]
  intro a b c habc
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨i, u, hu, rfl⟩ := hp a ha
  obtain ⟨j, v, hv, rfl⟩ := hp b hb
  obtain ⟨k, w, hw, rfl⟩ := hp c hc
  obtain ⟨U₁, hU₁, h₁⟩ := hmul u v i j hu hv
  obtain ⟨U₂, hU₂, h₂⟩ := hmul U₁ w (i + j) k hU₁ hw
  obtain ⟨U₃, hU₃, h₃⟩ := hmul u w i k hu hw
  obtain ⟨U₄, hU₄, h₄⟩ := hmul U₃ v (i + k) j hU₃ hv
  rw [h₁, h₂] at habc
  rw [h₃, h₄, show i + k + j = i + j + k by omega, hU₂.mul_right_eq_zero.mp habc, mul_zero]

/-- A local left distributive ring with right ACCP is symmetric. -/
theorem P_36_of_local [IsLocalRing R] (hd : P_104.left R) (h88 : P_88.right R) : P_36 R := by
  have hlc : LC R := lc_of_P76 (DistributiveCrossNoeth.P_76_left_of_local hd)
  obtain ⟨p, hp⟩ := ChainACCP.exists_forall_eq_unit_mul_pow hlc h88
  exact P_36_of_forall_eq_unit_mul_pow hp

end SemiperfectDistACCP

namespace DistribACCPGoldie

open DistributiveUniformDim SymDistACCP

section Factor

variable {C : Type u} [Ring C]

/-- `Q ⊆ Q t` for `t ∉ Q` (Tuganbaev 1998, 9.1(1), left-handed). -/
theorem exists_eq_mul_of_notMem (hd : P_104.left C) {Q : Set C} (hQ : IsCP Q)
    (hnil : ∀ q ∈ Q, IsNilpotent q) {t : C} (ht : t ∉ Q) {y : C} (hy : y ∈ Q) :
    ∃ y' ∈ Q, y = y' * t := by
  obtain ⟨α, c, d, h1, h2⟩ := DistributiveHelpers.exists_stephenson hd t y
  have hα : α ∈ Q := (hQ.mem_or_mem (h1 ▸ hQ.mul_left c hy)).resolve_right ht
  have hd' : d ∈ Q := (hQ.mem_or_mem (h2 ▸ hQ.mul_left _ hy)).resolve_right ht
  have hu : IsUnit (1 - α) := (hnil α hα).isUnit_one_sub
  refine ⟨↑hu.unit⁻¹ * d, hQ.mul_left _ hd', ?_⟩
  rw [mul_assoc, ← h2, ← mul_assoc]
  simp

/-- An element with a left and a right inverse is a unit. -/
theorem isUnit_of_mul_eq_one_of_mul_eq_one {t r l : C} (hr : t * r = 1) (hl : l * t = 1) :
    IsUnit t := by
  have hlr : l = r := by
    calc l = l * (t * r) := by rw [hr, mul_one]
      _ = r := by rw [← mul_assoc, hl, one_mul]
  exact ⟨⟨t, r, hr, hlr ▸ hl⟩, rfl⟩

/-- **The ACCP step.**  If the nil cp ideal `Q` is nonzero and contains every element with a
nonzero left annihilator, then every `t ∉ Q` is a unit. -/
theorem isUnit_of_notMem (hd : P_104.left C) (h88 : P_88.right C) {Q : Set C} (hQ : IsCP Q)
    (hnil : ∀ q ∈ Q, IsNilpotent q) (hzd : ∀ x y : C, x * y = 0 → x ≠ 0 → y ∈ Q)
    {z : C} (hz : z ∈ Q) (hz0 : z ≠ 0) {t : C} (ht : t ∉ Q) : IsUnit t := by
  have hstep : ∀ y ∈ Q, ∃ y' ∈ Q, y = y' * t := fun y hy =>
    exists_eq_mul_of_notMem hd hQ hnil ht hy
  choose! g hgQ hg using hstep
  let r : ℕ → C := fun n => g^[n] z
  have hrQ : ∀ n, r n ∈ Q := fun n => by
    induction n with
    | zero => exact hz
    | succ n ih =>
      simp only [r, Function.iterate_succ_apply']
      exact hgQ _ ih
  have hr : ∀ n, r n = r (n + 1) * t := fun n => by
    simp only [r, Function.iterate_succ_apply']
    exact hg _ (hrQ n)
  have hr0 : ∀ n, r n ≠ 0 := fun n => by
    induction n with
    | zero => exact hz0
    | succ n ih => intro h; exact ih (by rw [hr n, h, zero_mul])
  obtain ⟨n, c, hc⟩ : ∃ n c, r (n + 1) = r n * c := by
    by_contra hcon
    push Not at hcon
    exact ReversibleDistributiveACCP.not_exists_strict_chain h88
      ⟨r, fun k => ⟨⟨t, hr k⟩, fun ⟨c, hc⟩ => hcon k c hc⟩⟩
  have h1 : 1 - t * c ∈ Q := hzd (r (n + 1)) _ (by
    rw [mul_sub, mul_one, ← mul_assoc, ← hr n, ← hc, sub_self]) (hr0 _)
  have hcQ : c ∉ Q := fun h => hQ.one_not_mem (by
    simpa using hQ.add_mem h1 (hQ.mul_left t h))
  have h2 : 1 - c * t ∈ Q := by
    have : (c * t - 1) * c ∈ Q := by
      have e : (c * t - 1) * c = -(c * (1 - t * c)) := by noncomm_ring
      rw [e]
      simpa using hQ.mul_left (-c) h1
    have := (hQ.mem_or_mem this).resolve_right hcQ
    have e : 1 - c * t = -(c * t - 1) := by abel
    rw [e]
    simpa using hQ.mul_left (-1) this
  have hu1 : IsUnit (t * c) := by
    simpa using (hnil _ h1).isUnit_one_sub
  have hu2 : IsUnit (c * t) := by
    simpa using (hnil _ h2).isUnit_one_sub
  exact isUnit_of_mul_eq_one_of_mul_eq_one (r := c * ↑hu1.unit⁻¹) (l := ↑hu2.unit⁻¹ * c)
    (by rw [← mul_assoc]; simp) (by rw [mul_assoc]; simp)

/-- **One factor.**  A left distributive ring with right ACCP and a nil cp ideal `Q` containing
every element with a nonzero left annihilator is symmetric and left uniform: it is a domain
(`Q = 0`) or local with maximal ideal `Q`. -/
theorem P_36_P_105_of_factor (hd : P_104.left C) (h88 : P_88.right C) {Q : Set C} (hQ : IsCP Q)
    (hnil : ∀ q ∈ Q, IsNilpotent q) (hzd : ∀ x y : C, x * y = 0 → x ≠ 0 → y ∈ Q) :
    P_36 C ∧ P_105.left C := by
  have hnt : Nontrivial C := ⟨⟨0, 1, fun h => hQ.one_not_mem (h ▸ hQ.zero_mem)⟩⟩
  change P_36 C ∧ Nontrivial C ∧ ∀ I J : Ideal C, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥
  by_cases hQ0 : ∀ q ∈ Q, q = 0
  · have hdom : ∀ a b : C, a * b = 0 → a = 0 ∨ b = 0 := fun a b hab =>
      (hQ.mem_or_mem (hab ▸ hQ.zero_mem)).imp (hQ0 a) (hQ0 b)
    refine ⟨fun a b c habc => ?_, hnt, fun I J hI hJ hIJ => ?_⟩
    · rcases hdom _ _ habc with h | h
      · rcases hdom _ _ h with h | h <;> simp [h]
      · simp [h]
    · obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
      have hdis : Disjoint (Ideal.span {x} : Ideal C) (Ideal.span {y}) := by
        rw [disjoint_iff, ← le_bot_iff, ← hIJ]
        exact inf_le_inf ((Ideal.span_singleton_le_iff_mem _).mpr hxI)
          ((Ideal.span_singleton_le_iff_mem _).mpr hyJ)
      obtain ⟨s, hs1, hs2⟩ := DistributiveUniform.exists_mul_eq_zero_of_disjoint hd hdis
      rcases hdom _ _ hs1 with h | h
      · rw [h, sub_zero, one_mul] at hs2
        exact hy0 hs2
      · exact hx0 h
  · push Not at hQ0
    obtain ⟨z, hz, hz0⟩ := hQ0
    have hunit : ∀ a : C, ¬ IsUnit a → a ∈ Q := fun a ha =>
      by_contra fun h => ha (isUnit_of_notMem hd h88 hQ hnil hzd hz hz0 h)
    have hnu : ∀ a ∈ Q, ¬ IsUnit a := by
      rintro a ha ⟨u, rfl⟩
      exact hQ.one_not_mem (by simpa using hQ.mul_left (↑u⁻¹ : C) ha)
    have : IsLocalRing C := IsLocalRing.of_nonunits_add fun a b ha hb =>
      hnu _ (hQ.add_mem (hunit a ha) (hunit b hb))
    refine ⟨SemiperfectDistACCP.P_36_of_local hd h88, hnt, fun I J hI hJ => ?_⟩
    rcases DistributiveCrossNoeth.P_76_left_of_local hd I J with h | h
    · rwa [inf_eq_left.mpr h]
    · rwa [inf_eq_right.mpr h]

end Factor

variable {B : Type u} [Ring B]

/-- The zero ring is left quasi-continuous. -/
theorem P_109_left_of_subsingleton [Subsingleton B] : P_109.left B := by
  refine ⟨fun N => ⟨⊤, ⟨⊥, isCompl_top_bot⟩, le_top, fun K _ hK =>
    absurd (Subsingleton.elim K ⊥) hK⟩, fun e f _ _ _ => ⟨⊥, ?_⟩⟩
  rw [Subsingleton.elim (Ideal.span {e} ⊔ Ideal.span {f}) ⊤]
  exact isCompl_top_bot

/-- **Structure theorem (left-handed).**  A left distributive, left Goldie ring with ACC on
principal right ideals is symmetric and left quasi-continuous. -/
theorem P_36_P_109_left (hd : P_104.left B) (h88 : P_88.right B) (h86 : P_86.left B) :
    P_36 B ∧ P_109.left B := by
  classical
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨fun _ _ _ _ => Subsingleton.elim _ _, P_109_left_of_subsingleton⟩
  obtain ⟨h89, h85⟩ := T_116_mirror.mp h86
  obtain ⟨F, hF, -, hinc, K, hK⟩ := exists_cp_family hd h85 h89
  -- every cp ideal contains a member of `F`
  have hcontain : ∀ P : Set B, IsCP P → ∃ Q ∈ F, Q ⊆ P := by
    intro P hP
    by_contra hcon
    push Not at hcon
    have hx : ∀ Q ∈ F, ∃ x ∈ Q, x ∉ P := fun Q hQ => Set.not_subset.mp (hcon Q hQ)
    choose! x hxQ hxP using hx
    let l := F.toList.map x
    have hl : l.prod ∈ NN F := fun Q hQ => (hF Q hQ).prod_mem _
      ⟨x Q, List.mem_map.mpr ⟨Q, Finset.mem_toList.mpr hQ, rfl⟩, hxQ Q hQ⟩
    obtain ⟨n, hn⟩ := isNilpotent_of_mem_NN hK hl
    have hlP : l.prod ∈ P := hP.mem_of_pow_mem n (hn ▸ hP.zero_mem)
    exact hP.prod_not_mem l (fun y hy => by
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hy
      exact hxP Q (Finset.mem_toList.mp hQ)) hlP
  -- `F` is the set of minimal cp ideals
  have hmin : ∀ P : Set B, IsMinCP P ↔ P ∈ F := by
    intro P
    constructor
    · intro hP
      obtain ⟨Q, hQ, hQP⟩ := hcontain P hP.1
      rwa [← hP.2 Q (hF Q hQ) hQP]
    · intro hP
      refine ⟨hF P hP, fun Q hQ hQP => ?_⟩
      obtain ⟨Q', hQ', hQ'Q⟩ := hcontain Q hQ
      have := hinc Q' hQ' P hP (hQ'Q.trans hQP)
      subst this
      exact le_antisymm hQP hQ'Q
  have hfin : {P : Set B | IsMinCP P}.Finite :=
    F.finite_toSet.subset fun P hP => (hmin P).mp hP
  have hnil' : ∀ z : B, (∀ P : Set B, IsMinCP P → z ∈ P) → IsNilpotent z := fun z hz =>
    isNilpotent_of_mem_NN hK fun P hP => hz P ((hmin P).mpr hP)
  obtain ⟨m, Q, e, hQmin, hQall, hco, hcen, hQe, hQe'⟩ := exists_decomposition hd hfin hnil'
  have hne : Nonempty (Fin m) := by
    rcases m with _ | m
    · exfalso
      have h1 : (1 : B) = 0 := by rw [← hco.complete]; simp
      exact one_ne_zero h1
    · exact ⟨0⟩
  suffices hfac : ∀ i, P_36 (hco.idem i).Corner ∧ P_105.left (hco.idem i).Corner from
    ⟨PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_36 (fun i => (hco.idem i).Corner)
      (hco.ringEquivOfIsMulCentral hcen) fun i => (hfac i).1,
    PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_109 (fun i => (hco.idem i).Corner)
      (hco.ringEquivOfIsMulCentral hcen) fun i => T_461_mirror (hfac i).2⟩
  intro i
  let π : B →+* (hco.idem i).Corner :=
    (Pi.evalRingHom (fun j => (hco.idem j).Corner) i).comp
      (hco.ringEquivOfIsMulCentral hcen).toRingHom
  have hπ : ∀ a, (π a).val = e i * a * e i := fun a => rfl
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
  refine P_36_P_105_of_factor (MP_7_P_104 (hco.idem i) hd)
    (ACCPCorner.P_88_right_corner (hco.idem i) h88) (isCP_image π hπsurj (hQmin i).1 hker) ?_ ?_
  · -- the image of `Q i` is nil
    rintro _ ⟨q, hq, rfl⟩
    have hm : e i * q * e i ∈ NN F := fun P hP => by
      obtain ⟨j, rfl⟩ := hQall P ((hmin P).mpr hP)
      by_cases hij : i = j
      · subst hij
        exact (hQmin i).1.mul_right _ ((hQmin i).1.mul_left _ hq)
      · exact (hQmin j).1.mul_right _ ((hQmin j).1.mul_right _ (hQe' i j hij))
    have hπq : π (e i * q * e i) = π q := by rw [map_mul, map_mul, hπe, one_mul, mul_one]
    rw [← hπq]
    exact (isNilpotent_of_mem_NN hK hm).map π
  · -- an element with a nonzero left annihilator lies in the image of `Q i`
    intro x y hxy hx0
    have hxe : x.val * e i = x.val := ((Subsemigroup.mem_corner_iff (hco.idem i)).mp x.property).2
    have hye : e i * y.val * e i = y.val := by
      obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff (hco.idem i)).mp y.property
      rw [h1, h2]
    have hxy' : x.val * y.val = 0 := congrArg Subtype.val hxy
    have hkill : x.val * (y.val + (1 - e i)) = 0 := by
      rw [mul_add, hxy', mul_sub, mul_one, hxe, sub_self, add_zero]
    have hng : ¬ DistributiveUniformDim.Good F (y.val + (1 - e i)) := fun hg =>
      hx0 (Subtype.ext (eq_zero_of_mul_good hF hd hK h89 hg hkill))
    obtain ⟨P, hP, hyP⟩ : ∃ P ∈ F, y.val + (1 - e i) ∈ P := by
      simpa [DistributiveUniformDim.Good] using hng
    obtain ⟨j, rfl⟩ := hQall P ((hmin P).mpr hP)
    have hij : i = j := by
      by_contra hij
      have hy : y.val ∈ Q j := hye ▸ (hQmin j).1.mul_right _
        ((hQmin j).1.mul_right _ (hQe' i j hij))
      have h1 : 1 - e i ∈ Q j := by
        simpa using (hQmin j).1.sub_mem hyP hy
      exact (hQmin j).1.one_not_mem (by simpa using (hQmin j).1.add_mem h1 (hQe' i j hij))
    subst hij
    have hy : y.val ∈ Q i := by simpa using (hQmin i).1.sub_mem hyP (hQe i)
    exact ⟨y.val, hy, Subtype.ext (by rw [hπ, hye])⟩

end DistribACCPGoldie

end DartLean
