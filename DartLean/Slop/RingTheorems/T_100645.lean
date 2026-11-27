module

public import DartLean.Slop.RingTheorems.T_100643
public import DartLean.Slop.RingTheorems.T_100980
public import DartLean.Slop.RingTheorems.T_100543
public import DartLean.Slop.RingTheorems.T_100542
public import DartLean.Slop.RingTheorems.T_217
public import DartLean.Slop.RingTheorems.T_84
public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # `T_100645` — FPF (both) ∧ right Kasch ⟹ self-injective (both) ∧ right PF

**Citation.**  None: this project's own proof.

**Proof.**
0. `T_100980`: left FPF ∧ right Kasch ⟹ semilocal.
1. `T_100643`: semilocal ∧ left FPF ∧ right Kasch ⟹ left self-injective.
2. Utumi (`T_217`, mirrored): left self-injective ∧ semilocal ⟹ semiperfect.
3. `T_100543`: semiperfect ∧ FPF (both) ⟹ simple-injective (both).
4. *Essential right socle* (`KaschFPFSocle.P_101_left_of_P_25_of_P_79_of_P_81`, at `Rᵐᵒᵖ`):
   over a semiperfect right FPF ring every `ε R` (`ε` local) is uniform (Faith–Page 2.1A,
   `InjectivityRules.uniform_of_fpf`).  Right Kasch puts a minimal right ideal of each simple type
   into some `εᵢ R`; uniformity makes the type of `εᵢ` determine the type of that minimal right
   ideal, so a pigeonhole on the finitely many types (`ContKasch.pigeon_local`) puts a minimal right
   ideal into every `εᵢ R`, and `R = ⨁ εᵢ R` then has essential right socle.  (This is
   the count "every `eR` has nonzero socle".)
5. `T_100542`: semiperfect ∧ right FPF ∧ right simple-injective ∧ essential right socle ⟹
   right self-injective.
6. `T_84`: right Kasch ∧ right self-injective ⟺ right PF.

Right FPF is used in steps 3–5 only; left FPF in steps 1 and 3.
-/

namespace KaschFPFSocle

open ContKasch

variable {R : Type u} [Ring R]

/-- In a uniform `R ε`, a minimal `R x` lies in every nonzero cyclic `R y`. -/
theorem exists_mul_eq_of_uniform {ε x y : R} (hu : IsUniformSubmodule (Ideal.span {ε} :
    Submodule R R)) (hx : IsMinElt x) (hxε : x * ε = x) (hy0 : y ≠ 0)
    (hyε : y * ε = y) : ∃ v : R, v * y = x := by
  have hle : ∀ z : R, z * ε = z → Ideal.span {z} ≤ Ideal.span {ε} := fun z hz => by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hz]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ε)
  have hne := hu.2 _ _ (hle x hxε) (hle y hyε)
    (fun h => hx.1 (Ideal.span_singleton_eq_bot.mp h))
    (fun h => hy0 (Ideal.span_singleton_eq_bot.mp h))
  obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hz1
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hz2
  obtain ⟨w, hw⟩ := hx.2 p hz0
  exact ⟨w * q, by rw [mul_assoc, hq, hw]⟩

/-- **Semiperfect ∧ left FPF ∧ left Kasch ⟹ essential left socle.** -/
theorem P_101_left_of_P_25_of_P_79_of_P_81 (h25 : P_25 R) (hFPF : P_79.{u}.left R)
    (hK : P_81.left R) : P_101.left R := by
  classical
  have hR := isSemiperfectRing_of_P_25 h25
  obtain ⟨n, ε, hcoi, hloc, hu⟩ := DartLean.PageFPF.exists_decomposition h25 hFPF
  have hsum : ∑ i, ε i = 1 := hcoi.complete
  -- every local `e` has a minimal `X` with `e X = X` inside some `R εᵢ`
  have hdata : ∀ e : R, IsLocalIdempotent e →
      ∃ (i : Fin n) (x : R), IsMinElt x ∧ x * ε i = x ∧ e * x = x := by
    intro e he
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _
      (span_one_sub_ne_top he.isIdempotentElem he.ne_zero)
    obtain ⟨a, ha0, hann⟩ := DartLean.KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch hK hm
    have ha := isMinElt_of_ann hm ha0 hann
    have hea : e * a = a := by
      have := hann _ (hle (Ideal.mem_span_singleton_self _))
      rw [sub_mul, one_mul, sub_eq_zero] at this
      exact this.symm
    obtain ⟨i, hi⟩ : ∃ i, a * ε i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply ha0
      rw [← mul_one a, ← hsum, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => hcon i
    refine ⟨i, a * ε i, ha.mul_right hi, ?_, by rw [← mul_assoc, hea]⟩
    rw [mul_assoc, (hcoi.idem i).eq]
  choose I X hX hXε hEX using fun e : {e : R // IsLocalIdempotent e} => hdata e.val e.property
  let σ : {e : R // IsLocalIdempotent e} → {e : R // IsLocalIdempotent e} :=
    fun e => ⟨ε (I e), hloc (I e)⟩
  have hinj : ∀ a a', typ (σ a).val = typ (σ a').val → typ a.val = typ a'.val := by
    intro a a' h
    obtain ⟨r, hr⟩ := exists_not_mem_of_typ_eq (hloc (I a')) (hloc (I a)) h.symm
    obtain ⟨c, d, hfc, hcg, hgd, hdf, hcd⟩ :=
      exists_retract (hloc (I a)) (hloc (I a')).isIdempotentElem hr
    have hxc0 : X a * c ≠ 0 := fun h0 => (hX a).1 (by
      rw [← hXε a, ← hcd, ← mul_assoc, h0, zero_mul])
    obtain ⟨v, hv⟩ := exists_mul_eq_of_uniform (hu (I a'))
      (hX a') (hXε a') hxc0 (by rw [mul_assoc, hcg])
    have hne : a'.val * v * a.val * X a ≠ 0 := by
      intro h0
      apply (hX a').1
      calc X a' = a'.val * (v * (X a * c)) := by rw [hv, hEX a']
        _ = a'.val * v * (a.val * X a) * c := by rw [hEX a]; simp only [mul_assoc]
        _ = 0 := by rw [← mul_assoc (a'.val * v), h0, zero_mul]
    exact (typ_eq_of_not_mem a'.property a.property fun hJ => hne ((hX a).jac_mul hJ)).symm
  -- every `R εᵢ` contains a minimal left ideal
  have hmin : ∀ i, ∃ y : R, IsMinElt y ∧ y * ε i = y := by
    intro i
    obtain ⟨a, ha⟩ := pigeon_local hR σ hinj ⟨ε i, hloc i⟩
    obtain ⟨r, hr⟩ := exists_not_mem_of_typ_eq (hloc i) (hloc (I a)) ha.symm
    obtain ⟨c, d, hfc, hcg, hgd, hdf, hcd⟩ :=
      exists_retract (hloc (I a)) (hloc i).isIdempotentElem hr
    have hxc0 : X a * c ≠ 0 := fun h0 => (hX a).1 (by
      rw [← hXε a, ← hcd, ← mul_assoc, h0, zero_mul])
    exact ⟨X a * c, (hX a).mul_right hxc0, by rw [mul_assoc, hcg]⟩
  choose Y hY hYε using hmin
  -- push any nonzero element into the socle, one summand `R εᵢ` at a time
  refine isEssential_of_forall_exists_smul fun x hx0 => ?_
  have key : ∀ S : Finset (Fin n), ∃ r : R, r * x ≠ 0 ∧ ∀ i ∈ S, r * x * ε i ∈ Ring.socle R := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by rwa [one_mul], fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i S hiS ih =>
      obtain ⟨r, hr0, hrS⟩ := ih
      by_cases hz : r * x * ε i = 0
      · refine ⟨r, hr0, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hz]; exact Submodule.zero_mem _
        · exact hrS j hj
      · obtain ⟨v, hv⟩ := exists_mul_eq_of_uniform (hu i) (hY i) (hYε i) hz
          (by rw [mul_assoc, (hcoi.idem i).eq])
        refine ⟨v * r, fun h0 => (hY i).1 ?_, fun j hj => ?_⟩
        · rw [← hv, show v * (r * x * ε i) = v * r * x * ε i by simp only [mul_assoc], h0,
            zero_mul]
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · rw [show v * r * x * ε j = v * (r * x * ε j) by simp only [mul_assoc], hv]
            exact (hY j).mem_socle
          · rw [show v * r * x * ε j = v * (r * x * ε j) by simp only [mul_assoc]]
            exact Ideal.mul_mem_left _ v (hrS j hj)
  obtain ⟨r, hr0, hrS⟩ := key Finset.univ
  refine ⟨r, hr0, ?_⟩
  rw [smul_eq_mul, ← mul_one (r * x), ← hsum, Finset.mul_sum]
  exact Submodule.sum_mem _ fun i _ => hrS i (Finset.mem_univ i)

end KaschFPFSocle

variable {R : Type u} [Ring R]

/-- **T_100645** (side codes `1:79 ∧ 3:81 ⟹ 1:80 ∧ 3:78`): *FPF (both sides) ∧ right Kasch ⟹
self-injective (both sides) ∧ right PF.* -/
@[dart_ring_theorem]
theorem T_100645 :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ P_81.right R →
      (P_80.left R ∧ P_80.right R) ∧ P_78.right R := by
  rintro ⟨⟨hl, hr⟩, hK⟩
  have h24 : P_24 R := T_100980 ⟨hl, hK⟩
  have hSIl : P_80.left R := T_100643 ⟨hl, hK⟩
  have h25 : P_25 R := by
    have h25op : P_25 Rᵐᵒᵖ := T_217 (R := Rᵐᵒᵖ)
      ⟨P_80.well_defined (RingEquiv.opOp R) hSIl, P_24.symmetric h24⟩
    exact P_25.well_defined (RingEquiv.opOp R).symm (P_25.symmetric h25op)
  have h107 := T_100543 ⟨h25, hl, hr⟩
  have h101 : P_101.right R :=
    KaschFPFSocle.P_101_left_of_P_25_of_P_79_of_P_81 (R := Rᵐᵒᵖ) (P_25.symmetric h25) hr hK
  have hSIr : P_80.right R := T_100542 ⟨h25, hr, h107.2, h101⟩
  exact ⟨⟨hSIl, hSIr⟩, (T_84 (R := Rᵐᵒᵖ)).mpr ⟨hK, hSIr⟩⟩

/-- **T_100645, mirror** (side codes `1:79 ∧ 2:81 ⟹ 1:80 ∧ 2:78`). -/
theorem T_100645_left :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ P_81.left R →
      (P_80.left R ∧ P_80.right R) ∧ P_78.left R := by
  rintro ⟨⟨hl, hr⟩, hK⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := T_100645 (R := Rᵐᵒᵖ)
    ⟨⟨hr, P_79.well_defined (RingEquiv.opOp R) hl⟩,
      P_81.well_defined (RingEquiv.opOp R) hK⟩
  exact ⟨⟨P_80.well_defined (RingEquiv.opOp R).symm h2, h1⟩,
    P_78.well_defined (RingEquiv.opOp R).symm h3⟩

end DartLean
