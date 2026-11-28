module

public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.RingTheorems.T_101469
import DartLean.Slop.Excellence.J2NoetherianHelpers
import DartLean.Slop.Excellence.UniversallyJapanese
import DartLean.Slop.Injectivity.PInjective
import DartLean.Slop.Socle.MinIdealSocle

@[expose] public section

namespace DartLean

/-! # J-2 principally injective rings have essential socle

The J-2 chain obstruction gives ACC on primes. Finiteness of minimal primes
then gives ACC on radical ideals by well-founded induction on prime ideals.

Choose a nonzero element of a given ideal with maximal radical annihilator.
Its cyclic annihilator quotient is principally injective and all its nonunits
are nilpotent. T-nilpotence then produces a nonzero element killed by all
nonunits, giving a simple ideal inside the original ideal.
No published source is known.
-/

variable {R : Type*} [CommRing R]

private theorem finite_minimalPrimes_of_isJ2_reduced [IsReduced R] (hJ : IsJ2 R) :
    (minimalPrimes R).Finite := by
  classical
  by_contra hinf
  choose f hf hle using fun P : minimalPrimes R =>
    J2Noetherian.exists_isolating_of_isJ2 hJ P.property
  let ι := Set.Infinite.natEmbedding _ hinf
  let P : ℕ → Ideal R := fun n => (ι n : Ideal R)
  have hprime (n : ℕ) : (P n).IsPrime := (ι n).property.1.1
  let a : ℕ → R := fun n => f (ι n)
  have hdistinct {m n : ℕ} (hmn : m ≠ n) : P m ≠ P n :=
    fun h => hmn (ι.injective (Subtype.ext h))
  have hother (m n : ℕ) (hmn : m ≠ n) : a m ∈ P n := by
    by_contra h
    have hsub := hle (ι m) (P n) (hprime n) h
    exact hdistinct hmn (hsub.antisymm ((ι n).property.2 (ι m).property.1 hsub))
  have hortho (m n : ℕ) (hmn : m ≠ n) : a m * a n = 0 := by
    apply IsReduced.eq_zero _ ((mem_nilradical).mp ?_)
    change a m * a n ∈ (⊥ : Ideal R).radical
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    by_cases ha : a m ∈ Q
    · exact Q.mul_mem_right _ ha
    have hsub := hle (ι m) Q hQ.1.1 ha
    have heq : P m = Q := hsub.antisymm (hQ.2 (ι m).property.1 hsub)
    exact Q.mul_mem_left _ (heq ▸ hother n m hmn.symm)
  exact J2Noetherian.not_isJ2_of_orthogonal a hortho P (fun n => hf (ι n)) hother hJ

private theorem finite_minimalPrimes_of_isJ2 (hJ : IsJ2 R) (I : Ideal R) :
    I.minimalPrimes.Finite := by
  let A := R ⧸ I.radical
  let q : R →+* A := Ideal.Quotient.mk _
  have : IsReduced A := (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical I)
  have h := finite_minimalPrimes_of_isJ2_reduced (hJ.of_finiteType (A := A) inferInstance)
  have heq := Ideal.comap_minimalPrimes_eq_of_surjective (f := q)
    Ideal.Quotient.mk_surjective (⊥ : Ideal A)
  have hcomap : (⊥ : Ideal A).comap q = I.radical := Ideal.mk_ker
  rw [hcomap, Ideal.radical_minimalPrimes] at heq
  rw [heq]
  exact h.image _

private theorem prime_acc (hJ : IsJ2 R) :
    WellFounded (fun P Q : {I : Ideal R // I.IsPrime} => Q.val < P.val) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨chain, hchain⟩
  let J : ℕ → Ideal R := fun n => (chain n).val
  have hstrict : StrictMono J := strictMono_nat_of_lt_succ hchain
  let I := ⨆ n, J n
  have hmem (x : R) : x ∈ I ↔ ∃ n, x ∈ J n :=
    Submodule.mem_iSup_of_directed _ hstrict.monotone.directed_le
  have hprime (n : ℕ) : (J n).IsPrime := (chain n).property
  have : I.IsPrime := by
    refine ⟨fun ht => ?_, fun hab => ?_⟩
    · obtain ⟨n, hn⟩ := (hmem 1).mp (ht ▸ Submodule.mem_top)
      exact (hprime n).ne_top ((Ideal.eq_top_iff_one _).mpr hn)
    · obtain ⟨n, hn⟩ := (hmem _).mp hab
      exact ((hprime n).mem_or_mem hn).imp (fun h => le_iSup J n h) (fun h => le_iSup J n h)
  let L := Localization.AtPrime I
  let l := algebraMap R L
  let m := IsLocalRing.maximalIdeal L
  have hm : I.map l = m := IsLocalization.AtPrime.map_eq_maximalIdeal I L
  let K : ℕ → Ideal L := fun n => (J n).map l
  have hKmono : Monotone K := fun _ _ hab => Ideal.map_mono (hstrict.monotone hab)
  have hKm (n : ℕ) : K n ≤ m := hm ▸ Ideal.map_mono (le_iSup J n)
  have hcov (x : L) (hx : x ∈ m) : ∃ n, x ∈ K n := by
    have heq : (⨆ n, K n) = m := by rw [← hm, Ideal.map_iSup]
    exact (Submodule.mem_iSup_of_directed _ hKmono.directed_le).mp (heq ▸ hx)
  have hne (n : ℕ) : K n ≠ m := by
    intro hn
    have hcomap : (K n).comap l = J n :=
      IsLocalization.under_map_of_isPrime_disjoint I.primeCompl L (hprime n)
        (Set.disjoint_left.mpr fun _ hx hy => hx (le_iSup J n hy))
    have heq := congrArg (Ideal.comap l) hn
    rw [hcomap, show m.comap l = I from IsLocalization.AtPrime.under_maximalIdeal L I] at heq
    exact (hstrict (Nat.lt_succ_self n)).not_ge (heq ▸ le_iSup J (n + 1))
  let : Field (L ⧸ m) := Ideal.Quotient.field m
  exact NotJ2.not_isJ2_of_chain_ne m K hKmono hKm hcov hne
    (hJ.of_isLocalization I.primeCompl L)

/-- Every ascending chain of radical ideals in a J-2 ring stabilizes. -/
theorem IsJ2.radical_chain_stabilizes (hJ : IsJ2 R) (J : ℕ → Ideal R)
    (hmono : Monotone J) (hrad : ∀ n, (J n).IsRadical) :
    ∃ n, J n = ⨆ k, J k := by
  classical
  let I := ⨆ n, J n
  have hmem (x : R) : x ∈ I ↔ ∃ n, x ∈ J n :=
    Submodule.mem_iSup_of_directed _ hmono.directed_le
  have hstep (P : {K : Ideal R // K.IsPrime}) :
      ∃ n, ∀ Q : Ideal R, Q.IsPrime → P.val ≤ Q → J n ≤ Q → I ≤ Q := by
    induction P using (prime_acc hJ).induction with
    | h P ih =>
      by_cases hPI : I ≤ P.val
      · exact ⟨0, fun Q _ hPQ _ => hPI.trans hPQ⟩
      obtain ⟨x, hxI, hxP⟩ := Set.not_subset.mp hPI
      obtain ⟨k, hxk⟩ := (hmem x).mp hxI
      let B := P.val ⊔ J k
      have : Finite B.minimalPrimes := finite_minimalPrimes_of_isJ2 hJ B
      let := Fintype.ofFinite B.minimalPrimes
      have hlt (Q : B.minimalPrimes) : P.val < Q.val :=
        lt_of_le_of_ne (le_sup_left.trans Q.property.1.2)
          (fun heq => hxP (heq ▸ le_sup_right.trans Q.property.1.2 <| hxk))
      choose index hindex using fun Q : B.minimalPrimes =>
        ih ⟨Q, Q.property.1.1⟩ (hlt Q)
      let n := k ⊔ Finset.univ.sup index
      refine ⟨n, fun Q hQ hPQ hJQ => ?_⟩
      let := hQ
      obtain ⟨A, hA, hAQ⟩ := Ideal.exists_minimalPrimes_le
        (show B ≤ Q from sup_le hPQ ((hmono le_sup_left).trans hJQ))
      let A' : B.minimalPrimes := ⟨A, hA⟩
      exact hindex A' Q hQ hAQ
        ((hmono ((Finset.le_sup (Finset.mem_univ A')).trans le_sup_right)).trans hJQ)
  have : Finite ((⊥ : Ideal R).minimalPrimes) := finite_minimalPrimes_of_isJ2 hJ _
  let := Fintype.ofFinite ((⊥ : Ideal R).minimalPrimes)
  choose index hindex using fun P : (⊥ : Ideal R).minimalPrimes =>
    hstep ⟨P, P.property.1.1⟩
  let n := Finset.univ.sup index
  refine ⟨n, le_antisymm (le_iSup J n) ?_⟩
  intro x hx
  rw [← (hrad n).radical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
  intro Q hQ
  have : Q.IsPrime := hQ.1.1
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ Q)
  let P' : (⊥ : Ideal R).minimalPrimes := ⟨P, hP⟩
  exact hindex P' Q hQ.1.1 hPQ
    ((hmono (Finset.le_sup (Finset.mem_univ P'))).trans hQ.1.2) hx

/-- The nilradical of a J-2 ring annihilates some nonzero element in each nonzero ideal. -/
theorem IsJ2.exists_mem_nonzero_annihilated_by_nilradical (hJ : IsJ2 R)
    (K : Ideal R) (hK : K ≠ ⊥) :
    ∃ y ∈ K, y ≠ 0 ∧ ∀ r ∈ nilradical R, r * y = 0 := by
  classical
  by_contra! h
  let S := {y : K | (y : R) ≠ 0}
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  choose r hr hrne using fun y : S => h y.val y.val.property y.property
  let step (y : S) : S := ⟨⟨r y * y, K.mul_mem_left _ y.val.property⟩, hrne y⟩
  let p (n : ℕ) : S := step^[n] ⟨⟨y, hy⟩, hy0⟩
  let f : ℕ → R := fun n => r (p n)
  have hstep (n : ℕ) : ((p (n + 1)).val : R) = f n * (p n).val := by
    change ((step^[n + 1] _).val : R) = _
    rw [Function.iterate_succ_apply']
  have hp (n : ℕ) : ((p (n + 1)).val : R) =
      (List.ofFn (fun i : Fin (n + 1) => f i)).prod * y := by
    induction n with
    | zero =>
      rw [hstep]
      simp [p]
    | succ n ih =>
      rw [hstep, ih]
      conv_rhs => rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.val_castSucc, Fin.val_last]
      ac_rfl
  obtain ⟨n, hn⟩ := hJ.exists_prod_eq_zero_of_isNilpotent f fun n => (mem_nilradical).mp (hr _)
  exact (p (n + 1)).property (by rw [hp, hn, zero_mul])

private abbrev cyclicAnn (x : R) : Ideal R := (Submodule.span R {x}).annihilator

private theorem mem_cyclicAnn (x r : R) : r ∈ cyclicAnn x ↔ r * x = 0 :=
  Submodule.mem_annihilator_span_singleton _ _

private theorem exists_maximal_radical_annihilator
    (hACC : ∀ J : ℕ → Ideal R, Monotone J → (∀ n, (J n).IsRadical) →
      ∃ n, J n = ⨆ k, J k)
    (K : Ideal R) (hK : K ≠ ⊥) :
    ∃ x ∈ K, x ≠ 0 ∧ ∀ y ∈ K, y ≠ 0 →
      (cyclicAnn x).radical ≤ (cyclicAnn y).radical →
      (cyclicAnn y).radical ≤ (cyclicAnn x).radical := by
  classical
  by_contra! h
  let S := {x : K | (x : R) ≠ 0}
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  choose y hy hy0 hle hnle using fun x : S => h x.val x.val.property x.property
  let step (x : S) : S := ⟨⟨y x, hy x⟩, hy0 x⟩
  let p (n : ℕ) : S := step^[n] ⟨⟨x, hx⟩, hx0⟩
  let J (n : ℕ) : Ideal R := (cyclicAnn ((p n).val : R)).radical
  have hs (n : ℕ) : J n < J (n + 1) := by
    have heq : p (n + 1) = step (p n) := Function.iterate_succ_apply' _ _ _
    change (cyclicAnn ((p n).val : R)).radical < (cyclicAnn ((p (n + 1)).val : R)).radical
    rw [heq]
    exact lt_of_le_not_ge (hle _) (hnle _)
  obtain ⟨n, hn⟩ := hACC J (monotone_nat_of_le_succ (fun n => (hs n).le))
    (fun _ => Ideal.radical_isRadical _)
  exact (hs n).not_ge (hn ▸ le_iSup J (n + 1))

/-- A criterion for essential socle using only ACC on radical ideals, an annihilator
condition on cyclic quotients, and surjectivity of injective scalar multiplications
on principal ideals. -/
theorem isEssential_socle_of_cyclic_regenerates
    (hACC : ∀ J : ℕ → Ideal R, Monotone J → (∀ n, (J n).IsRadical) →
      ∃ n, J n = ⨆ k, J k)
    (hquot : ∀ x : R, x ≠ 0 →
      ∃ w : R ⧸ (Submodule.span R {x}).annihilator, w ≠ 0 ∧
        ∀ r ∈ nilradical (R ⧸ (Submodule.span R {x}).annihilator), r * w = 0)
    (hreg : ∀ x r : R, (∀ z : R, z * (r * x) = 0 → z * x = 0) →
      ∃ c : R, x = (r * x) * c) : IsEssential (Ring.socle R) := by
  intro K hK
  let H : Ideal R := K
  obtain ⟨x, hx, hx0, hmax⟩ := exists_maximal_radical_annihilator hACC H hK
  let I := cyclicAnn x
  let A := R ⧸ I
  let q : R →+* A := Ideal.Quotient.mk I
  have hq (r : R) : q r = 0 ↔ r * x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.trans (mem_cyclicAnn x r)
  have hnil (r : R) (hnu : ¬ IsUnit (q r)) : IsNilpotent (q r) := by
    by_contra hnot
    have hinj (z : R) (hz : z * (r * x) = 0) : z * x = 0 := by
      by_contra hzx
      have hle : I ≤ cyclicAnn (z * x) := by
        intro t ht
        rw [mem_cyclicAnn, mul_left_comm, (mem_cyclicAnn x t).mp ht, mul_zero]
      have hr : r ∈ (cyclicAnn (z * x)).radical :=
        Ideal.le_radical ((mem_cyclicAnn _ _).mpr (by rwa [mul_left_comm]))
      have hr' := hmax (z * x) (H.mul_mem_left _ hx) hzx (Ideal.radical_mono hle) hr
      obtain ⟨n, hn⟩ := hr'
      exact hnot ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩
    obtain ⟨c, hc⟩ := hreg x r hinj
    apply hnu
    refine isUnit_iff_exists_inv.mpr ⟨q c, ?_⟩
    have hh : q (r * c - 1) = 0 := (hq _).mpr (by
      rw [sub_mul, one_mul, sub_eq_zero]
      calc
        r * c * x = (r * x) * c := by ac_rfl
        _ = x := hc.symm)
    simpa only [map_sub, map_mul, map_one, sub_eq_zero] using hh
  obtain ⟨w, hw, hkill⟩ := hquot x hx0
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) w
  have hs : s * x ≠ 0 := fun h => hw ((hq s).mpr h)
  have hatom : IsAtom (Ideal.span {s * x}) := by
    refine isAtom_span_singleton_of_regenerates hs ?_
    intro v hv hv0
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    have hu : IsUnit (q r) := by
      by_contra hnu
      have hh := hkill (q r) ((mem_nilradical).mpr (hnil r hnu))
      exact hv0 (by rw [← mul_assoc]; exact (hq _).mp ((map_mul q _ _).trans hh))
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) c
    refine Ideal.mem_span_singleton'.mpr ⟨t, ?_⟩
    have hz : (r * t - 1) * x = 0 :=
      (hq _).mp (by rw [map_sub, map_mul, map_one, show q r * q t = 1 from hc, sub_self])
    have heq : r * t * x = x := by rwa [sub_mul, one_mul, sub_eq_zero] at hz
    change t * (r * (s * x)) = s * x
    calc
      t * (r * (s * x)) = s * (r * t * x) := by ac_rfl
      _ = s * x := by rw [heq]
  intro heq
  have hle : Ideal.span {s * x} ≤ Ring.socle R := by
    rw [socle_eq_sSup_atoms]
    exact le_sSup hatom
  have hm : s * x ∈ Ring.socle R ⊓ K :=
    ⟨hle (Ideal.mem_span_singleton_self _), H.mul_mem_left _ hx⟩
  exact hs ((Submodule.mem_bot R).mp (heq ▸ hm))

/-- For J-2 rings an injective multiplication on a principal ideal need only regenerate its
generator. Principal injectivity gives this by the annihilator criterion, which applies to
arbitrary pairs of elements rather than just a generator and its multiple. -/
theorem IsJ2.isEssential_socle_of_cyclic_regenerates (hJ : IsJ2 R)
    (hreg : ∀ x r : R, (∀ z : R, z * (r * x) = 0 → z * x = 0) →
      ∃ c : R, x = (r * x) * c) : IsEssential (Ring.socle R) := by
  refine DartLean.isEssential_socle_of_cyclic_regenerates hJ.radical_chain_stabilizes ?_ hreg
  intro x hx
  let I := cyclicAnn x
  let A := R ⧸ I
  have hJ' : IsJ2 A := hJ.of_finiteType inferInstance
  have hA : (⊤ : Ideal A) ≠ ⊥ := by
    intro heq
    have h1 : Ideal.Quotient.mk I 1 = 0 :=
      (Submodule.mem_bot A).mp (heq ▸ Submodule.mem_top)
    exact hx (by simpa using (mem_cyclicAnn x 1).mp (Ideal.Quotient.eq_zero_iff_mem.mp h1))
  obtain ⟨w, _, hw, hkill⟩ := hJ'.exists_mem_nonzero_annihilated_by_nilradical ⊤ hA
  exact ⟨w, hw, hkill⟩

@[dart_ring_theorem]
theorem T_101475 {S : Type*} [Ring S] :
    P_134 S ∧ P_95.left S → P_101.right S := by
  rintro ⟨⟨hcomm, hJ⟩, hpi⟩
  have : IsMulCommutative S := hcomm
  let : CommRing S := IsMulCommutative.instCommRing
  have h : P_101.left S :=
    hJ.isEssential_socle_of_cyclic_regenerates fun x r hz => (P_95_iff S).mp hpi _ _ hz
  exact P_101_transfer (RingEquiv.toOpposite S) h

end DartLean
