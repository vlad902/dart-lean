module

public import DartLean.Slop.RingTheorems.T_102288.PrimeFibers
public import DartLean.Slop.RingTheorems.T_102287

/-! # Maximal left ideals of finite depth

The steps of the `T_102288` argument that take place at maximal left ideals of finite depth.

* *Joint detection* (`eq_zero_of_mem_all_finiteDepth`). At a maximal left ideal of infinite
  depth, the Jacobson radical is contained in the saturation of its square. An element killed
  locally at all finite-depth maximal ideals therefore has an image of the radical equal to its
  radical multiple. Nakayama's lemma for a left T-nilpotent ideal makes that image zero.
* *Avoiding a fiber* (`exists_finiteDepth_outside_fiber`). Successive multiplication by nilpotent
  ideal hulls preserves a nonzero left multiple while imposing finitely many annihilation
  conditions.
* *Inserting radical squares* (`exists_insert_square_of_finiteDepth`). Multiplication on the
  right by an element of the radical saturation raises the saturated radical filtration. At
  finite depth a sufficiently large power therefore kills a radical element modulo the zero
  saturation. A suitable complement to this power belongs to the left colon of the radical
  square.
-/

@[expose] public section

namespace DartLean.DistributiveTNilpotent

open DistributiveArmendariz DistributiveSemiNoetherian

variable {R : Type*} [Ring R]

/-! ## Joint detection -/

/-- If every nonzero radical element has a nonzero left radical multiple, the
saturations at finite-depth maximal left ideals jointly detect radical elements. -/
theorem eq_zero_of_mem_all_finiteDepth (hd : P_104.left R) (hT : P_97.left R)
    (hfaith : ∀ x ∈ Ring.jacobson R, x ≠ 0 →
      ∃ j ∈ Ring.jacobson R, j * x ≠ 0)
    {z : R} (hz : z ∈ Ring.jacobson R)
    (hkill : ∀ M : MaxLeft R, FiniteDepth hd M → z ∈ zeroSat hd M) :
    z = 0 := by
  let J := Ring.jacobson R
  let f := LinearMap.mulRight R z
  let L : Ideal R := Submodule.map f J
  have ht := isLeftTNilpotent_iff_old.mpr hT
  have hnil (a : R) (ha : a ∈ J) : IsNilpotent a :=
    TauCeti.IsLeftTNilpotent.isNilpotent ht ha
  have hle : L ≤ Submodule.map f (J ^ 2) := by
    refine le_of_forall_saturate hd fun M hM _ hx => ?_
    obtain ⟨j, hj, rfl⟩ := Submodule.mem_map.mp hx
    by_cases hsq : J ≤ saturate (satData hd hM) (J ^ 2)
    · obtain ⟨s, hs, hsj⟩ := hsq hj
      exact ⟨s, hs, Submodule.mem_map.mpr ⟨s * j, hsj, mul_assoc s j z⟩⟩
    · have hdepth : FiniteDepth hd ⟨M, hM⟩ :=
        exists_pow_le_saturate_bot_of_not_le_square hd hnil hM hsq
      have hzero : j * z ∈ zeroSat hd ⟨M, hM⟩ :=
        Ideal.mul_mem_left _ j (hkill ⟨M, hM⟩ hdepth)
      obtain ⟨s, hs, hsz⟩ := mem_zeroSat.mp hzero
      exact ⟨s, hs, hsz.symm ▸ Submodule.zero_mem _⟩
  have hs : L ≤ J * L := by
    change L ≤ J • Submodule.map f J
    rw [← Submodule.map_smul'', Ideal.smul_eq_mul]
    have hsq : J ^ 2 = J * J := by
      change J ^ (1 + 1) = J * J
      rw [Submodule.pow_succ, Submodule.pow_one]
    rwa [hsq] at hle
  have hL : L = ⊥ := eq_bot_of_le_mul_left ht hs
  by_contra hn
  obtain ⟨j, hj, hjz⟩ := hfaith z hz hn
  have hmem : j * z ∈ L := Submodule.mem_map.mpr ⟨j, hj, rfl⟩
  rw [hL, Submodule.mem_bot] at hmem
  exact hjz hmem

/-! ## Avoiding a maximal-ideal fiber -/

private theorem exists_leftMultiple_annihilated_of_pow {H : Ideal R} [H.IsTwoSided]
    (n : ℕ) {z : R} (hz : z ≠ 0) (hpow : ∀ a ∈ H ^ n, a * z = 0) :
    ∃ r : R, r * z ≠ 0 ∧ ∀ a ∈ H, a * (r * z) = 0 := by
  induction n generalizing z with
  | zero =>
    have hone : (1 : R) ∈ H ^ 0 := by
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    exact (hz (by simpa only [one_mul] using hpow 1 hone)).elim
  | succ n ih =>
    by_cases h : ∀ a ∈ H, a * z = 0
    · exact ⟨1, by simpa using hz, by simpa using h⟩
    · push Not at h
      obtain ⟨a, ha, haz⟩ := h
      have hnext (b : R) (hb : b ∈ H ^ n) : b * (a * z) = 0 := by
        rw [← mul_assoc]
        apply hpow
        rw [Submodule.pow_succ]
        exact Ideal.mul_mem_mul hb ha
      obtain ⟨r, hr, hkill⟩ := ih haz hnext
      exact ⟨r * a, by simpa only [mul_assoc] using hr, by simpa only [mul_assoc] using hkill⟩

private theorem exists_leftMultiple_annihilated {H : Ideal R} [H.IsTwoSided]
    (hH : IsNilpotent H) {z : R} (hz : z ≠ 0) :
    ∃ r : R, r * z ≠ 0 ∧ ∀ a ∈ H, a * (r * z) = 0 := by
  obtain ⟨n, hn⟩ := hH
  apply exists_leftMultiple_annihilated_of_pow n hz
  intro a ha
  rw [hn, Ideal.zero_eq_bot, Submodule.mem_bot] at ha
  rw [ha, zero_mul]

private theorem exists_leftMultiple_annihilated_finset (hd : P_104.left R)
    (hnil : ∀ a ∈ Ring.jacobson R, IsNilpotent a)
    (S : Finset R) (hS : ∀ a ∈ S, a ∈ Ring.jacobson R) {z : R} (hz : z ≠ 0) :
    ∃ r : R, r * z ≠ 0 ∧ ∀ t ∈ S, ∀ b ∈ Ideal.span {t} * (⊤ : Ideal R),
      b * (r * z) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simpa using hz, by simp⟩
  | @insert t S _ ih =>
    obtain ⟨r, hr, hkill⟩ := ih (fun a ha => hS a (Finset.mem_insert_of_mem ha))
    have ht := hS t (Finset.mem_insert_self t S)
    obtain ⟨r', hr', hkill'⟩ :=
      exists_leftMultiple_annihilated (isNilpotent_span_mul_top hd hnil ht) hr
    refine ⟨r' * r, by simpa only [mul_assoc] using hr', ?_⟩
    intro a ha b hb
    rw [mul_assoc]
    rcases Finset.mem_insert.mp ha with rfl | haS
    · exact hkill' b hb
    · rw [← mul_assoc]
      exact hkill a haS _ ((Ideal.span {a} * (⊤ : Ideal R)).mul_mem_right r' hb)

/-- Some finite-depth maximal left ideal supports a nonzero radical element
and has a radical saturation distinct from those above the prescribed hull. -/
theorem exists_finiteDepth_outside_fiber
    (hd : P_104.left R) (hT : P_97.left R) (B : NormalizedBadSequence R hd)
    {C : Ideal R}
    (hout : ¬ ∃ N : MaxLeft R, C ≤ N.val ∧
      radicalSat hd B.detectingMax = radicalSat hd N)
    {z : R} (hz : z ∈ Ring.jacobson R) (hz0 : z ≠ 0) :
    ∃ N : MaxLeft R, FiniteDepth hd N ∧ z ∉ zeroSat hd N ∧
      ¬ ∃ K : MaxLeft R, C ≤ K.val ∧ radicalSat hd N = radicalSat hd K := by
  classical
  by_contra! hfailure
  let J := Ring.jacobson R
  obtain ⟨t, ht, htC⟩ := exists_separator_of_not_in_fiber hd hT hout
  let M := B.detectingMax
  have htM : t ∉ M.val := by
    intro ht'
    have hsub : 1 - t ∈ M.val := radicalSat_le_maxLeft hd M ht
    have hone : (1 : R) ∈ M.val := by
      simpa only [sub_add_cancel] using M.val.add_mem hsub ht'
    exact M.property.ne_top (M.val.eq_top_iff_one.mpr hone)
  let D := fiberHullIdeal hd C
  have hcover (N : MaxLeft R) (hDN : D ≤ N.val) :
      ∃ s : {s : R // s * t ∈ J}, s.val ∉ N.val := by
    obtain ⟨K, hCK, hNK⟩ := (fiberHullIdeal_le_iff hd hT C N).mp hDN
    have htN : t ∈ radicalSat hd N := hNK.symm ▸ htC K hCK
    obtain ⟨s, hs, hst⟩ := mem_radicalSat.mp htN
    exact ⟨⟨s, hst⟩, hs⟩
  obtain ⟨F, hF⟩ := exists_finset_cover_maximal D Subtype.val hcover
  let S := F.image fun s => s.val * t
  have hS (a : R) (ha : a ∈ S) : a ∈ J := by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
    exact s.property
  have hnil (a : R) (ha : a ∈ J) : IsNilpotent a :=
    TauCeti.IsLeftTNilpotent.isNilpotent (isLeftTNilpotent_iff_old.mpr hT) ha
  obtain ⟨r, hr, hkill⟩ := exists_leftMultiple_annihilated_finset hd hnil S hS hz0
  have hrJ : r * z ∈ J := J.mul_mem_left r hz
  have hkillN (N : MaxLeft R) (hdepth : FiniteDepth hd N) :
      t * (r * z) ∈ zeroSat hd N := by
    by_cases hDN : D ≤ N.val
    · obtain ⟨s, hsF, hsN⟩ := hF N hDN
      have hsS : s.val * t ∈ S := Finset.mem_image_of_mem _ hsF
      have hspan : s.val * t ∈ Ideal.span {s.val * t} := Ideal.subset_span (by simp)
      have hhull : s.val * t ∈ Ideal.span {s.val * t} * (⊤ : Ideal R) := by
        simpa only [mul_one] using Ideal.mul_mem_mul hspan
          (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R))
      exact mem_zeroSat.mpr ⟨s.val, hsN, by rw [← mul_assoc, hkill _ hsS _ hhull]⟩
    · have hzN : z ∈ zeroSat hd N := by
        by_contra hn
        exact hDN ((fiberHullIdeal_le_iff hd hT C N).mpr (hfailure N hdepth hn))
      exact (zeroSat hd N).mul_mem_left t ((zeroSat hd N).mul_mem_left r hzN)
  have heq : t * (r * z) = 0 :=
    eq_zero_of_mem_all_finiteDepth hd hT B.exists_radical_mul_ne_zero
      (J.mul_mem_left t hrJ) hkillN
  exact hr (B.eq_zero_of_mem_zeroSat _ hrJ (mem_zeroSat.mpr ⟨t, htM, heq⟩))

/-! ## Inserting radical squares -/

section Insertion

local notation "J" => Ring.jacobson R

/-- Left multipliers taking an element into the square of the Jacobson radical. -/
def squareColon (a : R) : Ideal R :=
  Submodule.comap (LinearMap.mulRight R a) (J ^ 2)

theorem finiteDepth_of_squareColon_le (hd : P_104.left R) (hT : P_97.left R)
    {a : R} (ha : a ∈ J) (N : MaxLeft R)
    (hCN : squareColon a ≤ N.val) : FiniteDepth hd N := by
  refine exists_pow_le_saturate_bot_of_not_le_square hd ?_ N.property ?_
  · intro x hx
    obtain ⟨n, hn⟩ := hT (fun _ => x) (fun _ => hx)
    exact ⟨n + 1, by simpa only [List.ofFn_const, List.prod_replicate] using hn⟩
  · intro hle
    obtain ⟨s, hs, hsa⟩ := hle ha
    exact hs (hCN (show s ∈ squareColon a from hsa))

private theorem not_mem_zeroSat_of_detecting_fiber (hd : P_104.left R)
    (B : NormalizedBadSequence R hd) (N : MaxLeft R)
    (hprime : (radicalSat hd B.detectingMax).IsPrime)
    (hQ : radicalSat hd N = radicalSat hd B.detectingMax)
    {x : R} (hx : x ∈ J) (hx0 : x ≠ 0) : x ∉ zeroSat hd N := by
  let M := B.detectingMax
  let h := satData hd M.property
  intro hzero
  obtain ⟨r, hrN, hrx⟩ := mem_zeroSat.mp hzero
  have hrQ : r ∉ radicalSat hd M := fun hr => hrN (radicalSat_le_maxLeft hd N (hQ.symm ▸ hr))
  obtain ⟨j, hj, hjx⟩ := B.exists_radical_mul_ne_zero x hx hx0
  obtain ⟨v, hvr, hvj⟩ := exists_mul_mem_span_of_distrib hd j r
  have hvQ : v ∈ radicalSat hd M := (hprime.mem_or_mem
    ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (jacobson_le_radicalSat hd M hj))) hvr)).resolve_right hrQ
  have h1v : 1 - v ∉ M.val := fun hmem => h.one (by simpa using M.val.add_mem hmem (radicalSat_le_maxLeft hd M hvQ))
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hvj
  apply hjx
  apply B.eq_zero_of_mem_zeroSat (j * x) ((Ring.jacobson R).mul_mem_left j hx)
  refine mem_zeroSat.mpr ⟨1 - v, h1v, ?_⟩
  rw [← mul_assoc, ← hb, mul_assoc, hrx, mul_zero]

/-- All maximal left ideals in the detecting fiber detect every nonzero reverse prefix. -/
theorem no_finiteDepth_in_detecting_fiber (hd : P_104.left R) (hT : P_97.left R)
    (B : NormalizedBadSequence R hd) (N : MaxLeft R)
    (hQ : radicalSat hd N = radicalSat hd B.detectingMax) : ¬ FiniteDepth hd N := by
  rintro ⟨d, hd'⟩
  have hprefix := reversePrefix_mem_pow B.mem_radical d
  have hx : reversePrefix B.seq d ∈ J := by
    have h := Ideal.pow_le_pow_right (I := J) (show 1 ≤ d + 1 by omega) hprefix
    simpa only [Submodule.pow_one] using h
  exact not_mem_zeroSat_of_detecting_fiber hd B N (radicalSat_isPrime hd hT B.detectingMax) hQ hx
    (B.prefix_ne_zero d)
    (hd' (Ideal.pow_le_pow_right (Nat.le_succ d) hprefix))

private theorem jacobson_le_saturate_mul_span (hd : P_104.left R) (N : MaxLeft R)
    {u : R} (hu : u ∉ N.val) :
    J ≤ saturate (satData hd N.property) (J * Ideal.span {u}) := by
  let h := satData hd N.property
  intro j hj
  obtain ⟨t, b, ht, he⟩ := h.ore j u hu
  have hbu : b * u ∈ J := he ▸ (Ring.jacobson R).mul_mem_left t hj
  refine ⟨u * t, h.mul hu ht, ?_⟩
  rw [mul_assoc, he, ← mul_assoc]
  exact Ideal.mul_mem_mul (jacobson_mul_rev hd hbu) (Ideal.mem_span_singleton_self u)

private theorem jacobson_pow_le_saturate_mul_span (hd : P_104.left R) (N : MaxLeft R)
    {u : R} (hu : u ∉ N.val) (n : ℕ) :
    J ^ (n + 1) ≤ saturate (satData hd N.property) (J ^ (n + 1) * Ideal.span {u}) := by
  induction n with
  | zero => simpa only [Nat.zero_add, Submodule.pow_one] using
      jacobson_le_saturate_mul_span hd N hu
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ (n := n + 1), mul_assoc]
    exact mul_le_saturate_of_right (satData hd N.property)
      (cross_of_reversible (satData hd N.property) (fun hab => jacobson_mul_rev hd hab)) ih

private theorem mul_mem_saturate_jacobson_pow_succ (hd : P_104.left R) (N : MaxLeft R)
    {w p : R} (hp : p ∈ radicalSat hd N) (n : ℕ)
    (hw : w ∈ saturate (satData hd N.property) (J ^ (n + 1))) :
    w * p ∈ saturate (satData hd N.property) (J ^ (n + 1 + 1)) := by
  let h := satData hd N.property
  obtain ⟨u, hu, hup⟩ := mem_radicalSat.mp hp
  have hw' := le_of_saturate_le h (jacobson_pow_le_saturate_mul_span hd N hu n) hw
  obtain ⟨s, hs, hsw⟩ := hw'
  refine ⟨s, hs, ?_⟩
  rw [← mul_assoc]
  have hle : J ^ (n + 1) * Ideal.span {u} ≤
      Submodule.comap (LinearMap.mulRight R p) (J ^ (n + 1 + 1)) := by
    refine Ideal.mul_le.mpr fun x hx y hy => ?_
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    change x * (r * u) * p ∈ J ^ (n + 1 + 1)
    rw [← mul_assoc x r u, mul_assoc (x * r), Submodule.pow_succ]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_right r _ hx) hup
  exact hle hsw

private theorem mul_pow_mem_zeroSat (hd : P_104.left R) (N : MaxLeft R)
    {w p : R} (hw : w ∈ J) (hp : p ∈ radicalSat hd N)
    {d : ℕ} (hdepth : J ^ d ≤ zeroSat hd N) : w * p ^ d ∈ zeroSat hd N := by
  let h := satData hd N.property
  have hmem (n : ℕ) : w * p ^ n ∈ saturate h (J ^ (n + 1)) := by
    induction n with
    | zero => simpa only [pow_zero, mul_one, Nat.zero_add, Submodule.pow_one] using
        (le_saturate h J hw)
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact mul_mem_saturate_jacobson_pow_succ hd N hp n ih
  have hle : J ^ (d + 1) ≤ saturate h (⊥ : Ideal R) :=
    fun _ hx => hdepth (Ideal.pow_le_pow_right (Nat.le_succ d) hx)
  exact le_of_saturate_le h hle (hmem d)

/-- At finite depth one can insert a multiplier from the square colon without killing the
product modulo the zero saturation, provided the colon and radical saturation are comaximal. -/
theorem exists_insert_square_of_finiteDepth (hd : P_104.left R)
    (N : MaxLeft R) (hN : FiniteDepth hd N)
    {a w : R} (hw : w ∈ J) (hwalive : w * a ∉ zeroSat hd N)
    (hcomax : squareColon a ⊔ radicalSat hd N = ⊤) :
    ∃ s ∈ squareColon a, w * (s * a) ∉ zeroSat hd N := by
  obtain ⟨d, hd'⟩ := hN
  obtain ⟨s, hs, p, hp, hsum⟩ := Submodule.mem_sup.mp
    (hcomax ▸ Submodule.mem_top : (1 : R) ∈ squareColon a ⊔ radicalSat hd N)
  have hc : 1 - p ∈ squareColon a := by rw [← hsum, add_sub_cancel_right]; exact hs
  have hpow (n : ℕ) : 1 - p ^ n ∈ squareColon a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 1 - p ^ (n + 1) = (1 - p) + p * (1 - p ^ n) by
        rw [pow_succ']; noncomm_ring]
      exact (squareColon a).add_mem hc ((squareColon a).mul_mem_left p ih)
  refine ⟨1 - p ^ d, hpow d, fun hkill => hwalive ?_⟩
  have hzero := (zeroSat hd N).mul_mem_right a (mul_pow_mem_zeroSat hd N hw hp hd')
  have hadd := (zeroSat hd N).add_mem hkill hzero
  rwa [show w * ((1 - p ^ d) * a) + w * p ^ d * a = w * a by noncomm_ring] at hadd

end Insertion

end DartLean.DistributiveTNilpotent
