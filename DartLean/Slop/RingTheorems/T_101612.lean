module

public import DartLean.Slop.RingTheorems.T_101612.Saturation
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.NCAdicCompletion.Op
public import DartLean.Slop.Radicals.NITwoPrimal

@[expose] public section

/-! # T_101612 — Left distributive, right semi-Noetherian, right quasi-duo rings are 2-primal

Write C for the completely prime intersection and I for the least ideal with symmetric
quotient. Stephenson’s criterion compares principal left ideals after saturation. At a maximal
ideal equal to the saturation of C, either its square equals itself or its first stable
power agrees with I after saturation. These comparisons show IC is divisible by every
maximal left ideal on the right. Right semi-Noetherianity and right quasi-duoness give
IC = 0, so I is square zero. The symmetric quotient then identifies C with the
nilpotents, and every prime contains C.

Related results appear in Tuganbaev's work on distributive rings with semi-Noetherianity on
the distributive side; no published source for this exact rule is known.
-/

/-! ## The symmetry kernel annihilates the completely prime intersection -/

universe u


namespace DartLean.DistributiveSemiNoetherian

open DistributiveArmendariz MulOpposite

variable {R : Type u} [Ring R]

/-- At a maximal ideal that is not minimal completely prime, saturation makes the
completely prime intersection divisible by the maximal ideal. -/
theorem cpIntersection_le_saturate_mul (hd : P_104.left R) {M : Ideal R} (hM : M.IsMaximal)
    (hlt : saturate (satData hd hM) (cpIntersection R) ≠ M) :
    cpIntersection R ≤ saturate (satData hd hM) (cpIntersection R * M) := by
  let h := satData hd hM
  let P := saturate h (cpIntersection R)
  have hPM := saturate_le_maximal h (cpIntersection_le_maximal h hM)
  obtain ⟨t, htm, htP⟩ := IsConcreteLE.not_le_iff_exists.mp (fun h => hlt (le_antisymm hPM h))
  have hp := isPrime_saturate_cpIntersection h hM
  have ht2 : t * t ∉ P := fun ht => (hp.mem_or_mem ht).elim htP htP
  intro x hx
  obtain ⟨u, w, v, hu, hv⟩ := DistributiveHelpers.exists_stephenson hd x (t * t)
  have h1u : 1 - u ∈ M := hPM ((hp.mem_or_mem (hv ▸
    P.mul_mem_left v (le_saturate h _ hx))).resolve_right ht2)
  have huM : u ∉ M := fun hu => h.one (by simpa using M.add_mem h1u hu)
  have hwt : w * t ∈ cpIntersection R := by
    refine mem_cpIntersection.mpr fun Q ht hq => ?_
    have hQ : w * t * t ∈ Q := by
      rw [mul_assoc, ← hu]
      exact Q.mul_mem_left u (mem_cpIntersection.mp hx Q ht hq)
    rcases hq.mem_or_mem hQ with hwt | ht'
    · exact hwt
    · exact Q.mul_mem_left w ht'
  exact ⟨u, huM, by rw [hu, ← mul_assoc]; exact Ideal.mul_mem_mul hwt htm⟩

/-- At a minimal completely prime maximal ideal with nonzero first layer, the first
stable power agrees after saturation with the symmetry kernel. -/
theorem exists_stable_pow (hd : P_104.left R) {M : Ideal R} (hM : M.IsMaximal)
    (heq : saturate (satData hd hM) (cpIntersection R) = M)
    (hne : M ≠ M ^ 2) :
    ∃ e : ℕ, M ^ e = M ^ (e + 1) ∧ symmetryKernel R ≤ M ^ e ∧
      M ^ e ≤ saturate (satData hd hM) (symmetryKernel R) := by
  classical
  let h := satData hd hM
  have : M.IsTwoSided := ⟨fun r hx => h.two _ hx r⟩
  have h2 : M ^ 2 ≤ M := Ideal.pow_le_self (by decide)
  obtain ⟨π, hπ, hπ₂⟩ := IsConcreteLE.not_le_iff_exists.mp
    (fun hle => hne (le_antisymm hle h2))
  have hstab : ∃ e : ℕ, M ^ e = M ^ (e + 1) := by
    by_contra! hstrict
    let J := ⨅ n : ℕ, M ^ n
    have hJ : J.IsTwoSided := ⟨fun r hx => (Submodule.mem_iInf _).mpr fun n =>
      Ideal.mul_mem_right r _ ((Submodule.mem_iInf _).mp hx n)⟩
    have hp : J.IsPrime := isPrime_iInf_pow h hM hπ hπ₂ hstrict
    have hCJ : cpIntersection R ≤ J := fun _ hx => mem_cpIntersection.mp hx J hJ hp
    have hmJ : M ≤ J := by
      intro x hx
      rw [← heq] at hx
      obtain ⟨s, hs, hsx⟩ := hx
      exact (Submodule.mem_iInf _).mpr fun n =>
        left_pow_cancel h hM hs n ((Submodule.mem_iInf _).mp (hCJ hsx) n)
    exact hπ₂ ((Submodule.mem_iInf _).mp (hmJ hπ) 2)
  let e := Nat.find hstab
  have he : M ^ e = M ^ (e + 1) := Nat.find_spec hstab
  have hstrict : ∀ n < e, M ^ n ≠ M ^ (n + 1) := fun _ hn => Nat.find_min hstab hn
  refine ⟨e, he, symmetryKernel_le (fun _ _ _ => swap_of_mem_stable_pow h hM hπ hπ₂ hstrict), ?_⟩
  have hsπ : π ∈ saturate h (cpIntersection R) := by rwa [heq]
  obtain ⟨s, hs, hsπ⟩ := hsπ
  obtain ⟨k, hk⟩ := exists_pow_mem_symmetryKernel hsπ
  have hπk : π ^ k ∈ saturate h (symmetryKernel R) := by
    refine ⟨s ^ k, ?_, collected_pow_mem_symmetryKernel hk⟩
    clear hk
    induction k with
    | zero => simpa using h.one
    | succ k ih => rw [pow_succ]; exact h.mul ih hs
  have hcle : M ^ k ≤ saturate h (symmetryKernel R) := by
    rw [pow_eq_saturate_span h hM hπ hπ₂]
    exact le_of_saturate_le h (Ideal.span_le.mpr (by simpa using hπk))
  rcases le_total k e with hke | hek
  · exact (Ideal.pow_le_pow_right hke).trans hcle
  · exact eq_pow_of_stabilizes he hek ▸ hcle

/-- Local divisibility of the product implies global divisibility. -/
theorem symmetry_mul_cp_le_mul_maximal (hd : P_104.left R) {m : Ideal R} (hm : m.IsMaximal) :
    symmetryKernel R * cpIntersection R ≤ symmetryKernel R * cpIntersection R * m := by
  let I := symmetryKernel R
  let C := cpIntersection R
  apply le_of_forall_saturate hd
  intro M hM
  let h := satData hd hM
  have hI := cross_of_reversible h (D := I) (@symmetryKernel_reversible R _)
  have hC := cross_of_reversible h (D := C) (@reversible_cpIntersection R _)
  by_cases hMm : M = m
  · subst M
    have hCm := cpIntersection_le_maximal h hm
    by_cases hPm : saturate h C = m
    · have hle : m ≤ saturate h C := by rw [hPm]
      by_cases hmidem : m = m ^ 2
      · have hcc : C ≤ saturate h (C * m) := by
          apply hCm.trans
          conv_lhs => rw [hmidem, show (2 : ℕ) = 1 + 1 by rfl, Submodule.pow_succ, Submodule.pow_one]
          exact mul_le_saturate_of_left h hle
        rw [Ideal.mul_assoc]
        exact mul_le_saturate_of_right h hI hcc
      · obtain ⟨e, he, hIe, heI⟩ := exists_stable_pow hd hm hPm hmidem
        have hNe : I * C ≤ m ^ e := by
          rw [he, Submodule.pow_succ]
          exact Ideal.mul_mono hIe hCm
        have h1 := mul_le_saturate_of_left h (D := m) heI
        have h2 := mul_le_saturate_of_left h (D := m)
          (mul_le_saturate_of_right h hI hle)
        have h3 := mul_le_saturate_of_left h (D := m) h1
        rw [← Submodule.pow_succ, ← Submodule.pow_succ,
          eq_pow_of_stabilizes he (show e ≤ e + 1 + 1 by omega)] at h3
        exact hNe.trans (h3.trans (le_of_saturate_le h h2))
    · rw [Ideal.mul_assoc]
      exact mul_le_saturate_of_right h hI (cpIntersection_le_saturate_mul hd hm hPm)
  · have hmM : ¬ m ≤ M := by
      intro hle
      exact hM.ne_top (hm.out.2 _ (lt_of_le_of_ne hle fun h => hMm h.symm))
    have hle : (⊤ : Ideal R) ≤ saturate h m := by rw [saturate_eq_top h hmM]
    have hCm : C ≤ saturate h (C * m) := by
      have := mul_le_saturate_of_right h hC hle
      have htop : C * ⊤ = C := by
        simpa only [Ideal.one_eq_top] using (Ideal.IsTwoSided.mul_one (I := C))
      rwa [htop] at this
    rw [Ideal.mul_assoc]
    exact mul_le_saturate_of_right h hI hCm

/-- A two-sided maximal left ideal gives a maximal left ideal of the opposite ring. -/
theorem opposite_isMaximal {J : Ideal R} [J.IsTwoSided] (hJ : J.IsMaximal) :
    (_root_.NCAdicCompletion.opIdeal J).IsMaximal := by
  refine ⟨⟨_root_.NCAdicCompletion.opIdeal_ne_top hJ.ne_top, fun L hL => ?_⟩⟩
  obtain ⟨x, hx, hxJ⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hL)
  obtain ⟨r, hr⟩ := exists_mul_sub_one_mem hJ (show x.unop ∉ J from hxJ)
  have hp : ∀ {a b : R}, a * b ∈ J → a ∈ J ∨ b ∈ J :=
    fun hab => DuoDistributive.mem_or_mem_of_isMaximal hJ
      (fun _ h b => Ideal.mul_mem_right b J h) hab
  have hr' : 1 - x.unop * r ∈ J := (hp (show (1 - x.unop * r) * x.unop ∈ J by
    rw [show (1 - x.unop * r) * x.unop = x.unop * (1 - r * x.unop) by noncomm_ring]
    exact J.mul_mem_left x.unop hr)).resolve_right hxJ
  apply (Ideal.eq_top_iff_one _).mpr
  have hmem : 1 - op r * x ∈ L := hL.le (show 1 - op r * x ∈ _root_.NCAdicCompletion.opIdeal J from hr')
  simpa using L.add_mem hmem (L.mul_mem_left (op r) hx)

/-- In a left quasi-duo, left semi-Noetherian ring, for each nonzero left ideal N
some maximal left ideal J fails to generate N by multiplication. -/
theorem exists_maximal_mul_not_le (hqd : P_96.left R) (hsn : P_176.left R)
    {N : Ideal R} (hN : N ≠ ⊥) :
    ∃ J : Ideal R, J.IsMaximal ∧ ¬ N ≤ J * N := by
  obtain ⟨K, hKN, hKN', hmax⟩ := hsn N hN
  obtain ⟨x, hxN, hxK⟩ := IsConcreteLE.not_le_iff_exists.mp
    (fun hle => hKN' (le_antisymm hKN hle))
  let f := LinearMap.mulRight R x
  let J : Ideal R := Submodule.comap f K
  have hJ : J.IsMaximal := by
    refine ⟨⟨fun ht => hxK (by
      have h1 : (1 : R) ∈ J := ht ▸ Submodule.mem_top
      simpa [J, f] using h1), fun L hL => ?_⟩⟩
    let V : Ideal R := K ⊔ Submodule.map f L
    have hVN : V ≤ N := sup_le hKN (Submodule.map_le_iff_le_comap.mpr
      fun a _ => N.mul_mem_left a hxN)
    rcases hmax V le_sup_left hVN with hVK | hVN'
    · exact False.elim (hL.not_ge (fun a ha =>
        show a * x ∈ K from hVK ▸ Ideal.mem_sup_right (Submodule.mem_map_of_mem ha)))
    · have hxV : x ∈ V := hVN' ▸ hxN
      obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp hxV
      obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hw
      have hm : 1 - a ∈ J := by
        change (1 - a) * x ∈ K
        have he : x - a * x = z := eq_sub_of_add_eq hzw |>.symm
        rwa [sub_mul, one_mul, he]
      exact (Ideal.eq_top_iff_one _).mpr (by simpa using L.add_mem (hL.le hm) ha)
  refine ⟨J, hJ, fun hle => hxK (hle.trans ?_ hxN)⟩
  have hgen : K ⊔ Ideal.span {x} = N := by
    refine (hmax _ le_sup_left (sup_le hKN (Ideal.span_le.mpr (by simpa using hxN)))).resolve_left ?_
    intro h
    exact hxK (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
  apply Ideal.mul_le.mpr
  intro a ha z hz
  rw [← hgen] at hz
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hw
  rw [mul_add, ← mul_assoc]
  exact K.add_mem (K.mul_mem_left a hv) (show a * b ∈ J from hqd J hJ a ha b)

theorem symmetry_mul_cp_eq_bot (hd : P_104.left R) (hsn : P_176.right R) (hqd : P_96.right R) :
    symmetryKernel R * cpIntersection R = ⊥ := by
  let N := symmetryKernel R * cpIntersection R
  by_contra hN
  have hNo : _root_.NCAdicCompletion.opIdeal N ≠ ⊥ := by
    intro he
    apply hN
    exact eq_bot_iff.mpr (fun x hx => by
      have ho : op x ∈ _root_.NCAdicCompletion.opIdeal N := hx
      rwa [he, Ideal.mem_bot, ← op_zero, op_inj] at ho)
  obtain ⟨J, hJ, hNJ⟩ := exists_maximal_mul_not_le hqd hsn hNo
  have : J.IsTwoSided := ⟨fun b ha => hqd J hJ _ ha b⟩
  let m := (_root_.NCAdicCompletion.opIdeal J).comap (RingEquiv.opOp R)
  have := opposite_isMaximal hJ
  have hm : m.IsMaximal := Ideal.comap_isMaximal_of_equiv (RingEquiv.opOp R)
  apply hNJ
  have hle : N ≤ N * m := symmetry_mul_cp_le_mul_maximal hd hm
  have ho : _root_.NCAdicCompletion.opIdeal m = J := by ext x; rfl
  rw [← ho, ← _root_.NCAdicCompletion.opIdeal_mul]
  exact fun _ hx => hle hx

end DartLean.DistributiveSemiNoetherian


namespace DartLean

variable {R : Type u} [Ring R]

open DistributiveSemiNoetherian in
private theorem swap_middle_symmetryKernel {a x y b : R}
    (h : a * y * x * b ∈ symmetryKernel R) : a * x * y * b ∈ symmetryKernel R := by
  let f := Ideal.Quotient.mk (symmetryKernel R)
  have he : f a * f y * f x * f b = 0 := by
    rw [← map_mul, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact h
  have he' := SymmetricProd.swap_mid symmetric_quotient_symmetryKernel he
  rw [← map_mul, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at he'
  exact he'

open DistributiveSemiNoetherian in
/-- The locally symmetric kernel is contained in every prime under the theorem hypotheses.
A prime avoiding x has arbitrarily long words in x outside it, whereas a power of x in
the kernel forces all words with sufficiently many x factors into the kernel. -/
private theorem mem_prime_of_pow_mem_symmetryKernel {P : TwoSidedIdeal R}
    (hP : IsPrimeIdeal P) (hIP : symmetryKernel R ≤ P.asIdeal) {x : R} {n : ℕ}
    (hx : x ^ n ∈ symmetryKernel R) : x ∈ P := by
  by_contra hxp
  have hword : ∀ k : ℕ, ∃ w : R, w ∉ P ∧
      ∀ y : R, x ^ k * y ∈ symmetryKernel R → w * y ∈ symmetryKernel R := by
    intro k
    induction k with
    | zero =>
      exact ⟨1, fun h => hP.1 ((TwoSidedIdeal.one_mem_iff P).mp h), fun y hy => by simpa using hy⟩
    | succ k ih =>
      obtain ⟨w, hwP, hw⟩ := ih
      have hex : ∃ r : R, w * r * x ∉ P := by
        by_contra! hcon
        exact (hP.2 w x hcon).elim hwP hxp
      obtain ⟨r, hr⟩ := hex
      refine ⟨w * r * x, hr, fun y hy => ?_⟩
      have hi : x ^ k * x * r * y ∈ symmetryKernel R :=
        symmetryKernel_symm _ y r (Ideal.mul_mem_right r _ (by simpa only [pow_succ] using hy))
      simpa only [mul_assoc] using hw (r * x * y) (by
        simpa only [mul_assoc] using swap_middle_symmetryKernel hi)
  obtain ⟨w, hwP, hw⟩ := hword n
  exact hwP (hIP (by simpa using hw 1 (by simpa using hx)))

open DistributiveSemiNoetherian in
/-- Left distributivity, right semi-Noetherianity and right quasi-duoness imply 2-primality. -/
@[dart_ring_theorem]
theorem T_101612 : P_104.left R ∧ P_176.right R ∧ P_96.right R → P_34 R := by
  rintro ⟨hd, hsn, hqd⟩
  let I := symmetryKernel R
  let C := cpIntersection R
  have hIC := symmetry_mul_cp_eq_bot hd hsn hqd
  have hII : I * I ≤ ⊥ := hIC ▸ Ideal.mul_mono_right (symmetryKernel_le_cpIntersection (R := R))
  have hnil : ∀ x : R, IsNilpotent x ↔ x ∈ C := by
    intro x
    constructor
    · rintro ⟨n, hn⟩
      exact mem_cpIntersection.mpr fun P _ hp => hp.mem_of_pow_mem n (hn ▸ P.zero_mem)
    · intro hx
      obtain ⟨n, hn⟩ := exists_pow_mem_symmetryKernel hx
      exact ⟨n + n, by rw [pow_add]; exact hII (Ideal.mul_mem_mul hn hn)⟩
  have hNI : P_33 R :=
    ⟨fun a b ha hb => (hnil _).2 (C.add_mem ((hnil _).1 ha) ((hnil _).1 hb)),
     fun a r ha => (hnil _).2 (C.mul_mem_left r ((hnil _).1 ha)),
     fun a r ha => (hnil _).2 (Ideal.mul_mem_right r C ((hnil _).1 ha))⟩
  apply NITwoPrimal.P_34_of_P_33 hNI
  intro P hP x hx
  have hIP : I ≤ P.asIdeal := by
    intro y hy
    apply (hP.2 y y fun r => ?_).elim id id
    exact (hII (Ideal.mul_mem_mul (Ideal.mul_mem_right r I hy) hy) : y * r * y = 0) ▸ P.zero_mem
  obtain ⟨n, hn⟩ := hx
  exact mem_prime_of_pow_mem_symmetryKernel hP hIP (hn ▸ I.zero_mem)

end DartLean
