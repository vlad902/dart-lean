module

public import DartLean.Slop.RingProperties.P_165.Meta
public import DartLean.Slop.Completion.AdicCompletionProduct
public import DartLean.Slop.Completion.AdicCompletionStable
public import DartLean.Slop.Valuation.FGCStructure
public import DartLean.Slop.Valuation.FGCProd

/-! # `I`-adic completions of FGC rings are FGC

Every `I`-adic completion of a commutative FGC ring is FGC (`AdicFGC.isFGCRing_adicCompletion`),
which is `MP_13` for `P_168`.  By the classification (W. Brandal, *Commutative Rings whose Finitely
Generated Modules Decompose*, LNM 723 (1979), Main Thm 9.1; here `IsFGCRing.factor_induction`) it
suffices to treat the three factor types:

* **almost maximal valuation rings**: the completion is again one (`MP_13_P_165`), hence FGC
  (Kaplansky's theorem, `Kaplansky.isFGCRing_of_isAlmostMaximalValuation`);
* **FGC domains** (h-local, `IsFGCRing.isHLocal_of_isDomain`): for `0 ≠ I ≠ R` the finitely many
  maximal ideals `𝔪 ⊇ I` split every level, `R ⧸ Iⁿ ≅ ∏_{𝔪 ⊇ I} R_𝔪 ⧸ Iⁿ R_𝔪` (saturations
  `satAt (Iⁿ) 𝔪` are pairwise comaximal, `isCoprime_satAt`, and meet in `Iⁿ`,
  `mem_of_forall_mem_satAt`; `R ⧸ satAt ≅ R_𝔪 ⧸ Iⁿ R_𝔪`, `quotSatAtEquiv`), so
  `R̂ ≅ ∏_𝔪 (R_𝔪)^` (`AdicCompletionPi.bijective_of_level`), a finite product of completions of
  local FGC rings (= almost maximal valuation rings, Gill);
* **torch rings** with waist `P` (`Torch.le_or_le`, `P` nil): if `I ⊄ P` then `P ⊆ Iⁿ` for all `n`
  and `R̂ ≅ (R ⧸ P)^`, the completion of an FGC domain; if `I ⊆ P` then either `I² = I` or
  `I² ⊆ (a)` for some `a ∈ I ∖ I²` (the ideals below `P` form a chain), so `I` is nilpotent; either
  way the filtration stabilizes and `R̂` is a quotient of `R`.

Products and ring isomorphisms are handled levelwise (`bijective_prod_of_level`,
`bijective_ringHom_of_level`). -/

@[expose] public section

universe u

namespace DartLean

namespace AdicFGC

open AdicCompletionMap

section Transport

variable {A : Type u} [CommRing A]

/-- FGC transports along ring isomorphisms. -/
theorem isFGCRing_of_ringEquiv {B : Type u} [CommRing B] (e : A ≃+* B) (h : IsFGCRing A) :
    IsFGCRing B := by
  let _ : Algebra A B := e.toRingHom.toAlgebra
  exact isFGCRing_of_surjective h e.surjective

/-- A trivial ring is FGC (it is a quotient of any FGC ring). -/
theorem isFGCRing_of_subsingleton (hA : IsFGCRing A) {S : Type u} [CommRing S] [Subsingleton S] :
    IsFGCRing S := by
  let f : A →+* S :=
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
  let _ : Algebra A S := f.toAlgebra
  exact isFGCRing_of_surjective hA fun s ↦ ⟨0, Subsingleton.elim _ _⟩

/-- A stabilizing filtration: the completion is a quotient. -/
theorem isFGCRing_adicCompletion_of_stable (hA : IsFGCRing A) (I : Ideal A) (N : ℕ)
    (hN : ∀ n, N ≤ n → I ^ n = I ^ N) : IsFGCRing (AdicCompletion I A) :=
  isFGCRing_of_ringEquiv (adicCompletionEquivQuotientOfPowStable I N hN).symm (hA.quotient _)

theorem isFGCRing_adicCompletion_top (hA : IsFGCRing A) :
    IsFGCRing (AdicCompletion (⊤ : Ideal A) A) :=
  isFGCRing_adicCompletion_of_stable hA ⊤ 1 fun n _ ↦ by rw [Ideal.top_pow, Ideal.top_pow]

theorem isFGCRing_adicCompletion_bot (hA : IsFGCRing A) :
    IsFGCRing (AdicCompletion (⊥ : Ideal A) A) :=
  isFGCRing_adicCompletion_of_stable hA ⊥ 1 fun n hn ↦ by
    rw [Ideal.bot_pow (by omega), Ideal.bot_pow one_ne_zero]

/-- Commutative form of `MP_13_P_165`. -/
theorem isAlmostMaximalValuation_adicCompletion (h : IsAlmostMaximalValuation A) {I : Ideal A}
    (hI : I ≠ ⊤) : IsAlmostMaximalValuation (AdicCompletion I A) := by
  have hA : P_165.left A := ⟨⟨⟨mul_comm⟩⟩, h⟩
  obtain ⟨_, h'⟩ :=
    P_165.well_defined (NCAdicCompletion.equivAdicCompletion I) (MP_13_P_165 I hI hA)
  exact h'

/-- **Completions of almost maximal valuation rings are FGC.** -/
theorem isFGCRing_adicCompletion_of_amv (h : IsAlmostMaximalValuation A) (I : Ideal A) :
    IsFGCRing (AdicCompletion I A) := by
  by_cases hI : I = ⊤
  · subst hI
    exact isFGCRing_adicCompletion_top (Kaplansky.isFGCRing_of_isAlmostMaximalValuation h)
  · exact Kaplansky.isFGCRing_of_isAlmostMaximalValuation
      (isAlmostMaximalValuation_adicCompletion h hI)

end Transport

section Level

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- Levelwise bijective ring maps induce bijections of completions. -/
theorem bijective_ringHom_of_level (f : A →+* B) {I : Ideal A} {J : Ideal B} (h : I.map f ≤ J)
    (hlev : ∀ n, Function.Bijective (level f h n)) : Function.Bijective (ringHom f h) := by
  constructor
  · intro x y hxy
    exact AdicCompletion.ext fun n ↦ (hlev n).1
      (congrArg (fun z : AdicCompletion J B ↦ z.val n) hxy)
  · intro y
    choose x hx using fun n ↦ (hlev n).2 (y.val n)
    have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
        AdicCompletion.transitionMap I A hmn (x n) = x m := by
      intro m n hmn
      refine (hlev m).1 ?_
      rw [← transitionMap_level f h hmn, hx n, y.property hmn, hx m]
    exact ⟨⟨x, hcompat⟩, AdicCompletion.ext fun n ↦ hx n⟩

/-- Levelwise bijective pairs of ring maps induce bijections onto products of completions. -/
theorem bijective_prod_of_level (f : A →+* B) (g : A →+* C) {I : Ideal A} {J : Ideal B}
    {K : Ideal C} (hf : I.map f ≤ J) (hg : I.map g ≤ K)
    (hlev : ∀ n, Function.Bijective (fun x ↦ (level f hf n x, level g hg n x))) :
    Function.Bijective ((ringHom f hf).prod (ringHom g hg)) := by
  constructor
  · intro x y hxy
    refine AdicCompletion.ext fun n ↦ (hlev n).1 ?_
    exact Prod.ext (congrArg (fun z : AdicCompletion J B × AdicCompletion K C ↦ z.1.val n) hxy)
      (congrArg (fun z : AdicCompletion J B × AdicCompletion K C ↦ z.2.val n) hxy)
  · intro y
    choose x hx using fun n ↦ (hlev n).2 (y.1.val n, y.2.val n)
    have hx1 : ∀ n, level f hf n (x n) = y.1.val n := fun n ↦ congrArg Prod.fst (hx n)
    have hx2 : ∀ n, level g hg n (x n) = y.2.val n := fun n ↦ congrArg Prod.snd (hx n)
    have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
        AdicCompletion.transitionMap I A hmn (x n) = x m := by
      intro m n hmn
      refine (hlev m).1 (Prod.ext ?_ ?_)
      · change level f hf m _ = level f hf m _
        rw [← transitionMap_level f hf hmn, hx1 n, y.1.property hmn, hx1 m]
      · change level g hg m _ = level g hg m _
        rw [← transitionMap_level g hg hmn, hx2 n, y.2.property hmn, hx2 m]
    exact ⟨⟨x, hcompat⟩, Prod.ext (AdicCompletion.ext fun n ↦ hx1 n)
      (AdicCompletion.ext fun n ↦ hx2 n)⟩

theorem mk_eq_mk_iff {I : Ideal A} {n : ℕ} {a b : A} :
    Ideal.Quotient.mk (I ^ n • ⊤ : Ideal A) a = Ideal.Quotient.mk (I ^ n • ⊤ : Ideal A) b ↔
      a - b ∈ I ^ n := by
  rw [Ideal.Quotient.eq, pow_smul_top_eq_pow]

end Level

section Product

variable {A B : Type u} [CommRing A] [CommRing B]

theorem mem_pow_prod (K : Ideal (A × B)) (n : ℕ) (z : A × B) :
    z ∈ K ^ n ↔ z.1 ∈ K.map (RingHom.fst A B) ^ n ∧ z.2 ∈ K.map (RingHom.snd A B) ^ n := by
  rw [Ideal.ideal_prod_eq (K ^ n), Ideal.mem_prod, Ideal.map_pow, Ideal.map_pow]

/-- The completion of a product at `K` is the product of the completions at the projections. -/
theorem isFGCRing_adicCompletion_prod (K : Ideal (A × B))
    (hA : IsFGCRing (AdicCompletion (K.map (RingHom.fst A B)) A))
    (hB : IsFGCRing (AdicCompletion (K.map (RingHom.snd A B)) B)) :
    IsFGCRing (AdicCompletion K (A × B)) := by
  have hbij := bijective_prod_of_level (RingHom.fst A B) (RingHom.snd A B)
    (I := K) le_rfl le_rfl fun n ↦ by
      constructor
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        simp only [Prod.mk.injEq, level_mk] at hxy
        rw [mk_eq_mk_iff, mk_eq_mk_iff] at hxy
        rw [mk_eq_mk_iff, mem_pow_prod]
        exact hxy
      · rintro ⟨x, y⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk _ (a, b), rfl⟩
  exact isFGCRing_of_ringEquiv (RingEquiv.ofBijective _ hbij).symm (hA.prod hB)

end Product

section Domain

variable {A : Type u} [CommRing A]

/-- The maximal ideals containing `I`. -/
def MaxAbove (I : Ideal A) : Type u := {m : Ideal A // m.IsMaximal ∧ I ≤ m}

instance (I : Ideal A) (m : MaxAbove I) : m.val.IsPrime := m.property.1.isPrime

theorem exists_algebraMap_sub_mem (hhl : IsHLocal A) {J : Ideal A} (hJ : J ≠ ⊥) {m : Ideal A}
    (hm : m.IsMaximal) (c : Localization.AtPrime m) :
    ∃ a : A, algebraMap A _ a - c ∈ J.map (algebraMap A (Localization.AtPrime m)) := by
  obtain ⟨z, hz⟩ := (quotSatAtEquiv hhl hJ hm).surjective (Ideal.Quotient.mk _ c)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨a, Ideal.Quotient.eq.mp hz⟩

theorem algebraMap_mem_of_mem_satAt {J m : Ideal A} [hm : m.IsPrime] {x : A}
    (hx : x ∈ satAt J m hm) :
    algebraMap A (Localization.AtPrime m) x ∈ J.map (algebraMap A (Localization.AtPrime m)) :=
  (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl _ J x).mpr hx

theorem mem_satAt_of_algebraMap_mem {J m : Ideal A} [hm : m.IsPrime] {x : A}
    (hx : algebraMap A (Localization.AtPrime m) x ∈
      J.map (algebraMap A (Localization.AtPrime m))) : x ∈ satAt J m hm :=
  (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl _ J x).mp hx

/-- **Completions of FGC domains are FGC.** -/
theorem isFGCRing_adicCompletion_of_isDomain [IsDomain A] (hA : IsFGCRing A) (I : Ideal A) :
    IsFGCRing (AdicCompletion I A) := by
  classical
  by_cases hI0 : I = ⊥
  · subst hI0; exact isFGCRing_adicCompletion_bot hA
  by_cases hIt : I = ⊤
  · subst hIt; exact isFGCRing_adicCompletion_top hA
  have hhl : IsHLocal A := hA.isHLocal_of_isDomain
  have hfin : Finite (MaxAbove I) := (hhl.1 I hI0 hIt).to_subtype
  have hpow : ∀ n, I ^ n ≠ ⊥ := fun n ↦ pow_ne_zero n hI0
  let C : MaxAbove I → Type u := fun m ↦ Localization.AtPrime m.val
  let f : ∀ m, A →+* C m := fun m ↦ algebraMap A (Localization.AtPrime m.val)
  have hbij := AdicCompletionPi.bijective_of_level (C := C) (I := I)
    (K := fun m ↦ I.map (f m)) f (fun _ ↦ le_rfl) fun n ↦ by
      constructor
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [mk_eq_mk_iff]
        refine mem_of_forall_mem_satAt fun m hm hle ↦ ?_
        have hIm : I ≤ m := hm.isPrime.le_of_pow_le hle
        have h : Ideal.Quotient.mk ((I.map (f ⟨m, hm, hIm⟩)) ^ n • ⊤ : Ideal (C ⟨m, hm, hIm⟩))
            (f ⟨m, hm, hIm⟩ a) = Ideal.Quotient.mk _ (f ⟨m, hm, hIm⟩ b) :=
          congrFun hxy ⟨m, hm, hIm⟩
        rw [mk_eq_mk_iff, ← Ideal.map_pow, ← map_sub] at h
        exact mem_satAt_of_algebraMap_mem (m := m) h
      · intro y
        have hc : ∀ m : MaxAbove I, ∃ a : A,
            Ideal.Quotient.mk ((I.map (f m)) ^ n • ⊤ : Ideal (C m)) (f m a) = y m := by
          intro m
          obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (y m)
          obtain ⟨a, ha⟩ := exists_algebraMap_sub_mem hhl (hpow n) m.property.1 c
          refine ⟨a, ?_⟩
          rw [← hc, mk_eq_mk_iff, ← Ideal.map_pow]
          exact ha
        choose b hb using hc
        obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal
          (I := fun m : MaxAbove I ↦ satAt (I ^ n) m.val m.property.1.isPrime)
          (fun m m' hne ↦ isCoprime_satAt hhl (hpow n) m.property.1 m'.property.1
            fun h ↦ hne (Subtype.ext h)) b
        refine ⟨Ideal.Quotient.mk _ x, funext fun m ↦ ?_⟩
        change Ideal.Quotient.mk _ (f m x) = y m
        rw [← hb m, mk_eq_mk_iff, ← map_sub, ← Ideal.map_pow]
        exact algebraMap_mem_of_mem_satAt (hx m)
  have hloc : ∀ m : MaxAbove I, IsFGCRing (AdicCompletion (I.map (f m)) (C m)) := fun m ↦
    isFGCRing_adicCompletion_of_amv (isAlmostMaximalValuation_of_isFGCRing
      (isFGCRing_of_isLocalization hA m.val.primeCompl (Localization.AtPrime m.val))) _
  have hpi : IsFGCRing (∀ m : MaxAbove I, AdicCompletion (I.map (f m)) (C m)) :=
    motive_pi (motive := fun A _ ↦ IsFGCRing A) (fun _ _ _ ↦ isFGCRing_of_subsingleton hA)
      (fun _ _ _ _ hA hB ↦ hA.prod hB) (fun _ _ _ _ e h ↦ isFGCRing_of_ringEquiv e h)
      (MaxAbove I) _ hloc
  exact isFGCRing_of_ringEquiv (RingEquiv.ofBijective _ hbij).symm hpi

end Domain

section Torch

variable {A : Type u} [CommRing A]

/-- **Below a waist an ideal is idempotent or nilpotent.**  If the ideals inside `P` form a chain and
`P` is nil, then every `I ≤ P` has a stabilizing filtration: either `I * I = I`, or some
`a ∈ I ∖ I²` has `d² ∈ (a)` for all `d ∈ I` (else `a ∈ (d²) ⊆ I²`), whence `I² ⊆ (a)` and
`I^{2k} ⊆ (aᵏ) = 0`. -/
theorem exists_pow_stable_of_le_waist {P I : Ideal A}
    (huni : ∀ J K : Ideal A, J ≤ P → K ≤ P → J ≤ K ∨ K ≤ J)
    (hnil : ∀ p ∈ P, IsNilpotent p) (hIP : I ≤ P) : ∃ N, ∀ n, N ≤ n → I ^ n = I ^ N := by
  have hspan : ∀ x ∈ P, Ideal.span {x} ≤ P := fun x hx ↦ (Ideal.span_singleton_le_iff_mem _).mpr hx
  by_cases hsq : I * I = I
  · refine ⟨1, fun n hn ↦ ?_⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n _ ih => rw [pow_succ, ih, pow_one, hsq]
  have hlt : I * I < I := lt_of_le_of_ne Ideal.mul_le_right hsq
  obtain ⟨a, haI, haII⟩ := exists_mem_notMem_of_lt hlt
  have hsqa : ∀ d ∈ I, d * d ∈ Ideal.span {a} := by
    intro d hd
    rcases huni (Ideal.span {a}) (Ideal.span {d * d}) (hspan a (hIP haI))
        (hspan _ (P.mul_mem_left d (hIP hd))) with h | h
    · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self a))
      refine (haII ?_).elim
      rw [← ht, ← mul_assoc]
      exact Ideal.mul_mem_mul (I.mul_mem_left t hd) hd
    · exact h (Ideal.mem_span_singleton_self _)
  have hle : I * I ≤ Ideal.span {a} := Ideal.mul_le.mpr fun b hb c hc ↦ by
    rcases huni (Ideal.span {b}) (Ideal.span {c}) (hspan b (hIP hb)) (hspan c (hIP hc)) with h | h
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self b))
      rw [← hr, mul_assoc]
      exact Ideal.mul_mem_left _ r (hsqa c hc)
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self c))
      rw [← hr, mul_left_comm]
      exact Ideal.mul_mem_left _ r (hsqa b hb)
  obtain ⟨k, hk⟩ := hnil a (hIP haI)
  have hak : Ideal.span {a} ^ k = ⊥ := by
    rw [Ideal.span_singleton_pow, hk, Ideal.span_singleton_eq_bot]
  have hbot : I ^ (2 * k) = ⊥ := by
    rw [pow_mul, sq]
    exact eq_bot_iff.mpr (hak ▸ Ideal.pow_right_mono hle k)
  refine ⟨2 * k, fun n hn ↦ ?_⟩
  rw [hbot]
  exact eq_bot_iff.mpr (hbot ▸ Ideal.pow_le_pow_right hn)

/-- **Completions of FGC torch rings are FGC.** -/
theorem isFGCRing_adicCompletion_of_isTorch (hA : IsFGCRing A) (ht : Torch.IsTorch A) (I : Ideal A) :
    IsFGCRing (AdicCompletion I A) := by
  obtain ⟨-, ⟨P, hP, hPmin, -, huni, -⟩, hbez, -⟩ := ht
  have : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hP.ne_top (Subsingleton.elim _ _)
  by_cases hIP : I ≤ P
  · obtain ⟨N, hN⟩ := exists_pow_stable_of_le_waist huni
      (fun p hp ↦ Torch.isNilpotent_of_mem hPmin hp) hIP
    exact isFGCRing_adicCompletion_of_stable hA I N hN
  have hPle : ∀ n, P ≤ I ^ n := fun n ↦
    (Torch.le_or_le hP hPmin (I ^ n)).resolve_left fun h ↦ hIP (hP.le_of_pow_le h)
  have : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
  have hbij := bijective_ringHom_of_level (Ideal.Quotient.mk P) (I := I)
    (J := I.map (Ideal.Quotient.mk P)) le_rfl fun n ↦ by
      constructor
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [level_mk, level_mk, mk_eq_mk_iff, ← map_sub, ← Ideal.map_pow,
          Ideal.mem_quotient_iff_mem_sup, sup_eq_left.mpr (hPle n)] at hxy
        rw [mk_eq_mk_iff]
        exact hxy
      · intro y
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  exact isFGCRing_of_ringEquiv (RingEquiv.ofBijective _ hbij).symm
    (isFGCRing_adicCompletion_of_isDomain (hA.quotient P) _)

end Torch

section Assembly

theorem isFGCRing_of_surjective' {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (h : IsFGCRing A) : IsFGCRing B := by
  let _ : Algebra A B := f.toAlgebra
  exact isFGCRing_of_surjective h hf

/-- Completions transport along ring isomorphisms. -/
theorem isFGCRing_adicCompletion_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (h : ∀ I : Ideal A, IsFGCRing (AdicCompletion I A)) (J : Ideal B) :
    IsFGCRing (AdicCompletion J B) := by
  have hle : (J.map (e.symm : B →+* A)).map (e : A →+* B) ≤ J := by
    refine Ideal.map_le_iff_le_comap.mpr (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
    change e (e.symm x) ∈ J
    rwa [RingEquiv.apply_symm_apply]
  have hbij := bijective_ringHom_of_level (e : A →+* B) hle fun n ↦ by
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [level_mk, level_mk, mk_eq_mk_iff, ← map_sub] at hxy
      rw [mk_eq_mk_iff, ← Ideal.map_pow]
      have := Ideal.mem_map_of_mem (e.symm : B →+* A) hxy
      simpa using this
    · intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ (e.symm b), by
        rw [level_mk]
        change Ideal.Quotient.mk (J ^ n • ⊤) (e (e.symm b)) =
          Ideal.Quotient.mk (J ^ n • ⊤) b
        rw [e.apply_symm_apply]⟩
  exact isFGCRing_of_ringEquiv (RingEquiv.ofBijective _ hbij) (h _)

/-- **Every `I`-adic completion of a commutative FGC ring is FGC.** -/
theorem isFGCRing_adicCompletion {R : Type u} [CommRing R] (hR : IsFGCRing R) (I : Ideal R) :
    IsFGCRing (AdicCompletion I R) :=
  IsFGCRing.factor_induction
    (motive := fun A _ ↦ IsFGCRing A → ∀ I : Ideal A, IsFGCRing (AdicCompletion I A))
    (fun A _ hfac hA I ↦ by
      rcases hfac with hamv | ⟨hdom, -, -⟩ | htorch
      · exact isFGCRing_adicCompletion_of_amv hamv I
      · exact isFGCRing_adicCompletion_of_isDomain hA I
      · exact isFGCRing_adicCompletion_of_isTorch hA htorch I)
    (fun A B _ _ hMA hMB hAB K ↦ isFGCRing_adicCompletion_prod K
      (hMA (isFGCRing_of_surjective' (RingHom.fst A B) Prod.fst_surjective hAB) _)
      (hMB (isFGCRing_of_surjective' (RingHom.snd A B) Prod.snd_surjective hAB) _))
    (fun A B _ _ e hMA hB ↦ isFGCRing_adicCompletion_of_ringEquiv e
      (hMA (isFGCRing_of_ringEquiv e.symm hB)))
    hR hR I

end Assembly

end AdicFGC

end DartLean
