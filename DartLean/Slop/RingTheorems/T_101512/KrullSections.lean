module

public import DartLean.Slop.RingProperties.P_130.Def

@[expose] public section

/-! # Noetherian quotients of Krull domains

If all height-one sections are Noetherian over the base, a quotient by a nonzero principal
ideal is Noetherian over that base. Filter each symbolic prime power by its successive layers
and use the finite support of the principal divisor.
-/

namespace DartLean.KrullSections

open IsLocalRing IsDiscreteValuationRing

variable {B : Type*} [CommRing B] [IsDomain B]

/-- A height-one prime ideal. -/
abbrev HeightOne (B : Type*) [CommRing B] :=
  {P : Ideal B // P.IsPrime ∧ P.height = 1}

instance (P : HeightOne B) : P.val.IsPrime := P.property.1

/-- The localization at a height-one prime. -/
abbrev Loc (P : HeightOne B) := Localization.AtPrime P.val

private noncomputable def symbolic (P : HeightOne B) (n : ℕ) : Ideal B :=
  ((maximalIdeal (Loc P)) ^ n).comap (algebraMap B (Loc P))

omit [IsDomain B] in
private theorem symbolic_succ_le (P : HeightOne B) (n : ℕ) :
    symbolic P (n + 1) ≤ symbolic P n :=
  Ideal.comap_mono (Ideal.pow_le_pow_right n.le_succ)

omit [IsDomain B] in
private theorem symbolic_one (P : HeightOne B) : symbolic P 1 = P.val := by
  simp only [symbolic, pow_one]
  exact Ideal.ext fun x => IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ x

/-- A uniformizer of a height-one localization can be chosen from the base ring. -/
theorem exists_uniformizer (hB : IsKrullDomainPred B) (P : HeightOne B) :
    ∃ a : B, Irreducible (algebraMap B (Loc P) a) := by
  let : IsDiscreteValuationRing (Loc P) := hB.1 _ P.property.1 P.property.2
  obtain ⟨π, hπ⟩ := exists_irreducible (Loc P)
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj P.val.primeCompl π
  exact ⟨a, hs ▸ (irreducible_mul_isUnit (IsLocalization.map_units _ s)).2 hπ⟩

omit [IsDomain B] in
private theorem not_le_of_ne {P Q : HeightOne B} (h : P ≠ Q) : ¬ Q.val ≤ P.val := by
  intro hle
  have hlt := lt_of_le_of_ne hle fun he => h (Subtype.ext he.symm)
  have : P.val.FiniteHeight := P.val.finiteHeight_iff.mpr (Or.inr (by rw [P.property.2]; simp))
  have hh := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
  rw [P.property.2, Q.property.2] at hh
  exact (lt_irrefl _) hh

/-- For a nonzero element and a chosen height-one prime, some element outside that prime is
divisible by the nonzero element at every other height-one localization. -/
theorem exists_compensator (hB : IsKrullDomainPred B) (P : HeightOne B)
    {a : B} (ha : a ≠ 0) :
    ∃ b : B, b ∉ P.val ∧ ∀ Q : HeightOne B, P ≠ Q →
      algebraMap B (Loc Q) a ∣ algebraMap B (Loc Q) b := by
  classical
  let S : Finset (Ideal B) := ((hB.2.2 a ha).toFinset).erase P.val
  have hS (Q : ↥S) : Q.val.IsPrime ∧ Q.val.height = 1 ∧ a ∈ Q.val ∧ Q.val ≠ P.val := by
    have h := Finset.mem_erase.mp Q.property
    obtain ⟨hp, hh, hmem⟩ := (Set.Finite.mem_toFinset _).mp h.2
    exact ⟨hp, hh, hmem, h.1⟩
  let q (Q : ↥S) : HeightOne B := ⟨Q.val, (hS Q).1, (hS Q).2.1⟩
  have ex (Q : ↥S) :
      ∃ t : B, t ∉ P.val ∧ algebraMap B (Loc (q Q)) a ∣ algebraMap B (Loc (q Q)) t := by
    let Q' := q Q
    let : IsDiscreteValuationRing (Loc Q') := hB.1 _ Q'.property.1 Q'.property.2
    obtain ⟨π, hπ⟩ := exists_irreducible (Loc Q')
    have ha' := (map_ne_zero_iff _ (IsLocalization.injective (Loc Q')
      Q'.val.primeCompl_le_nonZeroDivisors)).2 ha
    obtain ⟨n, hn⟩ := associated_pow_irreducible ha' hπ
    have hne : P ≠ Q' := fun h => (hS Q).2.2.2 (congrArg Subtype.val h).symm
    obtain ⟨t, htQ, htP⟩ := Set.not_subset.mp (not_le_of_ne hne)
    have hdiv : π ∣ algebraMap B (Loc Q') t := by
      rw [← Ideal.mem_span_singleton, ← (irreducible_iff_uniformizer π).mp hπ]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ t).2 htQ
    exact ⟨t ^ n, fun h => htP (P.property.1.mem_of_pow_mem n h),
      hn.dvd.trans (by rw [map_pow]; exact pow_dvd_pow_of_dvd hdiv n)⟩
  choose f hf hfa using ex
  refine ⟨∏ Q, f Q, ?_, ?_⟩
  · have hmem : (∏ Q : ↥S, f Q) ∈ P.val.primeCompl :=
      Submonoid.prod_mem _ fun Q _ => hf Q
    exact hmem
  · intro Q hne
    by_cases hm : a ∈ Q.val
    · have hQS : Q.val ∈ S :=
        Finset.mem_erase.mpr ⟨fun he => hne (Subtype.ext he.symm),
          (Set.Finite.mem_toFinset _).mpr ⟨Q.property.1, Q.property.2, hm⟩⟩
      let Qs : ↥S := ⟨Q.val, hQS⟩
      let g := algebraMap B (Loc Q)
      have hkey : g a ∣ g (f Qs) := hfa Qs
      rw [map_prod]
      exact hkey.trans (Finset.dvd_prod_of_mem (fun x : ↥S => g (f x)) (Finset.mem_univ Qs))
    · exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ _ a).2 hm).dvd

/-- Divisibility in a Krull domain can be checked in the height-one localizations. -/
theorem exists_of_local_dvd (hB : IsKrullDomainPred B) {a z : B} (ha : a ≠ 0)
    (h : ∀ Q : HeightOne B, algebraMap B (Loc Q) a ∣ algebraMap B (Loc Q) z) :
    a ∣ z := by
  let K := FractionRing B
  let f := algebraMap B K
  have hfa : f a ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective B K)).2 ha
  obtain ⟨r, hr⟩ := hB.2.1 (f z / f a) (by
    intro Q hQ hht
    let P : HeightOne B := ⟨Q, hQ, hht⟩
    let : Algebra (Loc P) K := IsLocalization.localizationAlgebraOfSubmonoidLe
      (Loc P) K P.val.primeCompl (nonZeroDivisors B) P.val.primeCompl_le_nonZeroDivisors
    let : IsScalarTower B (Loc P) K := IsLocalization.localization_isScalarTower_of_submonoid_le
      (Loc P) K P.val.primeCompl (nonZeroDivisors B) P.val.primeCompl_le_nonZeroDivisors
    obtain ⟨t, ht⟩ := h P
    obtain ⟨⟨c, s⟩, hs⟩ := IsLocalization.surj P.val.primeCompl t
    have htm := congrArg (algebraMap (Loc P) K) ht
    have hsm := congrArg (algebraMap (Loc P) K) hs
    simp only [map_mul, ← IsScalarTower.algebraMap_apply B (Loc P) K] at htm hsm
    refine ⟨c, s, s.property, ?_⟩
    rw [htm, mul_comm (f a), mul_div_cancel_right₀ _ hfa]
    exact hsm)
  refine ⟨r, IsFractionRing.injective B K ?_⟩
  rw [map_mul, hr, mul_comm, div_mul_cancel₀ _ hfa]

private theorem symbolic_iff_dvd {P : HeightOne B} {a : B}
    [IsDiscreteValuationRing (Loc P)] (ha : Irreducible (algebraMap B (Loc P) a))
    {n : ℕ} {x : B} :
    x ∈ symbolic P n ↔ (algebraMap B (Loc P) a) ^ n ∣ algebraMap B (Loc P) x := by
  change algebraMap B (Loc P) x ∈ maximalIdeal (Loc P) ^ n ↔ _
  rw [(irreducible_iff_uniformizer _).mp ha, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

private theorem exists_layer_map (hB : IsKrullDomainPred B) (P : HeightOne B) (n : ℕ) :
    ∃ f : symbolic P n →ₗ[B] B ⧸ P.val,
      ∀ x, f x = 0 ↔ x.val ∈ symbolic P (n + 1) := by
  classical
  let : IsDiscreteValuationRing (Loc P) := hB.1 _ P.property.1 P.property.2
  obtain ⟨a, ha⟩ := exists_uniformizer hB P
  have ha0 : a ≠ 0 := fun h => ha.ne_zero (by simp [h])
  obtain ⟨b, hb, hab⟩ := exists_compensator hB P ha0
  have ex (x : symbolic P n) : ∃ y, b ^ n * x.val = a ^ n * y := by
    apply exists_of_local_dvd hB (pow_ne_zero n ha0)
    intro Q
    rw [map_mul, map_pow, map_pow]
    by_cases h : P = Q
    · subst Q
      rw [mul_comm]
      exact dvd_mul_of_dvd_left ((symbolic_iff_dvd ha).1 x.property) _
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hab Q h) n) _
  choose f hf using ex
  have hkill (x : symbolic P n) : f x ∈ P.val ↔ x.val ∈ symbolic P (n + 1) := by
    let g := algebraMap B (Loc P)
    have hb' : IsUnit (g b ^ n) := ((IsLocalization.AtPrime.isUnit_to_map_iff _ _ b).2 hb).pow n
    have hx := congrArg g (hf x)
    simp only [map_mul, map_pow] at hx
    have hm : f x ∈ P.val ↔ g a ∣ g (f x) := by
      simpa only [symbolic_one, pow_one] using (symbolic_iff_dvd ha (n := 1) (x := f x))
    rw [hm, symbolic_iff_dvd ha]
    change g a ∣ g (f x) ↔ g a ^ (n + 1) ∣ g x.val
    conv_rhs => rw [← hb'.dvd_mul_left, hx, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero n ha.ne_zero)]
  let F : symbolic P n →ₗ[B] B :=
    { toFun := f
      map_add' := fun x y => mul_left_cancel₀ (pow_ne_zero n ha0) (by
        rw [← hf, mul_add, ← hf, ← hf]
        exact mul_add _ _ _)
      map_smul' := fun r x => mul_left_cancel₀ (pow_ne_zero n ha0) (by
        rw [← hf]
        change b ^ n * (r * x.val) = a ^ n * (r * f x)
        rw [mul_left_comm _ r, mul_left_comm _ r, hf]) }
  exact ⟨(Ideal.Quotient.mkₐ B P.val).toLinearMap.comp F,
    fun x => (Ideal.Quotient.eq_zero_iff_mem).trans (hkill x)⟩

private theorem quotient_noetherian_step {A M X : Type*} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup X] [Module A X] {P Q : Submodule A M} (hPQ : Q ≤ P)
    (f : P →ₗ[A] X) [IsNoetherian A X] [IsNoetherian A (M ⧸ P)]
    (hf : ∀ x : P, f x = 0 ↔ x.val ∈ Q) : IsNoetherian A (M ⧸ Q) := by
  let g := Q.mkQ.comp P.subtype
  have hker : f.ker = g.ker := by
    ext x
    simpa only [g, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hf x
  have : IsNoetherian A (P ⧸ g.ker) := by
    rw [← hker]
    exact isNoetherian_of_injective f.quotKerEquivRange.toLinearMap f.quotKerEquivRange.injective
  have hg : IsNoetherian A g.range :=
    isNoetherian_of_linearEquiv g.quotKerEquivRange
  let p : M ⧸ Q →ₗ[A] M ⧸ P := Submodule.factor hPQ
  have hgp : g.range = p.ker := by
    ext y
    obtain ⟨x, rfl⟩ := Q.mkQ_surjective y
    change (∃ z : P, Q.mkQ z.val = Q.mkQ x) ↔ p (Q.mkQ x) = 0
    have hpx : p (Q.mkQ x) = 0 ↔ x ∈ P := Submodule.Quotient.mk_eq_zero P
    rw [hpx]
    refine ⟨?_, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rintro ⟨z, hz⟩
    have hk : z.val - x ∈ Q := (Submodule.Quotient.eq Q).mp hz
    simpa only [sub_sub_cancel] using P.sub_mem z.property (hPQ hk)
  exact isNoetherian_of_range_eq_ker g.range.subtype p (by simpa using hgp)

variable {A : Type*} [CommRing A] [Algebra A B]

private theorem noetherian_symbolic_quotient (hB : IsKrullDomainPred B) (P : HeightOne B)
    (hP : IsNoetherian A (B ⧸ P.val)) (n : ℕ) :
    IsNoetherian A (B ⧸ (symbolic P n).restrictScalars A) := by
  induction n with
  | zero =>
    have h : (symbolic P 0).restrictScalars A = ⊤ := by simp [symbolic]
    rw [h]
    infer_instance
  | succ n ih =>
    obtain ⟨f, hf⟩ := exists_layer_map hB P n
    have hn : IsNoetherian A (B ⧸ (symbolic P n).restrictScalars A) := ih
    let F : (symbolic P n).restrictScalars A →ₗ[A] B ⧸ P.val := f.restrictScalars A
    refine quotient_noetherian_step (P := (symbolic P n).restrictScalars A)
      (Q := (symbolic P (n + 1)).restrictScalars A)
      (fun _ hx => symbolic_succ_le P n hx) F ?_
    intro x
    exact hf ⟨x.val, x.property⟩

private theorem principal_eq_iInf_symbolic (hB : IsKrullDomainPred B) {c : B} (hc : c ≠ 0) :
    ∃ n : {P : HeightOne B // c ∈ P.val} → ℕ,
      Ideal.span {c} = ⨅ P, symbolic P.val (n P) := by
  classical
  have ex (P : {P : HeightOne B // c ∈ P.val}) :
      ∃ n, ∀ x : B, x ∈ symbolic P.val n ↔
        algebraMap B (Loc P.val) c ∣ algebraMap B (Loc P.val) x := by
    let Q := P.val
    let g := algebraMap B (Loc Q)
    let : IsDiscreteValuationRing (Loc Q) := hB.1 _ Q.property.1 Q.property.2
    obtain ⟨a, ha⟩ := exists_uniformizer hB Q
    have hc' := (map_ne_zero_iff g
      (IsLocalization.injective (Loc Q) Q.val.primeCompl_le_nonZeroDivisors)).2 hc
    obtain ⟨n, hn⟩ := associated_pow_irreducible hc' ha
    exact ⟨n, fun x => (symbolic_iff_dvd ha).trans ⟨hn.dvd.trans, hn.symm.dvd.trans⟩⟩
  choose n hn using ex
  refine ⟨n, Ideal.ext fun x => ?_⟩
  rw [Ideal.mem_span_singleton, Submodule.mem_iInf]
  constructor
  · intro hx P
    exact (hn P x).2 (map_dvd _ hx)
  · intro hx
    apply exists_of_local_dvd hB hc
    intro Q
    by_cases h : c ∈ Q.val
    · exact (hn ⟨Q, h⟩ x).1 (hx ⟨Q, h⟩)
    · exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ _ c).2 h).dvd

/-- A nonzero principal quotient of a Krull domain is Noetherian over the base if all
height-one sections are Noetherian over that base. -/
theorem noetherian_principal_quotient (hB : IsKrullDomainPred B)
    (h : ∀ P : Ideal B, P.IsPrime → P.height = 1 → IsNoetherian A (B ⧸ P))
    {c : B} (hc : c ≠ 0) :
    IsNoetherian A (B ⧸ (Ideal.span {c}).restrictScalars A) := by
  classical
  let T := {P : HeightOne B // c ∈ P.val}
  let e : T ↪ {P : Ideal B // P.IsPrime ∧ P.height = 1 ∧ c ∈ P} :=
    ⟨fun p => ⟨p.val.val, p.val.property.1, p.val.property.2, p.property⟩,
      fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : {P : Ideal B //
        P.IsPrime ∧ P.height = 1 ∧ c ∈ P} => z.val) he))⟩
  let : Finite {P : Ideal B // P.IsPrime ∧ P.height = 1 ∧ c ∈ P} :=
    (hB.2.2 c hc).to_subtype
  let : Finite T := Finite.of_injective e e.injective
  obtain ⟨n, hn⟩ := principal_eq_iInf_symbolic hB hc
  let J (P : T) := (symbolic P.val (n P)).restrictScalars A
  let I := (Ideal.span {c}).restrictScalars A
  let f : B →ₗ[A] ∀ P : T, B ⧸ J P := LinearMap.pi fun P => (J P).mkQ
  have hker : f.ker = I := by
    ext x
    rw [show f.ker = ⨅ P : T, J P by simp [f, LinearMap.ker_pi], Submodule.mem_iInf]
    change (∀ P : T, x ∈ symbolic P.val (n P)) ↔ x ∈ Ideal.span {c}
    rw [hn, Submodule.mem_iInf]
  let : ∀ P : T, IsNoetherian A (B ⧸ J P) := fun P =>
    noetherian_symbolic_quotient hB P.val (h _ P.val.property.1 P.val.property.2) (n P)
  let g := I.liftQ f hker.ge
  exact isNoetherian_of_injective g
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot I f hker.ge hker.le))

end DartLean.KrullSections
