module

public import DartLean.Slop.CommutativeAlgebra.KrullValuationFamily

@[expose] public section

/-! # Nishimura's theorem: a Krull domain with Noetherian height-one quotients is Noetherian

J. Nishimura (quoted in J. Marot, *Sur les anneaux universellement japonais*, Bull. SMF **103**
(1975) 103–111, footnote (1) on p. 104): *if `D` is a Krull domain such that `D ⧸ P` is Noetherian
for every height-one prime `P`, then `D` is Noetherian.*

Proof.  For `0 ≠ a ∈ D`, `aD = ⋂ᵢ P_i^{(n_i)}` over the finitely many height-one primes containing
`a`, so `D ⧸ aD ↪ ∏ᵢ D ⧸ P_i^{(n_i)}`.  Each `D ⧸ P^{(n)}` is filtered by the
`P^{(k)} ⧸ P^{(k+1)}`, and `P^{(k)} ⧸ P^{(k+1)} ↪ D ⧸ P` via `y ↦ s y / t`, where `v_P(t) = k`
and `s ∉ P` has `v_Q(s) ≥ v_Q(t)` at the other height-one primes `Q ∋ t` (chosen in `Q ∖ P`).
Hence `D ⧸ aD` is a Noetherian `D`-module, and every nonzero ideal `J ∋ a` is finitely generated.

The argument is written for an arbitrary finite-character defining family of valuations
(`KrullFam.IsKrullFamily`) with pairwise incomparable centers (`isNoetherianRing_of_isKrullFamily`)
and then specialised to the height-one primes of a Krull domain
(`isNoetherianRing_of_isKrullDomainPred`), via the family `DVRVal.val` of `ℕ`-valued valuations
of the DVRs `D_P` (`isKrullFamily_heightOne`).
-/

universe u

namespace DartLean

/-! ### `ℕ`-valued valuations from a DVR -/

namespace DVRVal

open IsDiscreteValuationRing

variable {D V : Type*} [CommRing D] [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  (f : D →+* V)

/-- The `ℕ`-valued valuation `y ↦ v_V(f y)` (junk value `0` at elements mapping to `0`). -/
noncomputable def val (y : D) : ℕ := (addVal V (f y)).toNat

theorem addVal_eq {y : D} (hy : f y ≠ 0) : addVal V (f y) = (val f y : ℕ∞) :=
  (ENat.natCast_toNat ((addVal_eq_top_iff).not.mpr hy)).symm

theorem val_mul {a b : D} (ha : f a ≠ 0) (hb : f b ≠ 0) : val f (a * b) = val f a + val f b := by
  have hab : f (a * b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero ha hb
  have h := addVal_mul (R := V) (a := f a) (b := f b)
  rw [← map_mul, addVal_eq f hab, addVal_eq f ha, addVal_eq f hb] at h
  exact_mod_cast h

theorem val_add {a b : D} (ha : f a ≠ 0) (hb : f b ≠ 0) (hab : f (a + b) ≠ 0) :
    min (val f a) (val f b) ≤ val f (a + b) := by
  have h := addVal_add (R := V) (a := f a) (b := f b)
  rw [← map_add, addVal_eq f hab, addVal_eq f ha, addVal_eq f hb,
    ← (Nat.mono_cast (α := ℕ∞)).map_min] at h
  exact_mod_cast h

theorem val_le_iff_dvd {a b : D} (ha : f a ≠ 0) (hb : f b ≠ 0) :
    val f b ≤ val f a ↔ f b ∣ f a := by
  rw [← addVal_le_iff_dvd, addVal_eq f ha, addVal_eq f hb]
  exact_mod_cast Iff.rfl

theorem val_eq_zero_iff {a : D} (ha : f a ≠ 0) : val f a = 0 ↔ IsUnit (f a) := by
  rw [← addVal_eq_zero_iff, addVal_eq f ha]
  exact_mod_cast Iff.rfl

end DVRVal

namespace KrullFam

variable {A : Type u} [CommRing A] [IsDomain A] {ι : Type*} {v : ι → A → ℕ}
  (hv : IsKrullFamily v)

/-! ### Symbolic-power ideals of a valuation -/

/-- The ideal `{y | v i y ≥ k}` (together with `0`). -/
def vIdeal (i : ι) (k : ℕ) : Ideal A where
  carrier := {y | y = 0 ∨ k ≤ v i y}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    by_cases hab : a + b = 0
    · exact Or.inl hab
    refine Or.inr ?_
    have := hv.v_add i ha0 hb0 hab
    have h1 := ha.resolve_left ha0
    have h2 := hb.resolve_left hb0
    change k ≤ v i (a + b)
    omega
  smul_mem' := by
    intro c a ha
    by_cases ha0 : a = 0
    · subst ha0; simp
    by_cases hc0 : c = 0
    · subst hc0; simp
    refine Or.inr ?_
    have h1 := ha.resolve_left ha0
    change k ≤ v i (c * a)
    rw [hv.v_mul i hc0 ha0]; omega

omit [IsDomain A] in
theorem mem_vIdeal_iff {i : ι} {k : ℕ} {y : A} (hy : y ≠ 0) : y ∈ vIdeal hv i k ↔ k ≤ v i y := by
  change y = 0 ∨ k ≤ v i y ↔ _
  simp [hy]

omit [IsDomain A] in
theorem vIdeal_zero (i : ι) : vIdeal hv i 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ => Or.inr (Nat.zero_le _)

/-! ### Noetherian quotients -/

omit [IsDomain A] in
/-- If `N₂ ≤ N₁`, `M ⧸ N₁` is Noetherian, and `N₁ ⧸ N₂` embeds (via `ψ`) into a Noetherian module,
then `M ⧸ N₂` is Noetherian. -/
theorem isNoetherian_quotient_of_le {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [IsNoetherian R P] (N₁ N₂ : Submodule R M) (h : N₂ ≤ N₁)
    [IsNoetherian R (M ⧸ N₁)] (ψ : N₁ →ₗ[R] P) (hψ : LinearMap.ker ψ = N₂.comap N₁.subtype) :
    IsNoetherian R (M ⧸ N₂) := by
  have : IsNoetherian R (N₁ ⧸ LinearMap.ker ψ) :=
    isNoetherian_of_linearEquiv (ψ.quotKerEquivRange).symm
  let f : (N₁ ⧸ LinearMap.ker ψ) →ₗ[R] M ⧸ N₂ :=
    (LinearMap.ker ψ).liftQ (N₂.mkQ.comp N₁.subtype) (by
      rw [hψ]; intro x hx
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx)
  let g : (M ⧸ N₂) →ₗ[R] M ⧸ N₁ := N₂.mapQ N₁ LinearMap.id h
  refine isNoetherian_of_range_eq_ker f g ?_
  ext z
  obtain ⟨z, rfl⟩ := N₂.mkQ_surjective z
  simp only [LinearMap.mem_range, LinearMap.mem_ker, g, Submodule.mkQ_apply,
    Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := (LinearMap.ker ψ).mkQ_surjective w
    have hw' : (N₂.mkQ) (w : M) = N₂.mkQ z := hw
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hw'
    have : z = (w : M) - ((w : M) - z) := by abel
    rw [this]
    exact N₁.sub_mem w.property (h hw')
  · intro hz
    exact ⟨(LinearMap.ker ψ).mkQ ⟨z, hz⟩, rfl⟩

omit [IsDomain A] in
/-- A Noetherian quotient ring is a Noetherian module over the base. -/
theorem isNoetherian_quotient_of_isNoetherianRing (c : Ideal A) [IsNoetherianRing (A ⧸ c)] :
    IsNoetherian A (A ⧸ c) := by
  have hs : Function.Surjective (algebraMap A (A ⧸ c)) := Ideal.Quotient.mk_surjective
  refine ⟨fun N => ?_⟩
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (R := A ⧸ c)
    (Submodule.span (A ⧸ c) (N : Set (A ⧸ c)))
  refine ⟨t, ?_⟩
  have h1 := Submodule.restrictScalars_span A (A ⧸ c) hs (t : Set (A ⧸ c))
  have h2 := Submodule.restrictScalars_span A (A ⧸ c) hs (N : Set (A ⧸ c))
  rw [← h1, ht, h2, Submodule.span_eq]

variable (hinc : ∀ i j, center hv i ≤ center hv j → i = j)
  (hN : ∀ i, IsNoetherianRing (A ⧸ center hv i))
include hinc hN

omit hN in
/-- An element `s ∉ center i` with `v j t ≤ v j s` at every other index `j`. -/
theorem exists_notMem_center_le (i : ι) {t : A} (ht : t ≠ 0) :
    ∃ s ∉ center hv i, s ≠ 0 ∧ ∀ j ≠ i, v j t ≤ v j s := by
  classical
  set F := (hv.finite ht).toFinset with hF
  have hex : ∀ j, j ≠ i → ∃ x ∈ center hv j, x ∉ center hv i := fun j hj ↦
    IsConcreteLE.not_le_iff_exists.mp fun hle => hj (hinc j i hle)
  let q : ι → A := fun j ↦ if hj : j ≠ i then (hex j hj).choose else 1
  have hq_notMem : ∀ j, q j ∉ center hv i := by
    intro j
    by_cases hj : j ≠ i
    · simp only [q, hj, ne_eq, not_false_eq_true, dite_true]; exact (hex j hj).choose_spec.2
    · simp only [q, hj, dite_false]; exact one_notMem_of_isPrime _
  have hq0 : ∀ j, q j ≠ 0 := fun j h ↦ hq_notMem j (h ▸ (center hv i).zero_mem)
  set s := ∏ j ∈ F, q j ^ v j t with hs
  have hs_notMem : s ∉ center hv i := by
    rw [hs]
    intro hmem
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact hq_notMem j ((center_isPrime hv i).mem_of_pow_mem _ hj)
  have hs0 : s ≠ 0 := fun h ↦ hs_notMem (h ▸ (center hv i).zero_mem)
  refine ⟨s, hs_notMem, hs0, fun j hji => ?_⟩
  by_cases hjt : v j t = 0
  · rw [hjt]; exact Nat.zero_le _
  have hjF : j ∈ F := by rw [hF, Set.Finite.mem_toFinset]; exact hjt
  have hqj : q j ∈ center hv j := by
    simp only [q, hji, ne_eq, not_false_eq_true, dite_true]; exact (hex j hji).choose_spec.1
  have hvq : 1 ≤ v j (q j) := (mem_center_iff hv (hq0 j)).mp hqj
  have hsplit : s = q j ^ v j t * ∏ l ∈ F.erase j, q l ^ v l t := by
    rw [hs, Finset.mul_prod_erase F (fun l ↦ q l ^ v l t) hjF]
  have hrest0 : ∏ l ∈ F.erase j, q l ^ v l t ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ pow_ne_zero _ (hq0 l)
  have h1 : v j (q j ^ v j t) ≤ v j s := by
    rw [hsplit]; exact hv.le_v_mul_left j (pow_ne_zero _ (hq0 j)) hrest0
  rw [hv.v_pow j (hq0 j)] at h1
  have h2 : v j t ≤ v j t * v j (q j) := Nat.le_mul_of_pos_right _ hvq
  omega

/-- `A ⧸ {v i ≥ n}` is a Noetherian `A`-module. -/
theorem isNoetherian_quotient_vIdeal (i : ι) (n : ℕ) : IsNoetherian A (A ⧸ vIdeal hv i n) := by
  induction n with
  | zero =>
    rw [vIdeal_zero]
    infer_instance
  | succ n ih =>
    have hle : vIdeal hv i (n + 1) ≤ vIdeal hv i n := by
      intro y hy
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      rw [mem_vIdeal_iff hv hy0] at hy ⊢
      omega
    by_cases hex : ∃ t : A, t ≠ 0 ∧ v i t = n
    · obtain ⟨t, ht0, htn⟩ := hex
      obtain ⟨s, hs, hs0, hsj⟩ := exists_notMem_center_le hv hinc i ht0
      have hvs : v i s = 0 := v_eq_zero_of_notMem hv hs
      -- `t ∣ s y` for `y ∈ vIdeal i n`
      have hdvd : ∀ y ∈ vIdeal hv i n, s * y ∈ Ideal.span {t} := by
        intro y hy
        by_cases hy0 : y = 0
        · rw [hy0, mul_zero]; exact Ideal.zero_mem _
        rw [Ideal.mem_span_singleton]
        refine hv.dvd (mul_ne_zero hs0 hy0) ht0 fun j => ?_
        rw [hv.v_mul j hs0 hy0]
        by_cases hji : j = i
        · subst hji
          have := (mem_vIdeal_iff hv hy0).mp hy
          omega
        · have := hsj j hji
          omega
      let e : A ≃ₗ[A] Ideal.span {t} := LinearEquiv.toSpanNonzeroSingleton A A t ht0
      let μ : vIdeal hv i n →ₗ[A] Ideal.span {t} :=
        ((LinearMap.mulLeft A s).comp (vIdeal hv i n).subtype).codRestrict (Ideal.span {t})
          fun y => hdvd y y.property
      let ψ : vIdeal hv i n →ₗ[A] A ⧸ center hv i :=
        (Ideal.Quotient.mkₐ A (center hv i)).toLinearMap.comp (e.symm.toLinearMap.comp μ)
      have he : ∀ z : A, ((e z : Ideal.span {t}) : A) = z * t := fun z => by
        simp [e, LinearEquiv.toSpanNonzeroSingleton, smul_eq_mul]
      have : IsNoetherian A (A ⧸ center hv i) := isNoetherian_quotient_of_isNoetherianRing _
      refine isNoetherian_quotient_of_le (vIdeal hv i n) (vIdeal hv i (n + 1)) hle ψ ?_
      ext y
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
      set z := e.symm (μ y) with hz
      have hzt : z * t = s * (y : A) := by
        rw [← he, hz, LinearEquiv.apply_symm_apply]
        rfl
      change Ideal.Quotient.mk (center hv i) z = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
      by_cases hy0 : (y : A) = 0
      · have : z = 0 := by
          rw [hy0, mul_zero] at hzt
          exact (mul_eq_zero.mp hzt).resolve_right ht0
        rw [this, hy0]
        exact ⟨fun _ => Ideal.zero_mem _, fun _ => Ideal.zero_mem _⟩
      have hz0 : z ≠ 0 := by
        rintro h0
        rw [h0, zero_mul] at hzt
        exact (mul_ne_zero hs0 hy0) hzt.symm
      have hv' := congrArg (v i) hzt
      rw [hv.v_mul i hz0 ht0, hv.v_mul i hs0 hy0, hvs, htn] at hv'
      rw [mem_center_iff hv hz0, mem_vIdeal_iff hv hy0]
      omega
    · push Not at hex
      have heq : vIdeal hv i (n + 1) = vIdeal hv i n := by
        refine le_antisymm hle fun y hy => ?_
        by_cases hy0 : y = 0
        · exact Or.inl hy0
        rw [mem_vIdeal_iff hv hy0] at hy ⊢
        have := hex y hy0
        omega
      rw [heq]
      exact ih

/-- `A ⧸ aA` is a Noetherian `A`-module for `a ≠ 0`. -/
theorem isNoetherian_quotient_span_singleton {a : A} (ha : a ≠ 0) :
    IsNoetherian A (A ⧸ Ideal.span {a}) := by
  classical
  set F := (hv.finite ha).toFinset with hF
  have hNi : ∀ j : F, IsNoetherian A (A ⧸ vIdeal hv j.val (v j.val a)) := fun j =>
    isNoetherian_quotient_vIdeal hv hinc hN j.val _
  let Φ : A →ₗ[A] ∀ j : F, A ⧸ vIdeal hv j.val (v j.val a) :=
    LinearMap.pi fun j => (vIdeal hv j.val (v j.val a)).mkQ
  have hker : LinearMap.ker Φ ≤ Ideal.span {a} := by
    intro y hy
    rw [Ideal.mem_span_singleton]
    by_cases hy0 : y = 0
    · rw [hy0]; exact dvd_zero a
    refine hv.dvd hy0 ha fun j => ?_
    by_cases hjF : j ∈ F
    · have := congrFun (LinearMap.mem_ker.mp hy) ⟨j, hjF⟩
      simp only [Φ, LinearMap.pi_apply, Submodule.mkQ_apply, Pi.zero_apply,
        Submodule.Quotient.mk_eq_zero] at this
      exact (mem_vIdeal_iff hv hy0).mp this
    · have : v j a = 0 := by
        by_contra h
        exact hjF (by rw [hF, Set.Finite.mem_toFinset]; exact h)
      rw [this]; exact Nat.zero_le _
  have hle : Ideal.span {a} ≤ LinearMap.ker Φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change Φ a = 0
    funext j
    simp only [Φ, LinearMap.pi_apply, Submodule.mkQ_apply, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero]
    exact (mem_vIdeal_iff hv ha).mpr le_rfl
  exact isNoetherian_of_injective ((Ideal.span {a}).liftQ Φ hle)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hker))

/-- **Nishimura's theorem, family form.**  A domain with a finite-character defining family of
`ℕ`-valued valuations whose centers are pairwise incomparable and have Noetherian quotients is
Noetherian. -/
theorem isNoetherianRing_of_isKrullFamily : IsNoetherianRing A := by
  refine ⟨fun J => ?_⟩
  by_cases hJ : J = ⊥
  · rw [hJ]; exact Submodule.fg_bot
  obtain ⟨a, haJ, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have := isNoetherian_quotient_span_singleton hv hinc hN ha
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (Ideal.span {a}).mkQ
    (IsNoetherian.noetherian _) ?_
  rw [Submodule.ker_mkQ, inf_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr haJ)]
  exact ⟨{a}, by simp⟩

end KrullFam

/-! ### The height-one family of a Krull domain -/

namespace Nishimura

open KrullFam

variable {D : Type u} [CommRing D] [IsDomain D]

/-- The height-one primes of `D`. -/
abbrev HtOne (D : Type u) [CommRing D] : Type u := {P : Ideal D // P.IsPrime ∧ P.height = 1}

/-- The valuation of the DVR `D_P` at a height-one prime of a Krull domain. -/
noncomputable def kval (hK : IsKrullDomainPred D) (P : HtOne D) (y : D) : ℕ :=
  letI := P.property.1
  letI := hK.1 P.val P.property.1 P.property.2
  DVRVal.val (algebraMap D (Localization.AtPrime P.val)) y

variable (hK : IsKrullDomainPred D)

theorem algebraMap_ne_zero (P : Ideal D) [P.IsPrime] {y : D} (hy : y ≠ 0) :
    algebraMap D (Localization.AtPrime P) y ≠ 0 :=
  fun h => hy (IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
    (by rw [h, map_zero]))

theorem kval_eq_zero_iff (P : HtOne D) {y : D} (hy : y ≠ 0) : kval hK P y = 0 ↔ y ∉ P.val := by
  obtain ⟨P, hP, hht⟩ := P
  have := hK.1 P hP hht
  change DVRVal.val (algebraMap D (Localization.AtPrime P)) y = 0 ↔ _
  rw [DVRVal.val_eq_zero_iff _ (algebraMap_ne_zero P hy),
    IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P]
  rfl

/-- The height-one valuations of a Krull domain form a finite-character defining family. -/
theorem isKrullFamily_heightOne : IsKrullFamily (kval hK) where
  v_mul := by
    rintro ⟨P, hP, hht⟩ a b ha hb
    have := hK.1 P hP hht
    exact DVRVal.val_mul _ (algebraMap_ne_zero P ha) (algebraMap_ne_zero P hb)
  v_add := by
    rintro ⟨P, hP, hht⟩ a b ha hb hab
    have := hK.1 P hP hht
    exact DVRVal.val_add _ (algebraMap_ne_zero P ha) (algebraMap_ne_zero P hb)
      (algebraMap_ne_zero P hab)
  finite := by
    intro a ha
    refine ((hK.2.2 a ha).preimage Subtype.val_injective.injOn).subset fun P hP => ?_
    refine ⟨P.property.1, P.property.2, ?_⟩
    by_contra h
    exact hP ((kval_eq_zero_iff hK P ha).mpr h)
  dvd := by
    intro a b ha hb h
    obtain ⟨r, hr⟩ := hK.2.1 (algebraMap D (FractionRing D) a / algebraMap D (FractionRing D) b)
      fun P hP hht => by
        have := hK.1 P hP hht
        have hdvd := (DVRVal.val_le_iff_dvd _ (algebraMap_ne_zero P ha)
          (algebraMap_ne_zero P hb)).mp (h ⟨P, hP, hht⟩)
        obtain ⟨z, hz⟩ := hdvd
        obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
        have hcs : a * s = b * c := by
          apply IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
          rw [map_mul, map_mul, hz, mul_assoc, IsLocalization.mk'_spec]
        refine ⟨c, s, s.property, ?_⟩
        have hb' : algebraMap D (FractionRing D) b ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective D _)).mpr hb
        field_simp
        rw [← map_mul, ← map_mul, hcs, mul_comm]
    refine ⟨r, IsFractionRing.injective D (FractionRing D) ?_⟩
    have hb' : algebraMap D (FractionRing D) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D _)).mpr hb
    rw [map_mul, hr]
    field_simp

theorem center_heightOne (P : HtOne D) : center (isKrullFamily_heightOne hK) P = P.val := by
  ext y
  by_cases hy : y = 0
  · simp only [hy, Submodule.zero_mem]
  rw [mem_center_iff _ hy, Nat.pos_iff_ne_zero, Ne, kval_eq_zero_iff hK P hy, not_not]

/-- **Nishimura's theorem.**  A Krull domain `D` such that `D ⧸ P` is Noetherian for every
height-one prime `P` is Noetherian. -/
theorem isNoetherianRing_of_isKrullDomainPred (hK : IsKrullDomainPred D)
    (hN : ∀ P : Ideal D, P.IsPrime → P.height = 1 → IsNoetherianRing (D ⧸ P)) :
    IsNoetherianRing D := by
  refine isNoetherianRing_of_isKrullFamily (isKrullFamily_heightOne hK) ?_ ?_
  · intro P Q hle
    rw [center_heightOne, center_heightOne] at hle
    obtain ⟨P, hP, hPh⟩ := P
    obtain ⟨Q, hQ, hQh⟩ := Q
    apply Subtype.ext
    change P = Q
    by_contra hne
    have : P = ⊥ := eq_bot_of_lt_of_height_eq_one hQh (lt_of_le_of_ne hle hne)
    rw [this, Ideal.height_bot] at hPh
    exact zero_ne_one hPh
  · intro P
    rw [center_heightOne]
    exact hN P.val P.property.1 P.property.2

end Nishimura

end DartLean
