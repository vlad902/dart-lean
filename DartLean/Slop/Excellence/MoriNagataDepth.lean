module

public import DartLean.Slop.Excellence.MoriNagataLocal
public import DartLean.Slop.Excellence.JapaneseCompletion

@[expose] public section

/-! # Local inputs to the Mori–Nagata theorem: locality and depth

Two facts about a Noetherian local domain `(A, 𝔪)` with completion `Â`, used to prove that the
normalization of a Noetherian domain is a Krull domain (`DartLean/Slop/Excellence/MoriNagataKrull.lean`):

* `isLocalRing_of_finite_of_isAdicComplete` — a domain `S` that is module-finite over a complete
  Noetherian local ring `R` is local.  (By Stacks [07N9](https://stacks.math.columbia.edu/tag/07N9),
  `S ≅ S ⊗_R R̂ ≅ ∏_{𝔫} Ŝ_𝔫`, and a domain has no nontrivial product decomposition.)  In
  particular the normalization `N_P` of `Â ⧸ P` is local.
* `maximalIdeal_mem_associatedPrimes_of_minimalPrimes` — if some minimal prime `P` of `Â` has
  `dim Â ⧸ P ≤ 1`, then `depth A ≤ 1`: `𝔪 ∈ Ass(A ⧸ xA)` for every nonzero `x ∈ 𝔪`.  This is the
  classical inequality `depth Â ≤ dim Â ⧸ P` for `P ∈ Ass Â`, descended along `A → Â`.
* `eq_bot_or_eq_maximalIdeal_of_isDiscreteValuationRing` — if `N_P` is a DVR then
  `dim Â ⧸ P ≤ 1` (going up along `Â ⧸ P ⊆ N_P`).
-/

namespace DartLean

universe u

open IsLocalRing
open scoped nonZeroDivisors

/-- **A module-finite domain over a complete Noetherian local ring is local.** -/
theorem isLocalRing_of_finite_of_isAdicComplete (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (S : Type u) [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] : IsLocalRing S := by
  classical
  have : IsNoetherianRing S := IsNoetherianRing.of_finite R S
  have hbij : Function.Bijective (algebraMap R (localCompletion R)) :=
    (AdicCompletion.of_bijective_iff (I := maximalIdeal R) (M := R)).mpr inferInstance
  let e₁ : localCompletion R ≃ₐ[R] R := (AlgEquiv.ofBijective (Algebra.ofId R _) hbij).symm
  let e : S ≃+* ∀ i : MaximalSpectrum S, localCompletion (Localization.AtPrime i.asIdeal) :=
    (((Algebra.TensorProduct.rid R R S).symm.toRingEquiv.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[R] S) e₁.symm).toRingEquiv)).trans
      (tensorEquivPi' R S).toRingEquiv
  have hne : ∀ k : MaximalSpectrum S,
      (Pi.single k 1 : ∀ k : MaximalSpectrum S,
        localCompletion (Localization.AtPrime k.asIdeal)) ≠ 0 :=
    fun k h' => (one_ne_zero : (1 : localCompletion (Localization.AtPrime k.asIdeal)) ≠ 0)
      (by simpa using congrFun h' k)
  have hsub : ∀ i j : MaximalSpectrum S, i = j := by
    intro i j
    by_contra hij
    have h0 : (Pi.single i 1 : ∀ k : MaximalSpectrum S,
        localCompletion (Localization.AtPrime k.asIdeal)) * Pi.single j 1 = 0 := by
      ext k
      by_cases hk : k = i
      · subst hk; simp [Ne.symm hij]
      · simp [hk]
    have := mul_eq_zero.mp (show e.symm (Pi.single i 1) * e.symm (Pi.single j 1) = 0 by
      rw [← map_mul, h0, map_zero])
    rcases this with h | h
    · exact hne i (e.symm.injective (h.trans (map_zero _).symm))
    · exact hne j (e.symm.injective (h.trans (map_zero _).symm))
  obtain ⟨M, hM⟩ := Ideal.exists_maximal S
  exact IsLocalRing.of_unique_max_ideal ⟨M, hM, fun N hN =>
    congrArg MaximalSpectrum.asIdeal (hsub ⟨N, hN⟩ ⟨M, hM⟩)⟩

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]

local notation "Â" => localCompletion A

/-- The normalization `N_P` of `Â ⧸ P` (`P` prime) is a local ring. -/
instance isLocalRing_integralClosure_quotient_localCompletion (P : Ideal Â) [P.IsPrime] :
    IsLocalRing (integralClosure (Â ⧸ P) (FractionRing (Â ⧸ P))) := by
  have : IsAdicComplete (maximalIdeal (Â ⧸ P)) (Â ⧸ P) := isAdicComplete_quotient P
  exact isLocalRing_of_finite_of_isAdicComplete (Â ⧸ P) _

omit [IsDomain A] in
/-- If the normalization of `Â ⧸ P` is a DVR, then `Â ⧸ P` has no primes besides `0` and `𝔪`. -/
theorem eq_bot_or_eq_maximalIdeal_of_isDiscreteValuationRing (P : Ideal Â) [P.IsPrime]
    [IsDiscreteValuationRing (integralClosure (Â ⧸ P) (FractionRing (Â ⧸ P)))]
    (Q : Ideal (Â ⧸ P)) [Q.IsPrime] : Q = ⊥ ∨ Q = maximalIdeal (Â ⧸ P) := by
  set N := integralClosure (Â ⧸ P) (FractionRing (Â ⧸ P))
  have hinj : Function.Injective (algebraMap (Â ⧸ P) N) := fun a b h =>
    IsFractionRing.injective (Â ⧸ P) (FractionRing (Â ⧸ P)) (congrArg Subtype.val h)
  obtain ⟨Q'', -, hQ'', hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal N)
    (by rw [Ideal.under, Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  by_cases h : Q'' = ⊥
  · left
    rw [← hQc, h, Ideal.under, Ideal.comap_bot_of_injective _ hinj]
  · right
    have hmax : Q''.IsMaximal := hQ''.isMaximal h
    have : (Q''.comap (algebraMap (Â ⧸ P) N)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ (fun x => Algebra.IsIntegral.isIntegral x)
        Q''
    rw [← hQc]
    exact IsLocalRing.eq_maximalIdeal this

/-- **`depth A ≤ dim Â ⧸ P`.**  If a minimal prime `P` of `Â` has `dim Â ⧸ P ≤ 1`, then
`𝔪 ∈ Ass(A ⧸ xA)` for every nonzero `x ∈ 𝔪`. -/
theorem maximalIdeal_mem_associatedPrimes_of_minimalPrimes (P : Ideal Â) [P.IsPrime]
    (hP : P ∈ minimalPrimes Â)
    (hdim : ∀ Q : Ideal (Â ⧸ P), Q.IsPrime → Q = ⊥ ∨ Q = maximalIdeal (Â ⧸ P))
    {x : A} (hx0 : x ≠ 0) (hxm : x ∈ maximalIdeal A) :
    maximalIdeal A ∈ associatedPrimes A (A ⧸ Ideal.span {x}) := by
  classical
  by_contra hm
  -- `c ∈ 𝔪` outside every associated prime of `A ⧸ xA`
  set 𝒜 := (associatedPrimes.finite A (A ⧸ Ideal.span {x})).toFinset with h𝒜
  obtain ⟨c, hcm, hcA⟩ : ∃ c ∈ maximalIdeal A,
      ∀ 𝔭 ∈ associatedPrimes A (A ⧸ Ideal.span {x}), c ∉ 𝔭 := by
    have key := (Ideal.subset_union_prime (s := 𝒜) (f := fun 𝔭 : Ideal A => 𝔭)
      (I := maximalIdeal A) ⊥ ⊥ fun 𝔭 h𝔭 _ _ =>
        IsAssociatedPrime.isPrime ((Set.Finite.mem_toFinset _).mp h𝔭)).not.mpr (by
      rintro ⟨𝔭, h𝔭, hle⟩
      have h𝔭' : 𝔭 ∈ associatedPrimes A (A ⧸ Ideal.span {x}) := (Set.Finite.mem_toFinset _).mp h𝔭
      have heq : 𝔭 = maximalIdeal A :=
        le_antisymm (IsLocalRing.le_maximalIdeal (IsAssociatedPrime.isPrime h𝔭').ne_top) hle
      exact hm (heq ▸ h𝔭'))
    rw [Set.not_subset] at key
    obtain ⟨c, hcm, hc⟩ := key
    refine ⟨c, hcm, fun 𝔭 h𝔭 hc𝔭 => hc ?_⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr h𝔭)) hc𝔭
  set X := algebraMap A Â x with hX
  set C := algebraMap A Â c with hC
  have hmapx : (Ideal.span {x}).map (algebraMap A Â) = Ideal.span {X} := by
    rw [Ideal.map_span, Set.image_singleton]
  -- `c` is regular on `Â ⧸ XÂ`
  have hreg : ∀ s : Â, C * s ∈ Ideal.span {X} → s ∈ Ideal.span {X} := by
    intro s hs
    rw [← hmapx] at hs ⊢
    exact mem_map_of_forall_mem_associatedPrimes _ s fun 𝔭 h𝔭 => ⟨c, hcA 𝔭 h𝔭, hs⟩
  -- `X` is regular on `Â`
  have hXnz : X ∈ Â⁰ :=
    algebraMap_mem_nonZeroDivisors_of_flat ⟨x, mem_nonZeroDivisors_of_ne_zero hx0⟩
  have hXm : X ∈ maximalIdeal Â := map_nonunit (algebraMap A Â) x hxm
  have hCm : C ∈ maximalIdeal Â := map_nonunit (algebraMap A Â) c hcm
  -- `P` is an associated prime of `Â`: `P = ann z`
  have hPass : P ∈ associatedPrimes Â Â := by
    apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes Â Â
    rw [Module.annihilator_eq_bot.mpr inferInstance]
    exact hP
  obtain ⟨-, z, hz⟩ := (isAssociatedPrime_iff (R := Â) (M := Â)).mp hPass
  have hmemP : ∀ r : Â, r ∈ P ↔ r * z = 0 := fun r => by
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
  have hz0 : z ≠ 0 := fun h => (inferInstance : P.IsPrime).ne_top (by
    rw [eq_top_iff]; intro r _; rw [hmemP, h, mul_zero])
  -- write `z = X^m z'` with `z' ∉ XÂ`
  have hne : Ideal.span {X} ≠ ⊤ := fun h =>
    (Ideal.span_singleton_eq_top.mp h |> fun hu => (IsLocalRing.mem_maximalIdeal _).mp hXm hu)
  have hex : ∃ n, z ∉ Ideal.span {X} ^ n := by
    by_contra H
    push Not at H
    have : z ∈ ⨅ n, Ideal.span {X} ^ n := Submodule.mem_iInf _ |>.mpr H
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hne] at this
    exact hz0 this
  set n := Nat.find hex with hn
  have hn0 : n ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hn, h0, pow_zero, Ideal.one_eq_top] at this
    exact this Submodule.mem_top
  obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hzm : z ∈ Ideal.span {X} ^ m := by
    have := Nat.find_min hex (show m < n by omega)
    push Not at this
    exact this
  have hzm1 : z ∉ Ideal.span {X} ^ (m + 1) := by
    have := Nat.find_spec hex
    rwa [← hn, hm'] at this
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hzm
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hzm1
  obtain ⟨z', rfl⟩ := hzm
  have hz'X : z' ∉ Ideal.span {X} := by
    rw [Ideal.mem_span_singleton]
    rintro ⟨w, rfl⟩
    exact hzm1 ⟨w, by ring⟩
  have hXm_nz : X ^ m ∈ Â⁰ := pow_mem hXnz m
  have hmemP' : ∀ r : Â, r ∈ P ↔ r * z' = 0 := fun r => by
    rw [hmemP, show r * (X ^ m * z') = X ^ m * (r * z') by ring,
      mul_left_mem_nonZeroDivisors_eq_zero_iff hXm_nz]
  -- an associated prime `Q ⊇ P + XÂ` of `Â ⧸ XÂ`
  have hz'bar : Ideal.Quotient.mk (Ideal.span {X}) z' ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨Q, hQ, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing Â
    (Ideal.Quotient.mk (Ideal.span {X}) z') hz'bar
  have hQp : Q.IsPrime := hQ.isPrime
  have hmemQ : ∀ r : Â, r * z' ∈ Ideal.span {X} → r ∈ Q := fun r hr => hle (by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hr)
  have hPQ : P ≤ Q := fun r hr => hmemQ r (by rw [(hmemP' r).mp hr]; exact Ideal.zero_mem _)
  have hXQ : X ∈ Q := hmemQ X (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self X))
  have hCQ : C ∉ Q := by
    obtain ⟨-, w, hw⟩ := (isAssociatedPrime_iff (R := Â) (M := Â ⧸ Ideal.span {X})).mp hQ
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    intro hCQ
    rw [hw, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hCQ
    have hwX := hreg w hCQ
    have : Q = ⊤ := by
      rw [eq_top_iff]; intro r _
      rw [hw, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ hwX
    exact hQp.ne_top this
  have hXP : X ∉ P := fun h => by
    have h0 : z' = 0 := (mul_left_mem_nonZeroDivisors_eq_zero_iff hXnz).mp ((hmemP' X).mp h)
    exact hz'X (h0 ▸ Ideal.zero_mem _)
  -- `Q ⧸ P` is a prime of `Â ⧸ P` strictly between `0` and `𝔪`
  have hker : RingHom.ker (Ideal.Quotient.mk P) ≤ Q := by
    rw [Ideal.mk_ker]; exact hPQ
  have hQ'p : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  rcases hdim _ hQ'p with h | h
  · have : Ideal.Quotient.mk P X ∈ Q.map (Ideal.Quotient.mk P) :=
      (Ideal.mem_quotient_iff_mem hPQ).mpr hXQ
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hXP this
  · have hloc : IsLocalHom (Ideal.Quotient.mk P) :=
      IsLocalHom.of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    have : Ideal.Quotient.mk P C ∈ Q.map (Ideal.Quotient.mk P) := by
      rw [h]; exact map_nonunit (Ideal.Quotient.mk P) C hCm
    exact hCQ ((Ideal.mem_quotient_iff_mem hPQ).mp this)

end DartLean
