module

public import DartLean.Slop.CommutativeAlgebra.RegularLocalUFD
public import Mathlib.RingTheory.PicardGroup
public import MathlibPRs.PR46236.RingTheory.CompleteIntersection.Basic

@[expose] public section

open IsLocalRing RingTheory.Sequence
open scoped Pointwise

namespace DartLean

/-! # Local rings of dimension one, depth one and embedding dimension two are complete intersections

Let `R` be a Noetherian local ring with `dim R = 1`, `μ(𝔪) = 2` and a nonzerodivisor `x ∈ 𝔪` (for
instance a domain).  By Cohen, `R̂ = S ⧸ I` with
`S` regular local, `I ⊆ 𝔪_S²`, so `dim S = μ(𝔪_S) = 2` and `I ≠ 0`.  The element `x` is a
nonzerodivisor on `R̂` (flatness), so `S ⧸ I` has depth `≥ 1`.  In the regular local (hence
factorial) ring `S` this forces `I` to be principal: write `I = g J` with `g` the gcd of a
generating set; every prime containing `J` other than `𝔪_S` would be a height-one prime `(p)` with
`p ∣ g/g`, so `J` is `𝔪_S`-primary unless `J = S`, and an `𝔪_S`-primary `J ≠ S` would give an
element of `S ⧸ I` killed by `𝔪_S`.  So `R̂ = S ⧸ (g)` with `g` a nonzerodivisor: `R` is a complete
intersection (`isCompleteIntersectionLocalRing_iff`). -/

namespace CIDimOne

/-- In a two-dimensional regular local ring, an ideal `I ≠ 0` such that some `t ∈ 𝔪` is a
nonzerodivisor modulo `I` is principal. -/
theorem exists_eq_span_singleton {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 2) (I : Ideal S) (hI0 : I ≠ ⊥) {t : S}
    (ht : t ∈ maximalIdeal S) (hreg : ∀ z, t * z ∈ I → z ∈ I) :
    ∃ g : S, I = Ideal.span {g} := by
  classical
  have : IsDomain S := isDomain_of_isRegularLocalRing S
  have : UniqueFactorizationMonoid S := uniqueFactorizationMonoid_of_isRegularLocalRing S
  let _ : StrongNormalizationMonoid S := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : NormalizedGCDMonoid S := UniqueFactorizationMonoid.toNormalizedGCDMonoid S
  obtain ⟨G, hG⟩ := I.fg_of_isNoetherianRing
  set g : S := G.gcd id
  have hgdvd : ∀ x ∈ I, g ∣ x := by
    intro x hx
    rw [← hG] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Finset.gcd_dvd hx
    | zero => exact dvd_zero _
    | add x y _ _ hx hy => exact dvd_add hx hy
    | smul r x _ hx => exact Dvd.dvd.mul_left hx r
  have hg0 : g ≠ 0 := by
    intro h0
    apply hI0
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨c, rfl⟩ := hgdvd x hx
    rw [h0, zero_mul]; exact Ideal.zero_mem _
  set J : Ideal S := Submodule.comap (LinearMap.mulLeft S g) I
  have hmemJ : ∀ y, y ∈ J ↔ g * y ∈ I := fun y => Iff.rfl
  suffices hJ : J = ⊤ by
    refine ⟨g, le_antisymm ?_ ?_⟩
    · intro x hx
      exact Ideal.mem_span_singleton.mpr (hgdvd x hx)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have : (1 : S) ∈ J := hJ ▸ Submodule.mem_top
      simpa using (hmemJ 1).mp this
  by_contra hJtop
  -- every prime containing `J` is `𝔪`
  have hJ0 : J ≠ ⊥ := by
    intro hb
    apply hI0
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨c, rfl⟩ := hgdvd x hx
    have : c ∈ J := (hmemJ c).mpr hx
    rw [hb, Ideal.mem_bot] at this
    rw [this, mul_zero]; exact Ideal.zero_mem _
  have hprimes : ∀ P : Ideal S, J ≤ P → P.IsPrime → P = maximalIdeal S := by
    intro P hJP hP
    by_contra hPm
    have hPlt : P < maximalIdeal S := lt_of_le_of_ne (le_maximalIdeal hP.ne_top) hPm
    have hP0 : P ≠ ⊥ := fun h => hJ0 (le_bot_iff.mp (h ▸ hJP))
    obtain ⟨p, hpP, hp⟩ := hP.exists_mem_prime_of_ne_bot hP0
    have hpprime : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    have hspan_le : Ideal.span {p} ≤ P := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hpP
    have hPeq : Ideal.span {p} = P := by
      by_contra hne
      have hlt : Ideal.span {p} < P := lt_of_le_of_ne hspan_le hne
      have h0lt : (⊥ : Ideal S) < Ideal.span {p} := by
        rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]; exact hp.ne_zero
      have h1 := Ideal.height_add_one_le_of_lt_of_isPrime h0lt
      have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hPlt
      have h4 := (maximalIdeal S).height_le_ringKrullDim_of_isPrime
      rw [hdim] at h4
      have e1 : (1 : ℕ∞) ≤ (Ideal.span {p}).height := by simpa using h1
      have e2 : (1 : ℕ∞) + 1 ≤ P.height := le_trans (by gcongr) h2
      have e3 : (1 : ℕ∞) + 1 + 1 ≤ (maximalIdeal S).height := le_trans (by gcongr) h3
      have : (((1 : ℕ∞) + 1 + 1 : ℕ∞) : WithBot ℕ∞) ≤ 2 := le_trans (WithBot.coe_le_coe.mpr e3) h4
      exact absurd this (by decide)
    -- `p` divides every element of `J`, hence `p g ∣ g`
    have hpJ : ∀ y ∈ J, p ∣ y := fun y hy => by
      have : y ∈ Ideal.span {p} := hPeq ▸ hJP hy
      exact Ideal.mem_span_singleton.mp this
    have hpg : p * g ∣ g := by
      refine Finset.dvd_gcd fun x hx => ?_
      have hxI : x ∈ I := hG ▸ Submodule.subset_span hx
      obtain ⟨c, rfl⟩ := hgdvd x hxI
      obtain ⟨d, hd⟩ := hpJ c ((hmemJ c).mpr hxI)
      exact ⟨d, by simp only [id]; rw [hd]; ring⟩
    obtain ⟨c, hc⟩ := hpg
    have : p * c = 1 := by
      have h := hc
      rw [mul_assoc, mul_comm, mul_assoc] at h
      have := mul_left_cancel₀ hg0 (h.symm.trans (mul_one g).symm)
      rw [mul_comm] at this
      exact this
    exact hp.not_isUnit (IsUnit.of_mul_eq_one c this)
  -- so `J` is `𝔪`-primary
  have hrad : maximalIdeal S ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hJP, hP⟩ => ?_
    rw [hprimes P hJP hP]
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (maximalIdeal S).fg_of_isNoetherianRing
  have hex : ∃ k, maximalIdeal S ^ k ≤ J := ⟨k, hk⟩
  set k₀ := Nat.find hex
  have hk₀ : maximalIdeal S ^ k₀ ≤ J := Nat.find_spec hex
  have hk₀0 : k₀ ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Ideal.one_eq_top] at hk₀
    exact hJtop (top_le_iff.mp hk₀)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk₀0
  have hnot : ¬ maximalIdeal S ^ j ≤ J := Nat.find_min hex (show j < k₀ by omega)
  obtain ⟨y, hy, hyJ⟩ := Set.not_subset.mp hnot
  refine hyJ ((hmemJ y).mpr (hreg _ ?_))
  have hty : t * y ∈ J := hk₀ (by
    rw [hj, pow_succ']; exact Ideal.mul_mem_mul ht hy)
  have := (hmemJ _).mp hty
  rwa [mul_left_comm] at this

/-- **A one-dimensional Noetherian local ring of depth `≥ 1` with `μ(𝔪) = 2` is a complete
intersection**: the hypothesis is a nonzerodivisor `x ∈ 𝔪`. -/
theorem isCompleteIntersectionLocalRing_of_dim_one_of_mem_nonZeroDivisors {R : Type u}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (hdim : ringKrullDim R = 1)
    (hμ : (maximalIdeal R).spanFinrank = 2) {x : R} (hxm : x ∈ maximalIdeal R)
    (hxnzd : x ∈ nonZeroDivisors R) : IsCompleteIntersectionLocalRing R := by
  obtain ⟨S, _, hS, f, hsurj, hker⟩ := exist_isRegularLocalRing_surjective_adicCompletion_ker_le R
  have hμS : (maximalIdeal S).spanFinrank = 2 := by
    rw [← spanFinrank_eq_of_surjective_of_ker_le f hsurj hker,
      AdicCompletion.spanFinrank_maximalIdeal_eq, hμ]
  have hdimS : ringKrullDim S = 2 := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hμS]; rfl
  have hdimC : ringKrullDim (AdicCompletion (maximalIdeal R) R) = 1 := by
    rw [AdicCompletion.ringKrullDim_eq, hdim]
  set I := RingHom.ker f
  have hI0 : I ≠ ⊥ := by
    intro h
    have hinj : Function.Injective f := (RingHom.injective_iff_ker_eq_bot f).mpr h
    have := ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective f ⟨hinj, hsurj⟩)
    rw [hdimS, hdimC] at this
    exact absurd this (by decide)
  have hreg : IsSMulRegular (AdicCompletion (maximalIdeal R) R) x :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors hxnzd
  obtain ⟨t, ht⟩ := hsurj (algebraMap R _ x)
  have hxC : algebraMap R (AdicCompletion (maximalIdeal R) R) x ∈
      maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.mem_map_of_mem _ hxm
  have htm : t ∈ maximalIdeal S := by
    by_contra h
    have hu : IsUnit t := by simpa [mem_maximalIdeal, mem_nonunits_iff] using h
    exact (mem_maximalIdeal _).mp hxC (ht ▸ hu.map f)
  have hregI : ∀ z, t * z ∈ I → z ∈ I := by
    intro z hz
    rw [RingHom.mem_ker, map_mul, ht] at hz
    rw [RingHom.mem_ker]
    refine hreg ?_
    change x • f z = x • 0
    rw [smul_zero, Algebra.smul_def]
    exact hz
  obtain ⟨g, hg⟩ := CIDimOne.exists_eq_span_singleton hdimS I hI0 htm hregI
  have : IsDomain S := isDomain_of_isRegularLocalRing S
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hI0 (by rw [hg, Ideal.span_singleton_eq_bot])
  have hgu : ¬ IsUnit g := by
    intro hu
    have htop : I = ⊤ := by rw [hg, Ideal.span_singleton_eq_top]; exact hu
    have h1' : (1 : S) ∈ I := by rw [htop]; exact Submodule.mem_top
    have h1 : f 1 = 0 := (RingHom.mem_ker).mp h1'
    exact one_ne_zero (by rw [← h1, map_one])
  rw [isCompleteIntersectionLocalRing_iff]
  refine ⟨S, inferInstance, hS, f, [g], hsurj, by rw [Ideal.ofList_singleton]; exact hg, ?_⟩
  rw [isRegular_cons_iff]
  refine ⟨?_, ?_⟩
  · exact IsSMulRegular.of_ne_zero hg0
  · rw [RingTheory.Sequence.isRegular_iff]
    refine ⟨IsWeaklyRegular.nil _ _, ?_⟩
    rw [Ideal.ofList_nil, Submodule.bot_smul]
    have hne : g • (⊤ : Submodule S S) ≠ ⊤ := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top, Ne,
        Ideal.span_singleton_eq_top]
      exact hgu
    have : Nontrivial (QuotSMulTop g S) := Submodule.Quotient.nontrivial_iff.mpr hne
    exact top_ne_bot

/-- **A one-dimensional Noetherian local domain with `μ(𝔪) = 2` is a complete intersection.** -/
theorem isCompleteIntersectionLocalRing_of_dim_one {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsDomain R] (hdim : ringKrullDim R = 1)
    (hμ : (maximalIdeal R).spanFinrank = 2) : IsCompleteIntersectionLocalRing R := by
  have hm0 : maximalIdeal R ≠ ⊥ := by
    intro h
    have : IsField R := (IsLocalRing.isField_iff_maximalIdeal_eq).mpr h
    have := ringKrullDim_eq_zero_of_isField this
    rw [hdim] at this
    exact absurd this (by decide)
  obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm0
  exact isCompleteIntersectionLocalRing_of_dim_one_of_mem_nonZeroDivisors hdim hμ hxm
    (mem_nonZeroDivisors_of_ne_zero hx0)

end CIDimOne

end DartLean
