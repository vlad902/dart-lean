module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_145.Def
public import DartLean.Slop.Excellence.J2LocalMaximalFG
public import DartLean.Slop.Excellence.J2NoetherianHelpers
public import DartLean.Slop.CommutativeAlgebra.GoldmanNotDimTwo
public import DartLean.Slop.CommutativeAlgebra.GoldmanDVR
public import DartLean.Slop.Valuation.FGCSemilocal
import DartLean.Slop.Excellence.UniversallyJapanese

@[expose] public section

universe u

namespace DartLean

/-! # `T_101495` — J-2 Goldman domains are semilocal

**Citation.**  None; the proof is this project's own.

**Proof.**  Let `A` be a J-2 domain and `v ≠ 0` an element lying in every nonzero prime (the
Goldman condition).  Call a prime `𝔮` *Goldman* when some `v ∉ 𝔮` lies in every prime `Q > 𝔮`,
i.e. `A ⧸ 𝔮` is a Goldman domain or a field.  We show by induction along ACC on primes
(`J2Krull.wf_primes`) that a Goldman prime `𝔮` lies in only finitely many maximal ideals.  A
maximal `M ⊋ 𝔮` contains `𝔮 + (v)`, hence one of its finitely many minimal primes `P`
(`J2Krull.finite_minimalPrimes`), and `𝔮 < P`.  So it suffices that each such `P` is again
Goldman (**descent lemma**, `GoldmanJ2.exists_mem_of_lt`, proved in `B = A ⧸ 𝔮`):

1. Pick `h ∉ P` lying in every other minimal prime of `(u)` (`u` the image of `v`).
2. `P B_P` is finitely generated (`NotJ2.fg_maximalIdeal_of_isJ2`: the maximal ideal of a local
   J-2 ring is finitely generated, via T-nilpotence of the nilradical, `T_101469`).  So there is a
   finitely generated `G ⊆ P` with `G B_P = P B_P`, and `P` is a regular point of `B ⧸ G` (its
   local ring is the residue field).  J-2 gives `g ∉ P` with every point of `V(G) ∩ D(g)` regular.
3. Let `Q > P` with `gh ∉ Q`.  Every nonzero prime of `B_Q` contains `u`, hence a minimal prime of
   `(u)` inside `Q`, which must be `P` (by the choice of `h`).  So every nonzero prime of `B_Q`
   contains `G B_Q`, which is finitely generated, and `B_Q ⧸ G B_Q ≅ (B ⧸ G)_Q` is regular, hence
   Noetherian.  By Cohen, `B_Q` is Noetherian.  It is a Goldman domain (`u` becomes a Goldman
   witness) with the chain `0 < P B_Q < Q B_Q`, contradicting Kaplansky's theorem that a Noetherian
   Goldman domain has dimension `≤ 1` (`not_P_145_of_lt_of_lt`).
4. Hence `gh` lies in every prime `Q > P`, and `gh ∉ P`: `P` is Goldman.

Step 2 is what replaces a hypothesis that `B_P` is Noetherian.  DaRT-style hypothesis lists would also name `PROP_000001` (commutative); it
is dropped here because `P_134` (and `P_145`) already include commutativity. -/

namespace GoldmanJ2

variable {B : Type u} [CommRing B]

/-- **The descent lemma.**  In a J-2 domain `B` with `u ≠ 0` lying in every nonzero prime, every
minimal prime `P` of `(u)` has an element `w ∉ P` lying in every prime `Q > P`. -/
theorem exists_mem_of_lt [IsDomain B] (hJ : IsJ2 B) {u : B} (hu0 : u ≠ 0)
    (hu : ∀ p : Ideal B, p.IsPrime → p ≠ ⊥ → u ∈ p) {P : Ideal B}
    (hP : P ∈ (Ideal.span {u}).minimalPrimes) :
    ∃ w ∉ P, ∀ Q : Ideal B, Q.IsPrime → P < Q → w ∈ Q := by
  classical
  have hPp : P.IsPrime := hP.1.1
  -- Step 1: `h ∉ P` in every other minimal prime of `(u)`.
  set S := (J2Krull.finite_minimalPrimes hJ (Ideal.span {u})).toFinset with hSdef
  have hmemS : ∀ P', P' ∈ S ↔ P' ∈ (Ideal.span {u}).minimalPrimes :=
    fun _ => Set.Finite.mem_toFinset _
  have hex : ∀ P' ∈ S.erase P, ∃ x ∈ P', x ∉ P := by
    intro P' hP'
    obtain ⟨hne, hP'S⟩ := Finset.mem_erase.mp hP'
    have hP'm := (hmemS P').mp hP'S
    by_contra hall
    push Not at hall
    exact hne (le_antisymm hall (hP.2 hP'm.1 hall))
  choose! x hxP' hxP using hex
  set h := ∏ P' ∈ S.erase P, x P' with hhdef
  have hhP : h ∉ P := by
    rw [hhdef, Ideal.IsPrime.prod_mem_iff]
    push Not
    exact fun P' hP' => hxP P' hP'
  have hhP' : ∀ P' ∈ (Ideal.span {u}).minimalPrimes, P' ≠ P → h ∈ P' := by
    intro P' hP' hne
    have hmem : P' ∈ S.erase P := Finset.mem_erase.mpr ⟨hne, (hmemS P').mpr hP'⟩
    rw [hhdef, ← Finset.mul_prod_erase _ _ hmem]
    exact Ideal.mul_mem_right _ _ (hxP' P' hmem)
  -- Step 2: `G ⊆ P` finitely generated with `G B_P = P B_P`, and the regular neighbourhood.
  let E := Localization.AtPrime P
  have hJE : IsJ2 E := hJ.of_isLocalization P.primeCompl E
  have hfgE : (P.map (algebraMap B E)).FG := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal P E]
    exact NotJ2.fg_maximalIdeal_of_isJ2 hJE
  obtain ⟨G, hGfg, hGP, hmap⟩ := J2Noetherian.exists_fg_le_map_eq P P hfgE
  have hkillP : ∀ p ∈ P, ∃ s ∉ P, s * p ∈ G := by
    intro q hq
    have : algebraMap B E q ∈ G.map (algebraMap B E) := hmap (Ideal.mem_map_of_mem _ hq)
    obtain ⟨s, hs, hsq⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl E G q).mp this
    exact ⟨s, hs, hsq⟩
  obtain ⟨g, hgP, hreg⟩ := J2Noetherian.exists_regular_nbhd hJ P G hGP hkillP
  -- Step 3.
  refine ⟨g * h, fun hm => (hPp.mem_or_mem hm).elim hgP hhP, fun Q hQ hPQ => ?_⟩
  by_contra hw
  have hgQ : g ∉ Q := fun hg => hw (Q.mul_mem_right h hg)
  have hhQ : h ∉ Q := fun hh => hw (Q.mul_mem_left g hh)
  have hGQ : G ≤ Q := hGP.trans hPQ.le
  -- every nonzero prime inside `Q` contains `P`
  have hcont : ∀ r : Ideal B, r.IsPrime → r ≤ Q → r ≠ ⊥ → P ≤ r := by
    intro r hr hrQ hr0
    have hur : Ideal.span {u} ≤ r := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hu r hr hr0
    obtain ⟨P', hP', hP'r⟩ := Ideal.exists_minimalPrimes_le hur
    by_cases hP'P : P' = P
    · exact hP'P ▸ hP'r
    · exact absurd (hrQ (hP'r (hhP' P' hP' hP'P))) hhQ
  let D := Localization.AtPrime Q
  let ι := algebraMap B D
  have hι : Function.Injective ι :=
    IsLocalization.injective D Q.primeCompl_le_nonZeroDivisors
  -- `D' = (B ⧸ G)_Q` is regular, hence Noetherian.
  let π : B →+* B ⧸ G := Ideal.Quotient.mk G
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hQbar : (Q.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective hπ (by rw [Ideal.mk_ker]; exact hGQ)
  have hregQ : IsRegularLocalRing (Localization.AtPrime (Q.map π)) :=
    hreg ⟨Q.map π, hQbar⟩ (fun hg => hgQ ((Ideal.mem_quotient_iff_mem hGQ).mp hg))
  let D' := Localization.AtPrime (Q.map π)
  have hcomap : Q = (Q.map π).comap π := (Ideal.comap_map_mk hGQ).symm
  let ψ : D →+* D' := Localization.localRingHom Q (Q.map π) π hcomap
  have hmemQ : ∀ s : B, π s ∈ Q.map π ↔ s ∈ Q := fun s => Ideal.mem_quotient_iff_mem hGQ
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨⟨c, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Q.map π).primeCompl y
    obtain ⟨b, rfl⟩ := hπ c
    obtain ⟨s, rfl⟩ := hπ t
    have hs : s ∈ Q.primeCompl := fun h => ht ((hmemQ s).mpr h)
    refine ⟨IsLocalization.mk' D b ⟨s, hs⟩, ?_⟩
    rw [Localization.localRingHom_mk']
  have hker : RingHom.ker ψ ≤ G.map ι := by
    intro y hy
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl y
    rw [RingHom.mem_ker, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hy
    obtain ⟨⟨t, ht⟩, htb⟩ := hy
    obtain ⟨t', rfl⟩ := hπ t
    have ht' : t' ∉ Q := fun h => ht ((hmemQ t').mpr h)
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at htb
    have hunit : IsUnit (ι t') := IsLocalization.map_units D (⟨t', ht'⟩ : Q.primeCompl)
    have heq : IsLocalization.mk' D b s = ι (t' * b) * (hunit.unit⁻¹ * IsLocalization.mk' D 1 s) := by
      rw [map_mul, mul_assoc, ← mul_assoc (ι b), mul_comm (ι b), mul_assoc, ← mul_assoc,
        IsUnit.mul_val_inv, one_mul, ← IsLocalization.mk'_one (M := Q.primeCompl) D b,
        ← IsLocalization.mk'_mul, one_mul, mul_one]
    change IsLocalization.mk' D b s ∈ _
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ htb)
  have hGker : G.map ι ≤ RingHom.ker ψ := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, RingHom.mem_ker, Localization.localRingHom_to_map,
      Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
  -- Cohen: `D` is Noetherian.
  have hNoeth : IsNoetherianRing D := by
    refine IsNoetherianRing.of_prime fun r hr => ?_
    set r₀ := r.comap ι
    have hr₀ : r₀.IsPrime := Ideal.comap_isPrime ι r
    have hr₀Q : r₀ ≤ Q := by
      intro b hb
      by_contra hbQ
      exact hr.ne_top (Ideal.eq_top_of_isUnit_mem _ hb
        (IsLocalization.map_units D (⟨b, hbQ⟩ : Q.primeCompl)))
    have hrr : r = r₀.map ι := (IsLocalization.map_under Q.primeCompl D r).symm
    by_cases hr0 : r₀ = ⊥
    · rw [hrr, hr0, Ideal.map_bot]
      exact Submodule.fg_bot
    have hPr : P ≤ r₀ := hcont r₀ hr₀ hr₀Q hr0
    have hGr : G.map ι ≤ r := by
      rw [hrr]; exact Ideal.map_mono (hGP.trans hPr)
    refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (f := ψ) ?_ ?_ hψ
    · exact (isNoetherianRing_iff_ideal_fg _).mp inferInstance _
    · rw [inf_eq_right.mpr ((le_antisymm hker hGker).symm ▸ hGr), le_antisymm hker hGker]
      exact hGfg.map ι
  -- `D` is a Goldman domain.
  have h145 : P_145 D := by
    refine P_145_of_forall_dvd_pow (ι u) (fun h0 => hu0 (hι (by rw [h0, map_zero]))) ?_
    intro y hy
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl y
    have hb : b ≠ 0 := by
      rintro rfl
      exact hy (IsLocalization.mk'_zero s)
    have hrad : u ∈ (Ideal.span {b}).radical := by
      rw [Ideal.radical_eq_sInf]
      refine Submodule.mem_sInf.mpr fun J ⟨hbJ, hJp⟩ => hu J hJp fun h0 => hb ?_
      have : b ∈ J := hbJ (Ideal.mem_span_singleton_self b)
      rwa [h0, Ideal.mem_bot] at this
    obtain ⟨n, hn⟩ := hrad
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn
    refine ⟨n, ι c * ι s, ?_⟩
    rw [← map_pow, ← hc, map_mul, ← IsLocalization.mk'_spec D b s]
    ring
  -- the chain `0 < P B_Q < Q B_Q`
  have hdisj : Disjoint (Q.primeCompl : Set B) P := by
    rw [Set.disjoint_left]
    exact fun b hb hbP => hb (hPQ.le hbP)
  have hpD : (P.map ι).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl D P hPp hdisj
  have hp0 : P.map ι ≠ ⊥ := by
    intro h0
    have : ι u ∈ P.map ι := Ideal.mem_map_of_mem _ (hP.1.2 (Ideal.mem_span_singleton_self u))
    rw [h0, Ideal.mem_bot] at this
    exact hu0 (hι (by rw [this, map_zero]))
  have hpq : P.map ι < IsLocalRing.maximalIdeal D := by
    refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hpD.ne_top) fun heq => ?_
    have h1 : (P.map ι).comap ι = P := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl D hPp hdisj
    rw [heq] at h1
    have h2 : (IsLocalRing.maximalIdeal D).comap ι = Q :=
      IsLocalization.AtPrime.under_maximalIdeal D Q
    rw [h2] at h1
    exact hPQ.ne h1.symm
  exact not_P_145_of_lt_of_lt hp0 hpq h145

end GoldmanJ2

/-- **Finitely many maximal ideals above a Goldman prime.**  In a J-2 ring, if `𝔮` is prime and
some `v ∉ 𝔮` lies in every prime `Q > 𝔮`, then only finitely many maximal ideals contain `𝔮`. -/
theorem GoldmanJ2.finite_isMaximal {A : Type u} [CommRing A] (hJ : IsJ2 A) (𝔮 : Ideal A)
    (h𝔮 : 𝔮.IsPrime) (hv : ∃ v ∉ 𝔮, ∀ Q : Ideal A, Q.IsPrime → 𝔮 < Q → v ∈ Q) :
    {M : Ideal A | M.IsMaximal ∧ 𝔮 ≤ M}.Finite := by
  classical
  let := J2Krull.wf_primes hJ
  suffices H : ∀ q : {P : Ideal A // P.IsPrime},
      (∃ v ∉ q.val, ∀ Q : Ideal A, Q.IsPrime → q.val < Q → v ∈ Q) →
      {M : Ideal A | M.IsMaximal ∧ q.val ≤ M}.Finite from H ⟨𝔮, h𝔮⟩ hv
  intro q
  induction q using WellFoundedGT.induction with
  | ind q ih =>
    rintro ⟨v, hvq, hv⟩
    obtain ⟨𝔮, h𝔮⟩ := q
    simp only at hvq hv ih ⊢
    set S := (𝔮 ⊔ Ideal.span {v}).minimalPrimes
    have hS : S.Finite := J2Krull.finite_minimalPrimes hJ _
    have hlt : ∀ P ∈ S, 𝔮 < P := fun P hP =>
      lt_of_le_of_ne (le_sup_left.trans hP.1.2) fun heq =>
        hvq (heq ▸ hP.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self v)))
    -- the descent lemma, transported from `A ⧸ 𝔮`
    have hdesc : ∀ P ∈ S, ∃ w ∉ P, ∀ Q : Ideal A, Q.IsPrime → P < Q → w ∈ Q := by
      intro P hP
      have hPp : P.IsPrime := hP.1.1
      have h𝔮P : 𝔮 ≤ P := (hlt P hP).le
      let π : A →+* A ⧸ 𝔮 := Ideal.Quotient.mk 𝔮
      have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
      have hJB : IsJ2 (A ⧸ 𝔮) := hJ.of_finiteType inferInstance
      have hu0 : π v ≠ 0 := fun h0 => hvq (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      have hu : ∀ p : Ideal (A ⧸ 𝔮), p.IsPrime → p ≠ ⊥ → π v ∈ p := by
        intro p hp hp0
        have hcp : (p.comap π).IsPrime := Ideal.comap_isPrime π p
        have hle : 𝔮 ≤ p.comap π := by
          intro a ha
          rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
          exact p.zero_mem
        have hne : 𝔮 ≠ p.comap π := by
          intro heq
          apply hp0
          rw [← Ideal.map_comap_of_surjective π hπ p, ← heq]
          rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
        exact hv _ hcp (lt_of_le_of_ne hle hne)
      have hPbar : P.map π ∈ (Ideal.span {π v}).minimalPrimes := by
        have : Ideal.span {π v} = (Ideal.span {v}).map π := by
          rw [Ideal.map_span, Set.image_singleton]
        rw [this, Ideal.minimalPrimes_map_of_surjective hπ, Ideal.mk_ker, sup_comm]
        exact ⟨P, hP, rfl⟩
      obtain ⟨w', hw'P, hw'⟩ := GoldmanJ2.exists_mem_of_lt hJB hu0 hu hPbar
      obtain ⟨w, rfl⟩ := hπ w'
      refine ⟨w, fun h => hw'P ((Ideal.mem_quotient_iff_mem h𝔮P).mpr h), fun Q hQ hPQ => ?_⟩
      have h𝔮Q : 𝔮 ≤ Q := h𝔮P.trans hPQ.le
      have hQbar : (Q.map π).IsPrime :=
        Ideal.map_isPrime_of_surjective hπ (by rw [Ideal.mk_ker]; exact h𝔮Q)
      have hlt' : P.map π < Q.map π := by
        refine lt_of_le_of_ne (Ideal.map_mono hPQ.le) fun heq => hPQ.ne ?_
        rw [← Ideal.comap_map_mk h𝔮P, heq, Ideal.comap_map_mk h𝔮Q]
      exact (Ideal.mem_quotient_iff_mem h𝔮Q).mp (hw' _ hQbar hlt')
    have hfin : ∀ P ∈ S, {M : Ideal A | M.IsMaximal ∧ P ≤ M}.Finite := fun P hP =>
      ih ⟨P, hP.1.1⟩ (hlt P hP) (hdesc P hP)
    refine ((Set.finite_singleton 𝔮).union (hS.biUnion hfin)).subset ?_
    rintro M ⟨hM, h𝔮M⟩
    by_cases heq : M = 𝔮
    · exact Or.inl heq
    right
    have hvM : v ∈ M := hv M hM.isPrime (lt_of_le_of_ne h𝔮M (Ne.symm heq))
    have hle : 𝔮 ⊔ Ideal.span {v} ≤ M :=
      sup_le h𝔮M ((Ideal.span_singleton_le_iff_mem M).mpr hvM)
    obtain ⟨P, hP, hPM⟩ := Ideal.exists_minimalPrimes_le hle
    exact Set.mem_biUnion hP ⟨hM, hPM⟩

/-- **`T_101495`**: *ring is J-2 AND ring is Goldman domain ===> ring is semilocal.* -/
@[dart_ring_theorem]
theorem T_101495 {R : Type u} [Ring R] : P_134 R ∧ P_145 R → P_24 R := by
  rintro ⟨⟨hc, hJ⟩, h145⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨_, hdom, v, hv, hloc⟩ := h145
  have : IsLocalization.Away v (FractionRing R) := hloc
  have hdvd := forall_dvd_pow_of_isLocalization_away hv
  have hfin := GoldmanJ2.finite_isMaximal hJ ⊥ Ideal.isPrime_bot
    ⟨v, fun h => hv ((Submodule.mem_bot R).mp h), fun Q hQ hQ0 =>
      mem_of_isPrime_of_ne_bot_of_forall_dvd_pow hdvd hQ hQ0.ne'⟩
  exact P_24_of_finite_maximal (hfin.subset fun M hM => ⟨hM, bot_le⟩)

end DartLean
