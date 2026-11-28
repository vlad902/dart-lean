module

public import DartLean.Slop.Distributive.Arithmetical
public import DartLean.Slop.Distributive.ArithmeticalCriterion
public import DartLean.Slop.RingTheorems.T_100520
public import DartLean.Slop.Excellence.JTwoChainRing
import DartLean.Slop.Excellence.UniversallyJapanese

@[expose] public section

/-! # J-2 rings that are Noetherian (T_100754, T_100755)

* `JTwoValuation.isNoetherianRing_of_isJ2` — a J-2 commutative ring whose ideals form a chain is
  Noetherian.
* `J2Noetherian.le_span_of_isAdicComplete` — successive approximation in an `I`-adically complete
  ring (a copy of a `private` TauCeti lemma).
* `J2Noetherian.maximalIdeal_le_of_isAdicComplete` — in a `𝔪`-adically complete local ring,
  `𝔪 ≤ I ⊔ 𝔪²` with `I` finitely generated forces `𝔪 ≤ I`.
* `J2Noetherian.isNoetherianRing_of_isJ2_of_isAdicComplete` (T_100755) — a complete local J-2 ring is
  Noetherian.
-/

universe u

namespace DartLean

/-! ### J-2 chain rings

A J-2 commutative ring whose ideals form a chain is Noetherian.  It is local and its nilradical `N`
is prime.  `N = 0`: a J-2 valuation domain, hence a field or a DVR
(`JTwoChain.isPrincipalIdealRing_of_isJ2`).  `N = 𝔪`: the maximal ideal is principal
(`JTwoChain.exists_maximalIdeal_eq_span_of_isJ2`) and the only prime; Cohen's theorem applies.
`0 ≠ N ≠ 𝔪` is impossible (`JTwoChain.not_isJ2_of_chainRing`). -/

namespace JTwoValuation

variable {R : Type u} [CommRing R] [PreValuationRing R]

/-- In a commutative ring whose principal ideals form a chain, the nilradical is prime. -/
theorem nilradical_isPrime [Nontrivial R] : (nilradical R).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).mpr fun h1 => ?_, fun {a b} hab => ?_⟩
  · obtain ⟨n, hn⟩ := (mem_nilradical).mp h1
    simp at hn
  rw [mem_nilradical] at hab ⊢
  rw [mem_nilradical]
  obtain ⟨n, hn⟩ := hab
  rcases ValuationRing.dvd_total a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · right
    refine ⟨2 * n, ?_⟩
    have : (a * c) ^ (2 * n) = c ^ n * (a * (a * c)) ^ n := by ring
    rw [this, hn, mul_zero]
  · left
    refine ⟨2 * n, ?_⟩
    have : (b * c) ^ (2 * n) = c ^ n * (b * c * b) ^ n := by ring
    rw [this, hn, mul_zero]

/-- A J-2 commutative ring whose ideals form a chain is Noetherian. -/
theorem isNoetherianRing_of_isJ2 (h : IsJ2 R) : IsNoetherianRing R := by
  rcases subsingleton_or_nontrivial R with _ | _
  · infer_instance
  have htot : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I := fun I J =>
    (PreValuationRing.iff_ideal_total.mp inferInstance).total I J
  have hN := nilradical_isPrime (R := R)
  have hnil : ∀ x ∈ nilradical R, IsNilpotent x := fun x hx => (mem_nilradical).mp hx
  by_cases hN0 : nilradical R = ⊥
  · -- `R` is a valuation domain
    have hbot : (⊥ : Ideal R).IsPrime := hN0 ▸ hN
    have : NoZeroDivisors R := ⟨fun {a b} hab => by
      have := hbot.mem_or_mem (show a * b ∈ (⊥ : Ideal R) by rw [hab]; exact Ideal.zero_mem _)
      simpa using this⟩
    have : IsDomain R := NoZeroDivisors.to_isDomain R
    have : ValuationRing R := {}
    have := JTwoChain.isPrincipalIdealRing_of_isJ2 h
    infer_instance
  by_cases hNm : nilradical R = IsLocalRing.maximalIdeal R
  · obtain ⟨γ, hγ⟩ := JTwoChain.exists_maximalIdeal_eq_span_of_isJ2 htot
      (fun x hx => hnil x (hNm ▸ hx)) h
    refine IsNoetherianRing.of_prime fun P hP => ?_
    have hle : nilradical R ≤ P := by
      rw [nilradical_eq_sInf]; exact sInf_le hP
    have hPm : P = IsLocalRing.maximalIdeal R :=
      le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) (hNm ▸ hle)
    exact ⟨{γ}, by rw [hPm, hγ, Finset.coe_singleton]⟩
  · exact absurd h (JTwoChain.not_isJ2_of_chainRing htot (nilradical R) hnil hN0 hNm)

end JTwoValuation

namespace J2Noetherian

open IsLocalRing

variable {R : Type u} [CommRing R]

/-- **Successive approximation in a complete ring** (TauCeti's `private`
`TauCeti.le_span_of_forall_exists_sub_mem_pow`, copied): if every element of `J ∩ I ^ n` agrees
modulo `I ^ (n + 1)` with a combination of the `g i` whose coefficients lie in `I ^ (n - D)`, then
the `g i` generate `J`. -/
theorem le_span_of_isAdicComplete {I : Ideal R} [IsAdicComplete I R] {ι : Type*} [Fintype ι]
    (g : ι → R) {J : Ideal R} (D : ℕ)
    (h : ∀ n, ∀ x ∈ J ⊓ I ^ n, ∃ c : ι → R, (∀ i, c i ∈ I ^ (n - D)) ∧
      x - ∑ i, c i * g i ∈ J ⊓ I ^ (n + 1)) :
    J ≤ Ideal.span (Set.range g) := by
  intro x hx
  choose c hc hrem using fun n (y : ↥(J ⊓ I ^ n)) ↦ h n y.val y.property
  let y : ∀ n, ↥(J ⊓ I ^ n) := fun n ↦
    Nat.rec ⟨x, hx, by simp⟩ (fun n yn ↦ ⟨yn.val - ∑ i, c n yn i * g i, hrem n yn⟩) n
  let s : ℕ → ι → R := fun k i ↦ ∑ n ∈ Finset.range k, c n (y n) i
  have hs (k : ℕ) : x - ∑ i, s k i * g i = (y k).val := by
    induction k with
    | zero => simp [s, y]
    | succ k ih =>
      simp only [s, Finset.sum_range_succ, add_mul, Finset.sum_add_distrib, ← sub_sub]
      rw [ih]
  have hsub (i : ι) {m k : ℕ} (hmk : m ≤ k) : s k i - s m i ∈ I ^ (m - D) := by
    have hsum : s k i - s m i = ∑ n ∈ Finset.Ico m k, c n (y n) i := by
      simpa only [s] using (Finset.sum_Ico_eq_sub (fun n ↦ c n (y n) i) hmk).symm
    rw [hsum]
    refine Ideal.sum_mem _ fun n hn ↦ Ideal.pow_le_pow_right ?_ (hc n (y n) i)
    have := (Finset.mem_Ico.mp hn).1
    omega
  have hcauchy (i : ι) {m k : ℕ} (hmk : m ≤ k) :
      s (m + D) i ≡ s (k + D) i [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_mem_iff, neg_sub]
    simpa using hsub i (Nat.add_le_add_right hmk D)
  choose L hL using fun i ↦ IsPrecomplete.prec inferInstance (hcauchy i)
  have hx : x - ∑ i, L i * g i = 0 := by
    refine IsHausdorff.haus' (I := I) _ fun k ↦ ?_
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have hLk (i : ι) : s (k + D) i - L i ∈ I ^ k := by
      simpa [SModEq.sub_mem] using hL i k
    have : x - ∑ i, L i * g i = (y (k + D)).val + ∑ i, (s (k + D) i - L i) * g i := by
      rw [← hs (k + D)]
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [this]
    exact add_mem (Ideal.pow_le_pow_right (Nat.le_add_right k D) (y (k + D)).property.2)
      (Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (hLk i))
  rw [sub_eq_zero] at hx
  rw [hx, Ideal.mem_span_range_iff_exists_fun]
  exact ⟨L, rfl⟩

/-- **Lifting generators of `𝔪/𝔪²` in a complete local ring.**  If `R` is `𝔪`-adically complete
(and separated) and `𝔪 ≤ I ⊔ 𝔪²` for a finitely generated `I`, then `𝔪 ≤ I`. -/
theorem maximalIdeal_le_of_isAdicComplete [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    {I : Ideal R} (hI : I.FG) (h : maximalIdeal R ≤ I ⊔ maximalIdeal R ^ 2) :
    maximalIdeal R ≤ I := by
  set 𝔪 := maximalIdeal R
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  rw [← hg]
  refine le_span_of_isAdicComplete (I := 𝔪) g 1 fun n x hx => ?_
  rcases n with _ | n
  · exact ⟨0, fun _ => by simp, by simpa using hx.1⟩
  · have hle : 𝔪 ^ (n + 1) ≤ 𝔪 ^ n * I ⊔ 𝔪 ^ (n + 1 + 1) := by
      calc 𝔪 ^ (n + 1) = 𝔪 ^ n * 𝔪 := pow_succ _ _
        _ ≤ 𝔪 ^ n * (I ⊔ 𝔪 ^ 2) := Ideal.mul_mono_right h
        _ = 𝔪 ^ n * I ⊔ 𝔪 ^ (n + 1 + 1) := by rw [Ideal.mul_sup, ← pow_add]
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hle hx.2)
    rw [← hg, ← Ideal.smul_eq_mul, Submodule.mem_ideal_smul_span_iff_exists_sum] at hy
    obtain ⟨c, hc, hcy⟩ := hy
    refine ⟨fun i => c i, fun i => by simpa using hc i, ?_⟩
    have : y + z - ∑ i, c i * g i = z := by
      rw [← hcy]
      simp [Finsupp.sum_fintype, smul_eq_mul]
    rw [this]
    exact ⟨Ideal.pow_le_self (by omega) hz, hz⟩

/-- **T_100755 core.**  A local ring that is `𝔪`-adically complete (and separated) and J-2 is
Noetherian: SOC makes `𝔪/𝔪²` finite-dimensional, completeness lifts a basis to generators of `𝔪`,
and a complete local ring with finitely generated maximal ideal is Noetherian (Stacks 05GH). -/
theorem isNoetherianRing_of_isJ2_of_isAdicComplete [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (h : IsJ2 R) : IsNoetherianRing R := by
  have := NotJ2.finite_cotangentSpace_of_isJ2 h
  obtain ⟨I, hIfg, hI𝔪, hsup⟩ := NotJ2.exists_fg_sup_sq_of_finite_cotangentSpace (R := R)
  have heq : maximalIdeal R = I := le_antisymm (maximalIdeal_le_of_isAdicComplete hIfg hsup) hI𝔪
  have : IsNoetherianRing (R ⧸ maximalIdeal R) := by
    let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
    infer_instance
  exact Ideal.isNoetherianRing_of_isAdicComplete (maximalIdeal R) (heq ▸ hIfg)

/-! ### J-2 ∧ locally Noetherian ⟹ Noetherian -/

/-- Finitely many generators of `I R_P` can be taken in `I`. -/
theorem exists_fg_le_map_eq (P : Ideal R) [P.IsPrime] (I : Ideal R)
    (h : (I.map (algebraMap R (Localization.AtPrime P))).FG) :
    ∃ G : Ideal R, G.FG ∧ G ≤ I ∧ I.map (algebraMap R (Localization.AtPrime P)) ≤
      G.map (algebraMap R (Localization.AtPrime P)) := by
  classical
  set L := Localization.AtPrime P
  obtain ⟨T, hT⟩ := h
  have hmem : ∀ t ∈ T, t ∈ I.map (algebraMap R L) := fun t ht => hT ▸ Ideal.subset_span ht
  choose! x hx using fun t ht =>
    (IsLocalization.mem_map_algebraMap_iff P.primeCompl L).mp (hmem t ht)
  refine ⟨Ideal.span ((fun t => ((x t).1 : R)) '' T), Submodule.fg_span (T.finite_toSet.image _),
    ?_, ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨t, -, rfl⟩
    exact (x t).1.property
  · rw [← hT, Ideal.span_le]
    intro t ht
    have hu := IsLocalization.map_units L (x t).2
    have : t = algebraMap R L (x t).1 * ↑hu.unit⁻¹ := by
      rw [← hx t ht, mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [SetLike.mem_coe, this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨t, ht, rfl⟩))

/-- **A regular neighbourhood.**  If `G ⊆ P` and `G R_P = P R_P`, then `P` is a regular point of
`R ⧸ G`, so some `g ∉ P` makes every point of `D(g)` in `Spec (R ⧸ G)` regular. -/
theorem exists_regular_nbhd (hJ : IsJ2 R) (P G : Ideal R) [hP : P.IsPrime] (hGP : G ≤ P)
    (hkill : ∀ p ∈ P, ∃ s ∉ P, s * p ∈ G) :
    ∃ g ∉ P, ∀ Q : PrimeSpectrum (R ⧸ G), Ideal.Quotient.mk G g ∉ Q.asIdeal →
      Q ∈ regularLocus (R ⧸ G) := by
  let π : R →+* R ⧸ G := Ideal.Quotient.mk G
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hPbar : (P.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective hπ (by rw [Ideal.mk_ker]; exact hGP)
  have hreg : (⟨P.map π, hPbar⟩ : PrimeSpectrum (R ⧸ G)) ∈ regularLocus (R ⧸ G) := by
    change IsRegularLocalRing (Localization.AtPrime (P.map π))
    let φ : R ⧸ G →+* R ⧸ P := Ideal.Quotient.factor hGP
    have hφ : Function.Surjective φ := Ideal.Quotient.factor_surjective hGP
    have : IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal (R ⧸ P))) :=
      isRegularLocalRing_atPrime_bot (R ⧸ P)
    refine NotJ2.isRegularLocalRing_comap_of_surjective φ hφ ⊥ (P.map π) ?_ ?_
    · ext b
      obtain ⟨r, rfl⟩ := hπ b
      rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_quotient_iff_mem hGP]
      exact Ideal.Quotient.eq_zero_iff_mem
    · intro b hb
      obtain ⟨r, rfl⟩ := hπ b
      have hr : r ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hb
      obtain ⟨s, hs, hsr⟩ := hkill r hr
      refine RingHom.mem_ker.mpr (NotJ2.algebraMap_eq_zero_of_mul _ (s := π s) ?_ ?_)
      · rwa [Ideal.mem_quotient_iff_mem hGP]
      · rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hsr
  have hopen : IsOpen (regularLocus (R ⧸ G)) := isClosed_compl_iff.mp (hJ (R ⧸ G) inferInstance)
  obtain ⟨_, ⟨b, rfl⟩, hPb, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hreg hopen
  obtain ⟨g, rfl⟩ := hπ b
  exact ⟨g, fun h => hPb ((Ideal.mem_quotient_iff_mem hGP).mpr h), fun Q hQ => hsub hQ⟩

/-- **J-2 ∧ locally Noetherian ⟹ Noetherian** (given that every prime is the radical of a
finitely generated ideal, i.e. `Spec R` is Noetherian).  Let `Q` be maximal among the
non-finitely generated ideals (Cohen: `Q` is prime).  Choose `F ⊆ Q` finitely generated with
`Q ⊆ √F` and `F R_Q = Q R_Q`.  Then `Q` is a regular point of `R ⧸ F` (its local ring is the
field `κ(Q)`), so a basic open `D(g) ∋ Q` consists of regular points, and on `D(g)` every
`q ∈ Q` dies modulo `F` (a regular local ring is a domain, and `Q / F` is nil).  Maximality of
`Q` gives `Q ⊆ G + g Q` with `G ⊆ Q` finitely generated, and Nakayama at the maximal ideals
containing `g` gives `Q = F + G`, a contradiction. -/
theorem isNoetherianRing_of_isJ2_of_locally (hJ : IsJ2 R)
    (hloc : ∀ (P : Ideal R) [P.IsPrime], IsNoetherianRing (Localization.AtPrime P))
    (hrad : ∀ Q : Ideal R, Q.IsPrime → ∃ G : Ideal R, G.FG ∧ G ≤ Q ∧ Q ≤ G.radical) :
    IsNoetherianRing R := by
  classical
  by_contra hN
  rw [isNoetherianRing_iff_ideal_fg] at hN
  push Not at hN
  obtain ⟨I₀, hI₀⟩ := hN
  -- A maximal non-finitely generated ideal (Zorn, as in `IsNoetherianRing.of_prime`).
  obtain ⟨Q, -, hQmax⟩ : ∃ Q, I₀ ≤ Q ∧ Maximal (fun I : Ideal R => ¬ I.FG) Q := by
    refine zorn_le_nonempty₀ {I | ¬ I.FG} (fun C hC₁ hC₂ J hJ ↦ ⟨sSup C, ?_, fun _ ↦ le_sSup⟩)
      I₀ hI₀
    intro H
    obtain ⟨G, hG⟩ := H
    obtain ⟨K, K_mem_C, G_subset_K⟩ : ∃ K ∈ C, (G : Set R) ⊆ K := by
      refine hC₂.directedOn.exists_mem_subset_of_finset_subset_biUnion ⟨J, hJ⟩ (fun _ hx ↦ ?_)
      simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
      exact (Submodule.mem_sSup_of_directed ⟨J, hJ⟩ hC₂.directedOn).1 <| hG ▸ Ideal.subset_span hx
    have hK : K = sSup C := le_antisymm (le_sSup K_mem_C) (hG ▸ Ideal.span_le.2 G_subset_K)
    exact hC₁ K_mem_C (by rw [hK]; exact ⟨G, hG⟩)
  have hQ : Q.IsPrime := Ideal.isOka_fg.isPrime_of_maximal_not hQmax
  have hbig : ∀ J : Ideal R, Q < J → J.FG := fun J hJ => of_not_not (hQmax.not_prop_of_gt hJ)
  -- `F ⊆ Q` finitely generated with `Q ⊆ √F` and `F R_Q = Q R_Q`.
  obtain ⟨G₀, hG₀fg, hG₀Q, hQG₀⟩ := hrad Q hQ
  have hNQ := hloc Q
  obtain ⟨G₁, hG₁fg, hG₁Q, hmap⟩ :=
    exists_fg_le_map_eq Q Q ((isNoetherianRing_iff_ideal_fg _).mp hNQ _)
  set F : Ideal R := G₀ ⊔ G₁ with hFdef
  have hFfg : F.FG := Submodule.FG.sup hG₀fg hG₁fg
  have hFQ : F ≤ Q := sup_le hG₀Q hG₁Q
  have hQF : Q ≤ F.radical := hQG₀.trans (Ideal.radical_mono le_sup_left)
  have hkillQ : ∀ q ∈ Q, ∃ s ∉ Q, s * q ∈ F := by
    intro q hq
    have : algebraMap R (Localization.AtPrime Q) q ∈ G₁.map (algebraMap R _) :=
      hmap (Ideal.mem_map_of_mem _ hq)
    obtain ⟨s, hs, hsq⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl _ G₁ q).mp this
    exact ⟨s, hs, Ideal.mem_sup_right hsq⟩
  -- `Q` is a regular point of `R ⧸ F`, with a regular neighbourhood `D(g)`.
  let π : R →+* R ⧸ F := Ideal.Quotient.mk F
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hmemπ : ∀ {P : Ideal R}, F ≤ P → ∀ x : R, π x ∈ P.map π ↔ x ∈ P :=
    fun hP x => Ideal.mem_quotient_iff_mem hP
  have hprimeπ : ∀ (P : Ideal R) [P.IsPrime], F ≤ P → (P.map π).IsPrime := fun P _ hP =>
    Ideal.map_isPrime_of_surjective hπ (by rw [Ideal.mk_ker]; exact hP)
  obtain ⟨g, hgQ, hsub⟩ := exists_regular_nbhd hJ Q F hFQ hkillQ
  -- On `D(g)`, every element of `Q` dies modulo `F`.
  have hkill : ∀ (P : Ideal R) [P.IsPrime], g ∉ P → ∀ q ∈ Q, ∃ s ∉ P, s * q ∈ F := by
    intro P _ hgP q hq
    by_cases hFP : F ≤ P
    · have hPbar := hprimeπ P hFP
      have hPreg : (⟨P.map π, hPbar⟩ : PrimeSpectrum (R ⧸ F)) ∈ regularLocus (R ⧸ F) :=
        hsub ⟨P.map π, hPbar⟩ (show π g ∉ P.map π from fun h => hgP ((hmemπ hFP g).mp h))
      have : IsRegularLocalRing (Localization.AtPrime (P.map π)) := hPreg
      obtain ⟨n, hn⟩ := hQF hq
      have h0 : algebraMap (R ⧸ F) (Localization.AtPrime (P.map π)) (π q) = 0 := by
        refine pow_eq_zero_iff (n := n) ?_ |>.mp ?_
        · rintro rfl
          simp only [pow_zero] at hn
          exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr (hFQ hn))
        · rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hn, map_zero]
      obtain ⟨⟨s', hs'⟩, hs'q⟩ :=
        (IsLocalization.map_eq_zero_iff (P.map π).primeCompl _ _).mp h0
      obtain ⟨s, rfl⟩ := hπ s'
      refine ⟨s, fun h => hs' ((hmemπ hFP s).mpr h), ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact hs'q
    · obtain ⟨s, hsF, hsP⟩ := Set.not_subset.mp hFP
      exact ⟨s, hsP, Ideal.mul_mem_right _ _ hsF⟩
  -- `Q ⊆ G + g Q` with `G ⊆ Q` finitely generated.
  obtain ⟨T, hT⟩ := hbig (Q ⊔ Ideal.span {g}) (Submodule.lt_sup_iff_notMem.mpr hgQ)
  have hTmem : ∀ t ∈ T, t ∈ Q ⊔ Ideal.span {g} := fun t ht => hT ▸ Ideal.subset_span ht
  choose! a ha c hc hac using fun t ht => Submodule.mem_sup.mp (hTmem t ht)
  set G : Ideal R := Ideal.span (a '' T)
  have hGfg : G.FG := Submodule.fg_span (T.finite_toSet.image _)
  have hGQ : G ≤ Q := by
    rw [Ideal.span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact ha t ht
  have hQG : Q ≤ G ⊔ Ideal.span {g} * Q := by
    intro x hx
    have hx' : x ∈ G ⊔ Ideal.span {g} := by
      have : Q ⊔ Ideal.span {g} ≤ G ⊔ Ideal.span {g} := by
        rw [← hT, Ideal.span_le]
        intro t ht
        rw [← hac t ht]
        exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨t, ht, rfl⟩))
          (Ideal.mem_sup_right (hc t ht))
      exact this (Ideal.mem_sup_left hx)
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hdg : d * g ∈ Q := by
      have := Q.sub_mem hx (hGQ hy)
      rwa [add_sub_cancel_left] at this
    have hd : d ∈ Q := (hQ.mem_or_mem hdg).resolve_right hgQ
    refine Submodule.add_mem_sup hy ?_
    exact (mul_comm g d) ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g) hd
  -- Nakayama at the maximal ideals.
  have hQF' : Q ≤ F ⊔ G := by
    refine Ideal.le_of_localization_maximal fun 𝔪 h𝔪 => ?_
    set L := Localization.AtPrime 𝔪
    by_cases hg𝔪 : g ∈ 𝔪
    · have hNL := hloc 𝔪
      have hfg : (Q.map (algebraMap R L)).FG := (isNoetherianRing_iff_ideal_fg _).mp hNL _
      refine Submodule.le_of_le_smul_of_le_jacobson hfg
        (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge ?_
      calc Q.map (algebraMap R L) ≤ (G ⊔ Ideal.span {g} * Q).map (algebraMap R L) :=
            Ideal.map_mono hQG
        _ = G.map (algebraMap R L) ⊔
              (Ideal.span {g}).map (algebraMap R L) * Q.map (algebraMap R L) := by
            rw [Ideal.map_sup, Ideal.map_mul]
        _ ≤ (F ⊔ G).map (algebraMap R L) ⊔
              IsLocalRing.maximalIdeal L • Q.map (algebraMap R L) := by
            refine sup_le_sup (Ideal.map_mono le_sup_right) ?_
            rw [smul_eq_mul]
            refine Ideal.mul_mono_left ?_
            rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
            exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L 𝔪 g).mpr hg𝔪
    · rw [Ideal.map_le_iff_le_comap]
      intro q hq
      obtain ⟨s, hs, hsq⟩ := hkill 𝔪 hg𝔪 q hq
      exact (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔪.primeCompl L _ q).mpr
        ⟨s, hs, Ideal.mem_sup_left hsq⟩
  exact hQmax.prop (by
    rw [le_antisymm hQF' (sup_le hFQ hGQ)]
    exact Submodule.FG.sup hFfg hGfg)

/-! ### Arithmetical J-2 rings (T_100754) -/

/-- The elementwise arithmetical criterion passes to quotients (images under surjections). -/
theorem arithCriterion_of_surjective {T : Type*} [CommRing T] (φ : R →+* T)
    (hφ : Function.Surjective φ) (h : ArithCriterion R) : ArithCriterion T := by
  intro a b
  obtain ⟨a, rfl⟩ := hφ a
  obtain ⟨b, rfl⟩ := hφ b
  obtain ⟨s, t, u, v, h1, h2, h3⟩ := h a b
  exact ⟨φ s, φ t, φ u, φ v, by rw [← map_add, h1, map_one], by rw [← map_mul, ← map_mul, h2],
    by rw [← map_mul, ← map_mul, h3]⟩

/-- **In an arithmetical ring the primes below a prime form a chain.**  With `a ∈ P ∖ P'`,
`b ∈ P' ∖ P` and `s + t = 1`, `s b = u a`, `t a = v b`: one of `s, t` lies outside `Q`. -/
theorem le_or_le_of_arithCriterion (h : ArithCriterion R) {P P' Q : Ideal R} [hQ : Q.IsPrime]
    (hP : P.IsPrime) (hP' : P'.IsPrime) (hPQ : P ≤ Q) (hP'Q : P' ≤ Q) : P ≤ P' ∨ P' ≤ P := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, haP, haP'⟩, ⟨b, hbP', hbP⟩⟩ :=
    And.intro (Set.not_subset.mp hc.1) (Set.not_subset.mp hc.2)
  obtain ⟨s, t, u, v, h1, h2, h3⟩ := h a b
  by_cases hs : s ∈ Q
  · have ht : t ∉ Q := fun ht => hQ.ne_top ((Ideal.eq_top_iff_one _).mpr (h1 ▸ Q.add_mem hs ht))
    have : t * a ∈ P' := h3 ▸ P'.mul_mem_left v hbP'
    exact haP' ((hP'.mem_or_mem this).resolve_left fun h => ht (hP'Q h))
  · have : s * b ∈ P := h2 ▸ P.mul_mem_left u haP
    exact hbP ((hP.mem_or_mem this).resolve_left fun h => hs (hPQ h))

/-- A local ring of an arithmetical ring is a chain ring. -/
theorem preValuationRing_localization (hd : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K)
    (P : Ideal R) [P.IsPrime] : PreValuationRing (Localization.AtPrime P) :=
  PreValuationRing.iff_ideal_total.mpr ⟨fun I J => Arithmetical.total_of_isLocalRing
    (Arithmetical.distrib_of_isLocalization P.primeCompl hd) I J⟩

/-- **Isolation of minimal primes.**  In a reduced J-2 ring, a minimal prime `P` has a basic
open neighbourhood `D(f)` inside `V(P)` (otherwise IDEM at `P` refutes J-2). -/
theorem exists_isolating_of_isJ2 [IsReduced R] (hJ : IsJ2 R) {P : Ideal R}
    (hP : P ∈ minimalPrimes R) :
    ∃ f ∉ P, ∀ P' : Ideal R, P'.IsPrime → f ∉ P' → P ≤ P' := by
  have : P.IsPrime := hP.1.1
  by_contra hc
  push Not at hc
  exact J2OrthFinite.not_isJ2_of_idem' P
    (fun x hx => DartLean.PIArmReduced.exists_mul_eq_zero_of_mem_minimalPrimes hP hx)
    (fun f hf => by
      obtain ⟨P', hP', hfP', hle⟩ := hc f hf
      exact ⟨P', hP', hle, hfP'⟩) hJ

/-- **The t-trick.**  An infinite family of nonzero pairwise orthogonal elements `aₙ`, each a unit
in some field quotient `R → Kₙ` killing all `aₘ` (`m ≠ n`), refutes J-2: in
`B = R[t] ⧸ (aₙ (aₙ t - 1))` the `eₙ = aₙ t` are nonzero orthogonal idempotents. -/
theorem not_isJ2_of_orthogonal (a : ℕ → R) (hortho : ∀ m n, m ≠ n → a m * a n = 0)
    (P : ℕ → Ideal R) [∀ n, (P n).IsPrime] (haP : ∀ n, a n ∉ P n)
    (haP' : ∀ m n, m ≠ n → a m ∈ P n) : ¬ IsJ2 R := by
  classical
  intro hJ
  open Polynomial in
  let I : Ideal R[X] := Ideal.span (Set.range fun n => C (a n) * (C (a n) * X - 1))
  let B := R[X] ⧸ I
  have hJB : IsJ2 B := hJ.of_finiteType inferInstance
  let e : ℕ → B := fun n => Ideal.Quotient.mk I (Polynomial.C (a n) * Polynomial.X)
  have hgen : ∀ n, Polynomial.C (a n) * (Polynomial.C (a n) * Polynomial.X - 1) ∈ I :=
    fun n => Ideal.subset_span ⟨n, rfl⟩
  have he : OrthogonalIdempotents e := by
    refine ⟨fun n => ?_, fun m n hmn => ?_⟩
    · change e n * e n = e n
      rw [← sub_eq_zero]
      simp only [e, ← map_mul, ← map_sub]
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
      have : Polynomial.C (a n) * Polynomial.X * (Polynomial.C (a n) * Polynomial.X) -
          Polynomial.C (a n) * Polynomial.X = Polynomial.X *
            (Polynomial.C (a n) * (Polynomial.C (a n) * Polynomial.X - 1)) := by ring
      rw [this]
      exact I.mul_mem_left _ (hgen n)
    · change e m * e n = 0
      simp only [e, ← map_mul]
      have : Polynomial.C (a m) * Polynomial.X * (Polynomial.C (a n) * Polynomial.X) =
          Polynomial.C (a m * a n) * Polynomial.X ^ 2 := by rw [Polynomial.C_mul]; ring
      rw [this, hortho m n hmn, Polynomial.C_0, zero_mul, map_zero]
  have hne : ∀ n, e n ≠ 0 := by
    intro n hn
    let K := FractionRing (R ⧸ P n)
    let ι : R →+* K := (algebraMap (R ⧸ P n) K).comp (Ideal.Quotient.mk (P n))
    have hιn : ι (a n) ≠ 0 := by
      intro h0
      have : Ideal.Quotient.mk (P n) (a n) = 0 :=
        (IsFractionRing.injective (R ⧸ P n) K) (by rw [map_zero]; exact h0)
      exact haP n (Ideal.Quotient.eq_zero_iff_mem.mp this)
    have hιm : ∀ m, m ≠ n → ι (a m) = 0 := fun m hmn => by
      simp [ι, Ideal.Quotient.eq_zero_iff_mem.mpr (haP' m n hmn)]
    let ψ₀ : R[X] →+* K := Polynomial.eval₂RingHom ι (ι (a n))⁻¹
    have hI : I ≤ RingHom.ker ψ₀ := by
      rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      change ψ₀ _ = 0
      simp only [ψ₀, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one]
      by_cases hmn : m = n
      · subst hmn; rw [mul_inv_cancel₀ hιn, sub_self, mul_zero]
      · rw [hιm m hmn, zero_mul]
    let ψ : B →+* K := Ideal.Quotient.lift I ψ₀ hI
    have h1 : ψ (e n) = 1 := by
      change ψ₀ (Polynomial.C (a n) * Polynomial.X) = 1
      simp only [ψ₀, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X]
      exact mul_inv_cancel₀ hιn
    rw [hn, map_zero] at h1
    exact zero_ne_one h1
  exact J2OrthFinite.not_isJ2_of_orthogonalIdempotents e he hne hJB

/-- **Finitely many minimal primes.**  A reduced arithmetical J-2 ring has finitely many minimal
primes: isolating elements `f_P` of distinct minimal primes are orthogonal (no prime contains two
minimal primes), and the t-trick refutes an infinite family. -/
theorem finite_minimalPrimes [IsReduced R] (hJ : IsJ2 R) (hA : ArithCriterion R) :
    (minimalPrimes R).Finite := by
  classical
  by_contra hinf
  choose f hfP hfiso using fun P : minimalPrimes R => exists_isolating_of_isJ2 hJ P.property
  let ι := Set.Infinite.natEmbedding _ hinf
  let P : ℕ → Ideal R := fun n => (ι n : Ideal R)
  have hPmin : ∀ n, P n ∈ minimalPrimes R := fun n => (ι n).property
  have : ∀ n, (P n).IsPrime := fun n => (hPmin n).1.1
  let a : ℕ → R := fun n => f (ι n)
  have hortho : ∀ m n, m ≠ n → a m * a n = 0 := by
    intro m n hmn
    refine IsReduced.eq_zero _ ((mem_nilradical).mp ?_)
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro Q hQ
    have : Q.IsPrime := hQ
    by_contra hQa
    have hm : P m ≤ Q := hfiso (ι m) Q hQ fun h => hQa (Q.mul_mem_right _ h)
    have hn : P n ≤ Q := hfiso (ι n) Q hQ fun h => hQa (Q.mul_mem_left _ h)
    have heq : P m = P n := by
      rcases le_or_le_of_arithCriterion hA (hPmin m).1.1 (hPmin n).1.1 hm hn with h | h
      · exact le_antisymm h ((hPmin n).2 ⟨(hPmin m).1.1, bot_le⟩ h)
      · exact le_antisymm ((hPmin m).2 ⟨(hPmin n).1.1, bot_le⟩ h) h
    exact hmn (ι.injective (Subtype.ext heq))
  refine not_isJ2_of_orthogonal a hortho P (fun n => hfP (ι n)) (fun m n hmn => ?_) hJ
  have h0 : a m * a n ∈ P n := by rw [hortho m n hmn]; exact (P n).zero_mem
  exact ((this n).mem_or_mem h0).resolve_right (hfP (ι n))

/-- A J-2 arithmetical domain is a Dedekind domain, hence Noetherian: its local rings are J-2
valuation domains (with finite spectrum). -/
theorem isNoetherianRing_of_isDomain_of_isJ2 [IsDomain R] (hJ : IsJ2 R) (hA : ArithCriterion R) :
    IsNoetherianRing R := by
  have hd := distrib_of_arithCriterion hA
  have hval : ∀ (m : Ideal R) [m.IsMaximal], ValuationRing (Localization.AtPrime m) := by
    intro m _
    have := preValuationRing_localization hd m
    have : IsDomain (Localization.AtPrime m) :=
      IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
    exact {}
  have : IsDedekindDomain R := NotJ2.isDedekindDomain_of_isJ2_of_valuationRing hJ hval
    fun m _ => by
      have : IsDomain (Localization.AtPrime m) :=
        IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
      have := hval m
      exact Or.inr (JTwoChain.finite_primeSpectrum_of_isJ2
        (hJ.of_isLocalization m.primeCompl _))
  infer_instance

/-- A reduced arithmetical J-2 ring is Noetherian: it embeds in the finite product of its
quotients by minimal primes, each a Noetherian (Dedekind) domain. -/
theorem isNoetherianRing_of_isReduced_of_isJ2 [IsReduced R] (hJ : IsJ2 R)
    (hA : ArithCriterion R) : IsNoetherianRing R := by
  classical
  have hfin := finite_minimalPrimes hJ hA
  have : Fintype (minimalPrimes R) := hfin.fintype
  have hquot : ∀ P : minimalPrimes R, IsNoetherian R (R ⧸ (P : Ideal R)) := by
    intro P
    have : (P : Ideal R).IsPrime := P.property.1.1
    have : IsNoetherianRing (R ⧸ (P : Ideal R)) :=
      isNoetherianRing_of_isDomain_of_isJ2 (hJ.of_finiteType inferInstance)
        (arithCriterion_of_surjective _ Ideal.Quotient.mk_surjective hA)
    let l : (R ⧸ (P : Ideal R)) →ₛₗ[Ideal.Quotient.mk (P : Ideal R)] (R ⧸ (P : Ideal R)) :=
      { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact (l.isNoetherian_iff_of_bijective Function.bijective_id).mpr this
  let φ : R →ₗ[R] ∀ P : minimalPrimes R, R ⧸ (P : Ideal R) :=
    LinearMap.pi fun P => (P : Ideal R).mkQ
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hx' : ∀ P : minimalPrimes R, x ∈ (P : Ideal R) := fun P => by
      have := congrFun (LinearMap.mem_ker.mp hx) P
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [φ] using this)
    have : x ∈ nilradical R := by
      change x ∈ Ideal.radical ⊥
      rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      exact fun P hP => hx' ⟨P, hP⟩
    exact (Submodule.mem_bot R).mpr (IsReduced.eq_zero _ ((mem_nilradical).mp this))
  exact isNoetherian_of_injective φ hφ

/-- **T_100754 core.**  An arithmetical (distributive) J-2 ring is Noetherian.  Its local rings are
J-2 chain rings, hence Noetherian (`JTwoValuation.isNoetherianRing_of_isJ2`); `R_red` is Noetherian
(`isNoetherianRing_of_isReduced_of_isJ2`), so every prime is the radical of a finitely generated
ideal; then `isNoetherianRing_of_isJ2_of_locally`. -/
theorem isNoetherianRing_of_isJ2_of_distrib (hJ : IsJ2 R)
    (hd : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K) : IsNoetherianRing R := by
  refine isNoetherianRing_of_isJ2_of_locally hJ (fun P _ => ?_) fun Q hQ => ?_
  · have := preValuationRing_localization hd P
    exact JTwoValuation.isNoetherianRing_of_isJ2 (hJ.of_isLocalization P.primeCompl _)
  · set N := nilradical R
    have hrad : N.IsRadical := Ideal.radical_isRadical ⊥
    have : IsReduced (R ⧸ N) := (Ideal.isRadical_iff_quotient_reduced N).mp hrad
    have hNS : IsNoetherianRing (R ⧸ N) :=
      isNoetherianRing_of_isReduced_of_isJ2 (hJ.of_finiteType inferInstance)
        (arithCriterion_of_surjective _ Ideal.Quotient.mk_surjective
          (arithCriterion_of_distrib hd))
    obtain ⟨T, hT⟩ := (isNoetherianRing_iff_ideal_fg _).mp hNS (Q.map (Ideal.Quotient.mk N))
    have hTmem : ∀ t ∈ T, ∃ r ∈ Q, Ideal.Quotient.mk N r = t := fun t ht =>
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
        (hT ▸ Ideal.subset_span ht)
    choose! r hrQ hr using hTmem
    have hNQ : N ≤ Q := by have := hQ; exact nilradical_le_prime Q
    refine ⟨Ideal.span (r '' T), Submodule.fg_span (T.finite_toSet.image _), ?_, ?_⟩
    · rw [Ideal.span_le]
      rintro _ ⟨t, ht, rfl⟩
      exact hrQ t ht
    · intro x hx
      have hmap : Q.map (Ideal.Quotient.mk N) ≤ (Ideal.span (r '' T)).map (Ideal.Quotient.mk N) := by
        rw [← hT, Ideal.span_le]
        intro t ht
        rw [← hr t ht]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨t, ht, rfl⟩)
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
        (hmap (Ideal.mem_map_of_mem _ hx))
      have hxy : x - y ∈ N := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hyx, sub_self]
      have : x = y + (x - y) := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.le_radical hy)
        (Ideal.radical_mono bot_le hxy)

end J2Noetherian

end DartLean
