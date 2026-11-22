module

public import DartLean.Slop.Excellence.NotJ2Constructions
public import DartLean.Slop.Excellence.FiniteJ0ModelsCriteria
import DartLean.Slop.Excellence.UniversallyJapanese

@[expose] public section

/-! # J-2 chain rings

Consequences of the NN obstruction (`NotJ2.not_isJ2_of_chain`) for rings whose ideals form a
chain.

* `not_isJ2_of_nil_chain`: NN for a **nil** prime `p` — the non-reducedness witnesses NN asks for
  are automatic, so it suffices that the chain `J n` never reaches `p`.
* `exists_maximalIdeal_eq_span_of_isJ2`: a local chain ring with nil maximal ideal that is J-2 has
  principal maximal ideal.
* `finite_primeSpectrum_of_isJ2`, `isPrincipalIdealRing_of_isJ2`: a J-2 valuation domain has
  finitely many primes (ACC: NN at the union of a chain of primes; DCC: the regular locus of
  `V ⧸ ⋂ Qₙ` is an open neighbourhood of the generic point), hence is a field or a DVR.  This
  removes the "countable or finite spectrum" side condition of `NotJ2.isPrincipalIdealRing_of_isJ2`.
* `not_isJ2_of_chainRing`: a local chain ring with a nonzero nil prime `N` that is not maximal is
  not J-2.
-/

universe u

namespace DartLean

namespace JTwoChain

open IsLocalRing NotJ2

section Nil

variable {R : Type u} [CommRing R]

/-- An ideal strictly inside a nil ideal has non-reduced quotient. -/
theorem exists_notMem_sq_mem_of_lt {p J : Ideal R} (hnil : ∀ x ∈ p, IsNilpotent x) (hlt : J < p) :
    ∃ x, x ∉ J ∧ x ^ 2 ∈ J := by
  classical
  obtain ⟨y, hyp, hyJ⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨k, hk⟩ := hnil y hyp
  have hex : ∃ j, y ^ j ∈ J := ⟨k, by rw [hk]; exact J.zero_mem⟩
  have hj : y ^ Nat.find hex ∈ J := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hj
    exact hyJ (by simpa using J.mul_mem_left y hj)
  have hj1 : Nat.find hex ≠ 1 := by
    intro h1
    rw [h1, pow_one] at hj
    exact hyJ hj
  refine ⟨y ^ (Nat.find hex - 1), Nat.find_min hex (by omega), ?_⟩
  rw [← pow_mul]
  exact J.pow_mem_of_pow_mem hj (by omega)

/-- **NN at a nil prime.**  Let `(R, 𝔪)` be local, `p` a nil prime with `R ⧸ p` regular, and
`J 0 ⊆ J 1 ⊆ ⋯` ideals exhausting `p`, none equal to `p`.  Then `R` is not J-2. -/
theorem not_isJ2_of_nil_chain [IsLocalRing R] (p : Ideal R) [p.IsPrime] [IsRegularRing (R ⧸ p)]
    (hnil : ∀ x ∈ p, IsNilpotent x) (J : ℕ → Ideal R) (hmono : Monotone J)
    (hJp : ∀ n, J n ≤ p) (hcov : ∀ t ∈ p, ∃ n, t ∈ J n) (hne : ∀ n, J n ≠ p) : ¬ IsJ2 R :=
  not_isJ2_of_chain p J hmono hJp hcov fun n =>
    exists_notMem_sq_mem_of_lt hnil (lt_of_le_of_ne (hJp n) (hne n))

end Nil

section ChainRing

variable {S : Type u} [CommRing S]

/-- In a ring whose principal ideals form a chain, divisibility is total. -/
theorem dvd_total_of_total (htot : ∀ I J : Ideal S, I ≤ J ∨ J ≤ I) (x y : S) : x ∣ y ∨ y ∣ x := by
  rcases htot (Ideal.span {x}) (Ideal.span {y}) with h | h
  · exact Or.inr (Ideal.mem_span_singleton.mp (h (Ideal.mem_span_singleton_self x)))
  · exact Or.inl (Ideal.mem_span_singleton.mp (h (Ideal.mem_span_singleton_self y)))

variable [IsLocalRing S]

/-- In a local chain ring with non-principal maximal ideal, every `c ∈ 𝔪` is divisible by the
square of some `y ∈ 𝔪`. -/
theorem exists_sq_dvd (htot : ∀ I J : Ideal S, I ≤ J ∨ J ≤ I)
    (hnp : ∀ γ : S, maximalIdeal S ≠ Ideal.span {γ}) {c : S} (hc : c ∈ maximalIdeal S) :
    ∃ y ∈ maximalIdeal S, y ^ 2 ∣ c := by
  have hle : ¬ maximalIdeal S ≤ Ideal.span {c} := fun hle =>
    hnp c (le_antisymm hle (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hc))
  obtain ⟨d, hd, hdc⟩ := Set.not_subset.mp hle
  rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hdc
  obtain ⟨e, he⟩ := (dvd_total_of_total htot c d).resolve_left hdc
  have heM : e ∈ maximalIdeal S := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, rfl⟩
    exact hdc ⟨↑u⁻¹, by rw [he, mul_assoc, Units.mul_inv, mul_one]⟩
  rcases dvd_total_of_total htot d e with ⟨f, rfl⟩ | ⟨f, rfl⟩
  · exact ⟨d, hd, ⟨f, by rw [he]; ring⟩⟩
  · exact ⟨e, heM, ⟨f, by rw [he]; ring⟩⟩

/-- A J-2 local ring whose ideals form a chain and whose maximal ideal is nil has a
principal maximal ideal.  Otherwise, iterated square roots `b₀ = a`, `b_{n+1}² ∣ bₙ` of a nonzero
`a ∈ 𝔪` give a chain `b₀S ⊆ b₁S ⊆ ⋯` exhausting `𝔪` (a `t ∈ 𝔪` dividing every `bₙ` has
`t^{2ⁿ} ∣ a` for all `n`, impossible as `t` is nilpotent), and NN at the nil prime `𝔪` applies. -/
theorem exists_maximalIdeal_eq_span_of_isJ2 (htot : ∀ I J : Ideal S, I ≤ J ∨ J ≤ I)
    (hnil : ∀ x ∈ maximalIdeal S, IsNilpotent x) (h : IsJ2 S) :
    ∃ γ : S, maximalIdeal S = Ideal.span {γ} := by
  by_contra hnp
  push Not at hnp
  have hne : maximalIdeal S ≠ ⊥ := fun h0 =>
    hnp 0 (by rw [h0, Ideal.span_singleton_eq_bot.mpr rfl])
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let step : maximalIdeal S → maximalIdeal S := fun x =>
    ⟨(exists_sq_dvd htot hnp x.property).choose, (exists_sq_dvd htot hnp x.property).choose_spec.1⟩
  have hstep : ∀ x, ((step x : S)) ^ 2 ∣ x := fun x => (exists_sq_dvd htot hnp x.property).choose_spec.2
  let b : ℕ → maximalIdeal S := fun n => step^[n] ⟨a, ha⟩
  have hbs : ∀ n, b (n + 1) = step (b n) := fun n => Function.iterate_succ_apply' step n _
  have hpow : ∀ n, ((b n : S)) ^ (2 ^ n) ∣ a := by
    intro n
    induction n with
    | zero => simp [b]
    | succ k ih =>
      rw [hbs, pow_succ', pow_mul]
      exact (pow_dvd_pow_of_dvd (hstep (b k)) _).trans ih
  have hdvd : ∀ n, (b (n + 1) : S) ∣ b n := fun n => by
    rw [hbs]
    exact (dvd_pow_self _ two_ne_zero).trans (hstep (b n))
  let _ : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field _
  refine not_isJ2_of_nil_chain (maximalIdeal S) hnil (fun n => Ideal.span {(b n : S)}) ?_ ?_ ?_
    ?_ h
  · exact monotone_nat_of_le_succ fun n => Ideal.span_singleton_le_span_singleton.mpr (hdvd n)
  · intro n
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (b n).property
  · intro t ht
    by_contra hcon
    push Not at hcon
    have htd : ∀ n, t ∣ (b n : S) := fun n =>
      (dvd_total_of_total htot (b n : S) t).resolve_left fun hd =>
        hcon n (Ideal.mem_span_singleton.mpr hd)
    obtain ⟨k, hk⟩ := hnil t ht
    have h1 : t ^ (2 ^ k) ∣ a := (pow_dvd_pow_of_dvd (htd k) _).trans (hpow k)
    have h2 : t ^ (2 ^ k) = 0 := by
      rw [← Nat.sub_add_cancel (Nat.lt_two_pow_self (n := k)).le, pow_add, hk, mul_zero]
    rw [h2, zero_dvd_iff] at h1
    exact ha0 h1
  · intro n heq
    exact hnp _ heq.symm

end ChainRing

section Valuation

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]

omit [IsDomain V] [ValuationRing V] in
/-- **ACC, local form.**  A local valuation domain whose maximal ideal is the union of a strictly
increasing sequence of primes `P₀ ⊊ P₁ ⊊ ⋯` is not J-2: with `xₙ ∈ P_{n+1} \ Pₙ`, the chain
`x₀V ⊆ x₁V ⊆ ⋯` exhausts `𝔪`, and `V ⧸ xₙV` is non-reduced (`x_{n+1}² ∣ xₙ`). -/
theorem not_isJ2_of_primes_cover [NoZeroDivisors V] [PreValuationRing V] [IsLocalRing V] (P : ℕ → Ideal V) (hP : ∀ n, (P n).IsPrime)
    (hlt : ∀ n, P n < P (n + 1)) (hcov : ∀ t ∈ maximalIdeal V, ∃ n, t ∈ P n) : ¬ IsJ2 V := by
  choose x hx using fun n => IsConcreteLE.exists_of_lt (hlt n)
  have hdvd : ∀ n t, t ∈ P n → x n ∣ t := fun n t ht =>
    (ValuationRing.dvd_total (x n) t).resolve_right fun hd =>
      (hx n).2 (Ideal.mem_of_dvd _ hd ht)
  have hxm : ∀ n, x n ∈ maximalIdeal V := fun n =>
    le_maximalIdeal (hP (n + 1)).ne_top (hx n).1
  let _ : Field (V ⧸ maximalIdeal V) := Ideal.Quotient.field _
  refine not_isJ2_of_chain (maximalIdeal V) (fun n => Ideal.span {x n}) ?_ ?_ ?_ ?_
  · exact monotone_nat_of_le_succ fun n => Ideal.span_singleton_le_span_singleton.mpr
      (hdvd (n + 1) (x n) (hx n).1)
  · intro n
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hxm n
  · intro t ht
    obtain ⟨n, hn⟩ := hcov t ht
    exact ⟨n, Ideal.mem_span_singleton.mpr (hdvd n t hn)⟩
  · intro n
    set z := x (n + 1)
    have hz2 : z ^ 2 ∉ P (n + 1) := fun h => (hx (n + 1)).2 ((hP (n + 1)).mem_of_pow_mem 2 h)
    obtain ⟨w, hw⟩ : z ^ 2 ∣ x n := (ValuationRing.dvd_total (z ^ 2) (x n)).resolve_right
      fun hd => hz2 (Ideal.mem_of_dvd _ hd (hx n).1)
    have hxn0 : x n ≠ 0 := fun h0 => (hx n).2 (h0 ▸ (P n).zero_mem)
    refine ⟨z * w, ?_, ?_⟩
    · rw [Ideal.mem_span_singleton]
      rintro ⟨r, hr⟩
      have hzw0 : z * w ≠ 0 := fun h0 => hxn0 (by rw [hw, sq, mul_assoc, h0, mul_zero])
      have h1 : z * w * (1 - z * r) = 0 := by
        rw [mul_sub, mul_one]; nth_rewrite 1 [hr, hw]; ring
      have h2 : 1 - z * r = 0 := (mul_eq_zero.mp h1).resolve_left hzw0
      have hzr : z * r = 1 := by rw [sub_eq_zero] at h2; exact h2.symm
      have hzu : IsUnit z := ⟨⟨z, r, hzr, by rw [mul_comm]; exact hzr⟩, rfl⟩
      exact (mem_maximalIdeal z).mp (hxm (n + 1)) hzu
    · rw [Ideal.mem_span_singleton]
      exact ⟨w, by rw [hw]; ring⟩

/-- **ACC on primes.**  A J-2 valuation domain has no strictly increasing sequence of primes. -/
theorem not_strictMono_primes_of_isJ2 (h : IsJ2 V) (P : ℕ → Ideal V) (hP : ∀ n, (P n).IsPrime)
    (hlt : ∀ n, P n < P (n + 1)) : False := by
  have hmono : Monotone P := monotone_nat_of_le_succ fun n => (hlt n).le
  set Q : Ideal V := ⨆ n, P n with hQ
  have hmemQ : ∀ {t}, t ∈ Q ↔ ∃ n, t ∈ P n := fun {t} =>
    Submodule.mem_iSup_of_directed _ hmono.directed_le
  have hPQ : ∀ n, P n ≤ Q := fun n => le_iSup P n
  have hQp : Q.IsPrime := by
    refine ⟨fun htop => ?_, fun {a b} hab => ?_⟩
    · obtain ⟨n, hn⟩ := hmemQ.mp ((Ideal.eq_top_iff_one _).mp htop)
      exact (hP n).ne_top ((Ideal.eq_top_iff_one _).mpr hn)
    · obtain ⟨n, hn⟩ := hmemQ.mp hab
      rcases (hP n).mem_or_mem hn with ha | hb
      · exact Or.inl (hPQ n ha)
      · exact Or.inr (hPQ n hb)
  let W := Localization.AtPrime Q
  have hW : IsJ2 W := h.of_isLocalization Q.primeCompl W
  have : ValuationRing W := NotJ2.valuationRing_localization_atPrime Q
  have hdisj : ∀ n, Disjoint (Q.primeCompl : Set V) (P n) := fun n =>
    Set.disjoint_left.mpr fun t ht htP => ht (hPQ n htP)
  refine not_isJ2_of_primes_cover (fun n => (P n).map (algebraMap V W))
    (fun n => IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl W (P n) (hP n) (hdisj n))
    (fun n => ?_) (fun t ht => ?_) hW
  · refine lt_of_le_of_ne (Ideal.map_mono (hlt n).le) fun heq => (hlt n).ne ?_
    have h1 := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl W (hP n) (hdisj n)
    have h2 := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl W (hP (n + 1))
      (hdisj (n + 1))
    rw [← h1, ← h2, heq]
  · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl t
    have haQ : a ∈ Q := (IsLocalization.AtPrime.mk'_mem_maximal_iff W Q a s).mp ht
    obtain ⟨n, hn⟩ := hmemQ.mp haQ
    refine ⟨n, ?_⟩
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hn)

/-- A quotient of a valuation ring by a prime is a valuation domain. -/
theorem valuationRing_quotient (P : Ideal V) [P.IsPrime] : ValuationRing (V ⧸ P) := by
  rw [ValuationRing.iff_dvd_total]
  constructor
  intro a b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rcases ValuationRing.dvd_total a b with hd | hd
  · exact Or.inl (map_dvd _ hd)
  · exact Or.inr (map_dvd _ hd)

/-- **DCC on primes.**  A J-2 valuation domain has no strictly decreasing sequence of primes: with
`P = ⋂ Qₙ`, the regular locus of `V ⧸ P` is open and contains the generic point, so it contains
some `Q_N ⧸ P`; but `(V ⧸ P)_{Q_N}` is then a Noetherian valuation domain, i.e. a PID, in which
the nonzero prime `Q_{N+1}` would be maximal. -/
theorem not_strictAnti_primes_of_isJ2 (h : IsJ2 V) (Q : ℕ → Ideal V) (hQ : ∀ n, (Q n).IsPrime)
    (hlt : ∀ n, Q (n + 1) < Q n) : False := by
  have hanti : Antitone Q := antitone_nat_of_succ_le fun n => (hlt n).le
  set P : Ideal V := ⨅ n, Q n with hPdef
  have hPQ : ∀ n, P ≤ Q n := fun n => iInf_le Q n
  have hPp : P.IsPrime := by
    refine ⟨fun htop => ?_, fun {a b} hab => ?_⟩
    · exact (hQ 0).ne_top (top_le_iff.mp (htop ▸ hPQ 0))
    · by_contra hcon
      push Not at hcon
      obtain ⟨ha, hb⟩ := hcon
      simp only [hPdef, Submodule.mem_iInf, not_forall] at ha hb
      obtain ⟨m, hm⟩ := ha
      obtain ⟨k, hk⟩ := hb
      rcases (hQ (max m k)).mem_or_mem (Submodule.mem_iInf _ |>.mp hab (max m k)) with h1 | h1
      · exact hm (hanti (le_max_left m k) h1)
      · exact hk (hanti (le_max_right m k) h1)
  let D := V ⧸ P
  have hD : IsJ2 D := h.of_finiteType (inferInstance : Algebra.FiniteType V (V ⧸ P))
  have : ValuationRing D := valuationRing_quotient P
  have hopen : IsOpen (regularLocus D) :=
    isClosed_compl_iff.mp (hD D (inferInstance : Algebra.FiniteType D D))
  obtain ⟨-, ⟨g, rfl⟩, hgen, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (FiniteJ0Models.bot_mem_regularLocus D) hopen
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective g
  have hfP : f ∉ P := by
    intro hf
    change Ideal.Quotient.mk P f ∉ (⊥ : Ideal D) at hgen
    apply hgen
    rw [Ideal.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
  simp only [hPdef, Submodule.mem_iInf, not_forall] at hfP
  obtain ⟨N, hN⟩ := hfP
  have hker : ∀ n, RingHom.ker (Ideal.Quotient.mk P) ≤ Q n := fun n => by
    rw [Ideal.mk_ker]; exact hPQ n
  have hqp : ∀ n, ((Q n).map (Ideal.Quotient.mk P)).IsPrime := fun n =>
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (hker n)
  have hcomap : ∀ n, ((Q n).map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = Q n :=
    fun n => Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective _ |>.trans
      (sup_eq_left.mpr (hker n))
  let q : Ideal D := (Q N).map (Ideal.Quotient.mk P)
  have hq : q.IsPrime := hqp N
  have hreg : (⟨q, hq⟩ : PrimeSpectrum D) ∈ regularLocus D := by
    apply hsub
    change Ideal.Quotient.mk P f ∉ q
    intro hfq
    apply hN
    have := Ideal.mem_comap.mpr hfq
    rwa [hcomap N] at this
  let L := Localization.AtPrime q
  have hL : IsRegularLocalRing L := hreg
  have : ValuationRing L := NotJ2.valuationRing_localization_atPrime q
  have : IsPrincipalIdealRing L := inferInstance
  let q₁ : Ideal D := (Q (N + 1)).map (Ideal.Quotient.mk P)
  have hq₁ : q₁.IsPrime := hqp (N + 1)
  have hq₁q : q₁ ≤ q := Ideal.map_mono (hlt N).le
  have hdisj : Disjoint (q.primeCompl : Set D) q₁ :=
    Set.disjoint_left.mpr fun t ht htq => ht (hq₁q htq)
  let r : Ideal L := q₁.map (algebraMap D L)
  have hr : r.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl L q₁ hq₁ hdisj
  have hrc : r.comap (algebraMap D L) = q₁ :=
    IsLocalization.under_map_of_isPrime_disjoint q.primeCompl L hq₁ hdisj
  have hr0 : r ≠ ⊥ := by
    intro h0
    have h1 : q₁ ≤ ⊥ := by
      rw [← hrc, h0]
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_bot] at hx
      exact (Ideal.mem_bot).mpr ((IsLocalization.to_map_eq_zero_iff L (M := q.primeCompl)
        (Ideal.primeCompl_le_nonZeroDivisors q)).mp hx)
    have h2 : Q (N + 1) ≤ P := by
      intro x hx
      have := h1 (Ideal.mem_map_of_mem _ hx)
      rwa [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact (hlt (N + 1)).not_ge (h2.trans (hPQ (N + 2)))
  have hrmax : r.IsMaximal := hr.isMaximal hr0
  have hreq : r = maximalIdeal L := IsLocalRing.eq_maximalIdeal hrmax
  have hmc : (maximalIdeal L).comap (algebraMap D L) = q :=
    IsLocalization.AtPrime.under_maximalIdeal L q
  have : q₁ = q := by rw [← hrc, hreq, hmc]
  apply (hlt N).ne
  rw [← hcomap N, ← hcomap (N + 1)]
  exact congrArg _ this

/-- **A J-2 valuation domain has finitely many primes** (ACC and DCC on its chain of primes). -/
theorem finite_primeSpectrum_of_isJ2 (h : IsJ2 V) : Finite (PrimeSpectrum V) := by
  classical
  let _ : LinearOrder (PrimeSpectrum V) :=
    { (inferInstance : PartialOrder (PrimeSpectrum V)) with
      le_total := fun p q => (ValuationRing.le_total_ideal (A := V)).total p.asIdeal q.asIdeal
      toDecidableLE := Classical.decRel _ }
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  obtain ⟨f, hf | hf⟩ := Infinite.exists_strictMono_or_strictAnti (PrimeSpectrum V)
  · exact not_strictMono_primes_of_isJ2 h (fun n => (f n).asIdeal) (fun n => (f n).isPrime)
      fun n => hf (Nat.lt_succ_self n)
  · exact not_strictAnti_primes_of_isJ2 h (fun n => (f n).asIdeal) (fun n => (f n).isPrime)
      fun n => hf (Nat.lt_succ_self n)

/-- **A J-2 valuation domain is a field or a DVR** (no countability or finite-dimensionality
hypothesis; compare `NotJ2.isPrincipalIdealRing_of_isJ2`). -/
theorem isPrincipalIdealRing_of_isJ2 (h : IsJ2 V) : IsPrincipalIdealRing V :=
  NotJ2.isPrincipalIdealRing_of_isJ2 h (Or.inr (finite_primeSpectrum_of_isJ2 h))

end Valuation

section Main

variable {T : Type u} [CommRing T] [IsLocalRing T]

/-- **Non-reduced case.**  Let `T` be a local ring whose ideals form a chain, and `N` a
nonzero nil prime of `T` that is not maximal.  Then `T` is not J-2.

Proof.
* `D = T ⧸ N` is a J-2 valuation domain, hence a DVR (`isPrincipalIdealRing_of_isJ2`); lift a
  uniformizer to `t ∈ T`.  Krull's intersection theorem in `D` gives: every `w ∉ N` divides some
  `tᵐ`; and the chain condition gives: every `x ∈ N` is `tⁿ y` with `y ∈ N`, for every `n`.
* `T_N` is a local chain ring with nil maximal ideal, J-2, so its maximal ideal is `c·T_N` with
  `c ∈ N` (`exists_maximalIdeal_eq_span_of_isJ2`).
* `Jₙ = {x ∈ N | tⁿ x ∈ cT}` is an increasing chain exhausting `N` (first bullet), never equal to
  `N` (second bullet, with `N ≠ 0`); NN at the nil prime `N` with regular quotient `D` refutes J-2.
-/
theorem not_isJ2_of_chainRing (htot : ∀ I J : Ideal T, I ≤ J ∨ J ≤ I) (N : Ideal T) [N.IsPrime]
    (hnil : ∀ x ∈ N, IsNilpotent x) (hN0 : N ≠ ⊥) (hNm : N ≠ maximalIdeal T) : ¬ IsJ2 T := by
  intro h
  have hNle : N ≤ maximalIdeal T := le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
  -- the quotient `D = T ⧸ N` is a DVR
  let D := T ⧸ N
  have hD : IsJ2 D := h.of_finiteType (inferInstance : Algebra.FiniteType T (T ⧸ N))
  have : ValuationRing D := by
    rw [ValuationRing.iff_dvd_total]
    constructor
    intro a b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rcases dvd_total_of_total htot a b with hd | hd
    · exact Or.inl (map_dvd _ hd)
    · exact Or.inr (map_dvd _ hd)
  have : IsPrincipalIdealRing D := isPrincipalIdealRing_of_isJ2 hD
  have : IsLocalRing D := .of_surjective' _ Ideal.Quotient.mk_surjective
  obtain ⟨ϖ, hϖ⟩ := (IsPrincipalIdealRing.principal (maximalIdeal D)).principal
  rw [Ideal.submodule_span_eq] at hϖ
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective ϖ
  have hmk : ∀ x : T, Ideal.Quotient.mk N x ∈ maximalIdeal D ↔ x ∈ maximalIdeal T := by
    intro x
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, not_iff_not]
    refine ⟨fun hu => ?_, fun hu => hu.map _⟩
    by_contra hx
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, ← map_one (Ideal.Quotient.mk N), Ideal.Quotient.eq] at hv
    have h1 : x * v ∈ maximalIdeal T :=
      Ideal.mul_mem_right _ _ ((mem_maximalIdeal x).mpr hx)
    exact (maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).mpr
      (by simpa using Ideal.sub_mem _ h1 (hNle hv)))
  have htN : t ∉ N := by
    intro htN
    obtain ⟨u, hu, huN⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hNle hNm)
    have h1 : Ideal.Quotient.mk N u ∈ maximalIdeal D := (hmk u).mpr hu
    rw [hϖ, Ideal.Quotient.eq_zero_iff_mem.mpr htN, Ideal.span_singleton_eq_bot.mpr rfl,
      Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact huN h1
  have htm : t ∈ maximalIdeal T := (hmk t).mp (hϖ ▸ Ideal.mem_span_singleton_self _)
  -- every `w ∉ N` divides a power of `t`
  have hF1 : ∀ w ∉ N, ∃ m, t ^ m ∈ Ideal.span {w} := by
    intro w hw
    have hw0 : Ideal.Quotient.mk N w ≠ 0 := fun h0 => hw (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal D)
      (maximalIdeal.isMaximal D).ne_top
    have : ∃ n, Ideal.Quotient.mk N w ∉ (maximalIdeal D) ^ n := by
      by_contra hcon
      push Not at hcon
      apply hw0
      rw [← Ideal.mem_bot, ← hK, Ideal.mem_iInf]
      exact hcon
    obtain ⟨n, hn⟩ := this
    refine ⟨n, ?_⟩
    rcases htot (Ideal.span {w}) (Ideal.span {t ^ n}) with hle | hle
    · exfalso
      apply hn
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.mem_span_singleton_self w))
      rw [hϖ, Ideal.span_singleton_pow, Ideal.mem_span_singleton, hr, map_mul, map_pow]
      exact dvd_mul_right _ _
    · exact hle (Ideal.mem_span_singleton_self _)
  -- every `x ∈ N` is divisible by every power of `t`, with quotient in `N`
  have hF2 : ∀ x ∈ N, ∀ n : ℕ, ∃ y ∈ N, x = t ^ n * y := by
    intro x hx n
    have htn : t ^ n ∉ N := fun h1 => htN (Ideal.IsPrime.mem_of_pow_mem ‹_› n h1)
    rcases htot (Ideal.span {x}) (Ideal.span {t ^ n}) with hle | hle
    · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.mem_span_singleton_self x))
      refine ⟨y, ?_, hy⟩
      rcases Ideal.IsPrime.mem_or_mem ‹_› (hy ▸ hx : t ^ n * y ∈ N) with h1 | h1
      · exact absurd h1 htn
      · exact h1
    · exfalso
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.mem_span_singleton_self _))
      exact htn (hy ▸ Ideal.mul_mem_right _ _ hx)
  -- the localization `T_N`
  let S := Localization.AtPrime N
  have hS : IsJ2 S := h.of_isLocalization N.primeCompl S
  have htotS : ∀ I J : Ideal S, I ≤ J ∨ J ≤ I := by
    intro I J
    rcases htot (I.comap (algebraMap T S)) (J.comap (algebraMap T S)) with hle | hle
    · left
      rw [← IsLocalization.map_under N.primeCompl S I, ← IsLocalization.map_under N.primeCompl S J]
      exact Ideal.map_mono hle
    · right
      rw [← IsLocalization.map_under N.primeCompl S I, ← IsLocalization.map_under N.primeCompl S J]
      exact Ideal.map_mono hle
  have hnilS : ∀ x ∈ maximalIdeal S, IsNilpotent x := by
    intro x hx
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq N.primeCompl x
    have ha : a ∈ N := (IsLocalization.AtPrime.mk'_mem_maximal_iff S N a s).mp hx
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact (Commute.all _ _).isNilpotent_mul_right ((hnil a ha).map _)
  obtain ⟨γ, hγ⟩ := exists_maximalIdeal_eq_span_of_isJ2 htotS hnilS hS
  obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq N.primeCompl γ
  have hcN : c ∈ N := (IsLocalization.AtPrime.mk'_mem_maximal_iff S N c s).mp
    (hγ ▸ Ideal.mem_span_singleton_self _)
  have hγc : maximalIdeal S = Ideal.span {algebraMap T S c} := by
    rw [hγ, IsLocalization.mk'_eq_mul_mk'_one]
    have h1 : IsLocalization.mk' S (1 : T) s * algebraMap T S s = 1 := by
      rw [IsLocalization.mk'_spec, map_one]
    exact Ideal.span_singleton_mul_right_unit ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩ _
  -- the chain `Jₙ = {x ∈ N | x tⁿ ∈ cT}`
  let J : ℕ → Ideal T := fun n => N ⊓ (Ideal.span {c}).colon {t ^ n}
  have hmemJ : ∀ n x, x ∈ J n ↔ x ∈ N ∧ x * t ^ n ∈ Ideal.span {c} := by
    intro n x
    simp only [J, Ideal.mem_inf, Submodule.mem_colon_singleton, smul_eq_mul]
  refine not_isJ2_of_nil_chain N hnil J ?_ (fun n => inf_le_left) ?_ ?_ h
  · refine monotone_nat_of_le_succ fun n x hx => ?_
    rw [hmemJ] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ hx.2
  · intro x hx
    have hxS : algebraMap T S x ∈ maximalIdeal S :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff S N x).mpr hx
    rw [hγc, Ideal.mem_span_singleton'] at hxS
    obtain ⟨z, hz⟩ := hxS
    obtain ⟨r, s', rfl⟩ := IsLocalization.exists_mk'_eq N.primeCompl z
    rw [IsLocalization.mk'_eq_mul_mk'_one, mul_assoc, mul_comm _ (algebraMap T S c), ← mul_assoc,
      ← map_mul, ← IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.mk'_eq_iff_eq_mul,
      ← map_mul, IsLocalization.eq_iff_exists N.primeCompl] at hz
    obtain ⟨u, hu⟩ := hz
    have hw : (u : T) * s' ∉ N := fun hm =>
      ((Ideal.IsPrime.mem_or_mem ‹_› hm).elim u.property s'.property)
    obtain ⟨m, hm⟩ := hF1 _ hw
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hm
    refine ⟨m, (hmemJ m x).mpr ⟨hx, ?_⟩⟩
    rw [← hv, Ideal.mem_span_singleton]
    exact ⟨v * u * r, by linear_combination (-v) * hu⟩
  · intro n heq
    obtain ⟨z, hzN, hz0, hzc⟩ : ∃ z ∈ N, z ≠ 0 ∧ (c = 0 ∨ c = z) := by
      by_cases hc0 : c = 0
      · obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
        exact ⟨z, hz, hz0, Or.inl hc0⟩
      · exact ⟨c, hcN, hc0, Or.inr rfl⟩
    obtain ⟨y, hyN, rfl⟩ := hF2 z hzN (n + 1)
    have hyJ : y ∈ J n := heq ▸ hyN
    obtain ⟨-, hy⟩ := (hmemJ n y).mp hyJ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy
    rcases hzc with hc | hc
    · apply hz0
      rw [hc, mul_zero] at hr
      rw [pow_succ, mul_comm (t ^ n), mul_assoc, mul_comm (t ^ n), ← hr, mul_zero]
    · have hunit : IsUnit (1 - t * r) := by
        by_contra hnu
        have h2 : 1 - t * r ∈ maximalIdeal T := (mem_maximalIdeal _).mpr hnu
        have h3 : t * r ∈ maximalIdeal T := Ideal.mul_mem_right _ _ htm
        have := Ideal.add_mem _ h2 h3
        rw [sub_add_cancel] at this
        exact (maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).mpr this)
      apply hz0
      have h4 : t ^ (n + 1) * y * (1 - t * r) = 0 := by
        rw [hc] at hr
        linear_combination (-t) * hr
      exact (hunit.mul_left_eq_zero).mp h4

end Main

end JTwoChain

end DartLean
