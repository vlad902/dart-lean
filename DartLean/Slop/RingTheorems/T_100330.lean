module

public import DartLean.Slop.Socle.MarkovMaxPIPrime
public import DartLean.Slop.PI.PIVRing
public import DartLean.Slop.RingProperties.P_16.Def
public import DartLean.Slop.RingProperties.P_16.VonNeumannRegular
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.RingTheorems.T_100189
public import DartLean.Slop.RingTheorems.T_145

@[expose] public section

universe u

namespace DartLean

/-! # `T_100330` — fully prime PI rings are simple Artinian; fully semiprime PI rings are regular

**Source** (extended here, so not the rule's citation): W. D. Blair and H. Tsutsui, *Fully prime rings*, Comm.
Algebra **22** (1994), no. 13, 5389–5400, **Theorem 3.3**: a fully prime PI ring is simple
Artinian (finite-dimensional central simple).  Blair–Tsutsui Example 3.2 shows PI is needed.

**Generalization (beyond the source).**  `T_100330`: a PI ring is fully semiprime (= fully
idempotent, `PROP_000016`) iff it is von Neumann regular (`⟸` holds for all rings).  Proof of `⟹`: a prime factor `A = R ⧸ P` is prime,
fully semiprime and PI.  By Rowen's theorem (`PIRowen.exists_mem_center`) a nonzero ideal of `A`
contains a nonzero central `c`; full semiprimeness puts `c ∈ A c²`, `c = x c²`, and primeness
makes `c` a unit — so `A` is simple (`isSimpleRing_of_P_9_of_P_16_of_P_51`), hence simple
Artinian by Kaplansky's theorem, hence regular.  J. W. Fisher and R. L. Snider, *On the von
Neumann regularity of rings with regular prime factor rings*, Pacific J. Math. **54** (1974)
135–144, **Corollary 1.3** (`PIVRing.isVonNeumannRegular_of_factorSemiprime_of_forall_isPrimeIdeal`)
lifts regularity to `R`.  The entry follows: a nontrivial fully prime ring is prime and fully
semiprime, and a prime fully-semiprime PI ring is simple Artinian (`P_4_of_P_9_of_P_16_of_P_51`,
which also needs only primeness, not full primeness).  `Nontrivial R` is needed for the entry's
row (the zero ring is vacuously fully prime and PI but not simple). -/

variable {R : Type u} [Ring R]

namespace FullySemiprimePI

/-- Full semiprimeness descends along surjective ring homomorphisms. -/
theorem P_16_of_surjective {S : Type u} [Ring S] (f : R →+* S) (hf : Function.Surjective f)
    (h : P_16 R) : P_16 S := by
  intro J hJ
  rw [semiprime_quotient_iff]
  intro b hb
  obtain ⟨a, rfl⟩ := hf b
  have hI : TwoSidedIdeal.comap f J ≠ ⊤ := by
    intro hc
    refine hJ (TwoSidedIdeal.eq_top J ?_)
    have h1 : (1 : R) ∈ TwoSidedIdeal.comap f J := hc ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_comap] at h1
    simpa using h1
  have hmem := (semiprime_quotient_iff _).mp (h _ hI) a fun r => by
    rw [TwoSidedIdeal.mem_comap]
    simpa using hb (f r)
  rwa [TwoSidedIdeal.mem_comap] at hmem

/-- A nontrivial fully prime ring is prime. -/
theorem P_9_of_P_17 [Nontrivial R] (h : P_17 R) : P_9 R := by
  have h9 := (prime_quotient_iff ⊥).mp (h ⊥ bot_ne_top)
  intro a b hab
  simpa using h9 a b fun r => by simp [hab r]

/-- In a prime, fully semiprime ring, a nonzero central element is a unit: `c ∈ A c²` by full
semiprimeness, and `(1 - x c) A c = 0` forces `x c = 1`. -/
theorem exists_mul_eq_one_of_central (h9 : P_9 R) (h16 : P_16 R) {c : R}
    (hc : c ∈ Subring.center R) (hc0 : c ≠ 0) : ∃ x : R, x * c = 1 := by
  have hcom := Subring.mem_center_iff.mp hc
  have hcc : ∀ g : R, g * (c * c) = c * c * g := fun g => by
    rw [← mul_assoc, hcom g, mul_assoc, hcom g, ← mul_assoc]
  let I : Ideal R := Ideal.span {c * c}
  have : I.IsTwoSided := ⟨fun {a} b ha => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    refine Ideal.mem_span_singleton'.mpr ⟨y * b, ?_⟩
    rw [mul_assoc, mul_assoc, hcc b]⟩
  have hcI : c ∈ I := factorSemiprime_of_P_16 h16 I inferInstance c fun r => by
    refine Ideal.mem_span_singleton'.mpr ⟨r, ?_⟩
    rw [hcc r, mul_assoc, mul_assoc, hcom r]
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hcI
  refine ⟨x, ?_⟩
  rcases h9 (1 - x * c) c (fun r => by
    rw [mul_assoc, hcom r, ← mul_assoc, sub_mul, one_mul, mul_assoc, hx, sub_self, zero_mul])
    with h | h
  · exact (sub_eq_zero.mp h).symm
  · exact absurd h hc0

/-- A nontrivial prime, fully semiprime PI ring is simple. -/
theorem isSimpleRing_of_P_9_of_P_16_of_P_51 [Nontrivial R] (h9 : P_9 R) (h16 : P_16 R)
    (h51 : P_51 R) : IsSimpleRing R := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.mpr fun hI => ?_
  obtain ⟨c, hcI, hc0, hc⟩ := PIRowen.exists_mem_center (T_29 h9) h51 hI
  obtain ⟨x, hx⟩ := exists_mul_eq_one_of_central h9 h16 hc hc0
  exact TwoSidedIdeal.eq_top I (hx ▸ I.mul_mem_left x c hcI)

/-- A nontrivial prime, fully semiprime PI ring is simple Artinian. -/
theorem P_4_of_P_9_of_P_16_of_P_51 [Nontrivial R] (h9 : P_9 R) (h16 : P_16 R) (h51 : P_51 R) :
    P_4 R :=
  have := isSimpleRing_of_P_9_of_P_16_of_P_51 h9 h16 h51
  Kaplansky.P_4_of_P_74_of_P_51 (T_18 (R := R) this).1 h51

/-- A fully semiprime PI ring satisfies Markov's condition (3): prime images are simple. -/
theorem primesSimple_of_P_16_of_P_51 (h16 : P_16 R) (h51 : P_51 R) :
    MarkovMaxPI.PrimesSimple R := fun _ _ f hf _ h9 =>
  isSimpleRing_of_P_9_of_P_16_of_P_51 h9 (P_16_of_surjective f hf h16) (P_51_of_surjective f hf h51)

/-- Fully semiprime PI rings are von Neumann regular (the `⟹` half of `T_100330`). -/
theorem isVonNeumannRegular_of_P_16_of_P_51 (h16 : P_16 R) (h51 : P_51 R) : P_14 R := by
  have hps := primesSimple_of_P_16_of_P_51 h16 h51
  refine PIVRing.isVonNeumannRegular_of_factorSemiprime_of_forall_isPrimeIdeal
    (factorSemiprime_of_P_16 h16) fun P hP a => ?_
  obtain ⟨hnt, h9⟩ := MarkovMaxPI.quotient_of_isPrimeIdeal hP
  obtain ⟨_, hart⟩ := MarkovMaxPI.P_4_of_primesSimple hps h51 P.ringCon.mk'
    P.ringCon.mk'_surjective h9
  have : IsSemisimpleRing P.ringCon.Quotient :=
    IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr hart
  obtain ⟨y, hy⟩ := isVonNeumannRegular_of_isSemisimpleRing _ (P.ringCon.mk' a)
  obtain ⟨y, rfl⟩ := P.ringCon.mk'_surjective y
  refine ⟨y, ?_⟩
  rw [← MarkovMaxPI.mk'_eq_zero_iff, map_sub, map_mul, map_mul, ← hy, sub_self]

end FullySemiprimePI

open FullySemiprimePI in
/-- **T_100330, generalized (`T_100330/LOG.yaml`)**: a PI (`PROP_000051`) ring is fully semiprime
(`PROP_000016`) iff it is von Neumann regular (`PROP_000014`).  `⟸` holds for every ring
(`P_16_of_vonNeumannRegular`). -/
@[dart_ring_theorem]
theorem T_100330 :
    P_51 R ∧ P_16 R ↔ P_51 R ∧ P_14 R :=
  and_congr_right_iff.mpr fun h51 => ⟨fun h16 => isVonNeumannRegular_of_P_16_of_P_51 h16 h51, P_16_of_vonNeumannRegular⟩

open FullySemiprimePI in
/-- **T_100330** (Blair–Tsutsui, Thm 3.3): a nontrivial fully prime (`PROP_000017`) PI
(`PROP_000051`) ring is simple Artinian (`PROP_000004`). -/
theorem T_100330_of_P_17 [Nontrivial R] (h17 : P_17 R) (h51 : P_51 R) : P_4 R :=
  P_4_of_P_9_of_P_16_of_P_51 (P_9_of_P_17 h17) (DartLean.T_145 h17) h51

end DartLean
