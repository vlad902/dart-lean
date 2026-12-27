module

public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.TauCetiBridge.Catenary
public import MathlibPRs.PR26245.RingTheory.CohenMacaulay.Catenary
public import MathlibPRs.PR28599.RingTheory.CohenMacaulay.Polynomial

@[expose] public section

namespace DartLean

universe u

/-! # Catenary machinery: graded orders, order-convex subsets, and Cohen-Macaulay rings

This file develops what is needed to prove that a Cohen-Macaulay ring is universally catenary
(DART `LOG_000352`, `T_352`), in three layers.

* **Order theory.** `isCatenaryOrder_of_grade`: a preorder carrying a strictly monotone
  `ℕ`-valued grading that jumps by exactly one across every covering relation is
  `IsCatenaryOrder` (the pair-local notion of `P_131`).  `IsCatenaryOrder.subtype`: catenarity
  passes to order-convex (`Set.OrdConnected`) subsets.  `isCatenaryOrder_quotient`: a quotient of
  a catenary ring is catenary.
* **Commutative algebra.** `height_eq_height_add_one_of_covBy`: in a Noetherian Cohen-Macaulay
  ring, `p ⋖ q` forces `ht q = ht p + 1`.  This is Matsumura, *Commutative Ring Theory*,
  Theorem 17.4(ii) (`ht P - ht Q = ht(P/Q)` for `Q ⊆ P` in a CM ring), which he deduces from
  17.4(i), the dimension formula `ht I + dim A/I = dim A` for a CM *local* ring — available here
  as `Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim` (mathlib PR #26245).
* **Assembly.** `isUniversallyCatenaryRing_of_isCohenMacaulayRing`: Matsumura Theorem 17.9
  ("any quotient of a CM ring is universally catenary"), whose proof is exactly 17.4 plus 17.7
  (`R` CM ⟹ `R[X]` CM, mathlib PR #28599).
-/

section Order

variable {α : Type*} [PartialOrder α]

/-- A grading that jumps by one across covers is determined along a saturated chain:
`h q = h p + length`. -/
theorem grade_eq_of_isSaturatedChain {h : α → ℕ}
    (hcov : ∀ ⦃x y : α⦄, x ⋖ y → h y = h x + 1) {p q : α} {s : LTSeries α}
    (hs : IsSaturatedChain p q s) : h q = h p + s.length := by
  obtain ⟨hhead, hlast, hstep⟩ := hs
  have key : ∀ (i : ℕ) (hi : i ≤ s.length), h (s ⟨i, by omega⟩) = h p + i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [← hhead]
      rfl
    | succ n ih =>
      intro hi
      have hn : n < s.length := hi
      have hstep' := hcov (hstep ⟨n, hn⟩)
      rw [show ((⟨n, hn⟩ : Fin s.length).castSucc) = (⟨n, by omega⟩ : Fin (s.length + 1)) from rfl,
        show ((⟨n, hn⟩ : Fin s.length).succ) = (⟨n + 1, by omega⟩ : Fin (s.length + 1)) from rfl]
        at hstep'
      rw [hstep', ih (by omega)]
      omega
  have h' := key s.length le_rfl
  rw [← hlast]
  exact h'

/-- **A graded order is catenary.**  If `h : α → ℕ` is strictly monotone and increases by exactly
one across every covering relation, then `α` is catenary in the pair-local sense of `P_131`:
saturated chains exist between comparable elements, and any two between the same pair have the
same length.

Existence is where strict monotonicity is used: it bounds the lengths of chains between `p` and
`q`, so one can walk down from `q` by picking an element of `[p, q)` of maximal grade (which is
then covered by `q`) and recursing. -/
theorem isCatenaryOrder_of_grade (h : α → ℕ)
    (hmono : ∀ ⦃x y : α⦄, x < y → h x < h y)
    (hcov : ∀ ⦃x y : α⦄, x ⋖ y → h y = h x + 1) : IsCatenaryOrder α := by
  classical
  have main : ∀ (n : ℕ) (p q : α), p ≤ q → h q - h p ≤ n →
      ∃ s : LTSeries α, IsSaturatedChain p q s := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p q hpq hn
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · exact ⟨RelSeries.singleton _ p, rfl, rfl, fun i => i.elim0⟩
      · set T : Set ℕ := {m | ∃ x : α, p ≤ x ∧ x < q ∧ h x = m} with hT
        have hne : T.Nonempty := ⟨h p, p, le_rfl, hlt, rfl⟩
        have hbdd : BddAbove T := ⟨h q, by rintro m ⟨x, -, hxq, rfl⟩; exact (hmono hxq).le⟩
        obtain ⟨x, hpx, hxq, hxv⟩ := Nat.sSup_mem hne hbdd
        have hcx : x ⋖ q := by
          refine ⟨hxq, fun y hxy hyq => ?_⟩
          have hle : h y ≤ sSup T := le_csSup hbdd ⟨y, hpx.trans hxy.le, hyq, rfl⟩
          rw [← hxv] at hle
          exact absurd hle (not_le.mpr (hmono hxy))
        have hplex : h p ≤ h x := by
          rcases eq_or_lt_of_le hpx with rfl | h'
          · exact le_rfl
          · exact (hmono h').le
        have hxlt : h x < h q := hmono hxq
        obtain ⟨s, hs1, hs2, hs3⟩ := ih (h x - h p) (by omega) p x hpx le_rfl
        have hsq : s.last < q := by rw [hs2]; exact hcx.1
        refine ⟨s.snoc q hsq, by simpa using hs1, by simp, ?_⟩
        rintro ⟨m, hm⟩
        simp only [RelSeries.snoc_length] at hm
        rcases Nat.lt_or_ge m s.length with hm' | hm'
        · have e1 : (s.snoc q hsq) (⟨m, hm⟩ : Fin (s.snoc q hsq).length).castSucc
              = s ⟨m, by omega⟩ := RelSeries.snoc_castSucc s q hsq ⟨m, by omega⟩
          have e2 : (s.snoc q hsq) (⟨m, hm⟩ : Fin (s.snoc q hsq).length).succ
              = s ⟨m + 1, by omega⟩ := RelSeries.snoc_castSucc s q hsq ⟨m + 1, by omega⟩
          rw [e1, e2]
          exact hs3 ⟨m, hm'⟩
        · obtain rfl : m = s.length := by omega
          have e1 : (s.snoc q hsq) (⟨s.length, hm⟩ : Fin (s.snoc q hsq).length).castSucc = s.last :=
            RelSeries.snoc_castSucc s q hsq (Fin.last s.length)
          have e2 : (s.snoc q hsq) (⟨s.length, hm⟩ : Fin (s.snoc q hsq).length).succ = q :=
            RelSeries.last_snoc' s q hsq
          rw [e1, e2, hs2]
          exact hcx
  refine ⟨fun p q hpq => main (h q - h p) p q hpq le_rfl, fun p q s t hs ht => ?_⟩
  have h1 := grade_eq_of_isSaturatedChain hcov hs
  have h2 := grade_eq_of_isSaturatedChain hcov ht
  omega

variable {s : Set α}

/-- Inside an order-convex set, covering is detected by the ambient order. -/
theorem covBy_coe_iff (hs : s.OrdConnected) {x y : s} : (x : α) ⋖ (y : α) ↔ x ⋖ y := by
  constructor
  · exact fun hxy => ⟨hxy.1, fun z hxz hzy => hxy.2 hxz hzy⟩
  · refine fun hxy => ⟨hxy.1, fun z hxz hzy => ?_⟩
    have hz : z ∈ s := hs.out x.property y.property ⟨hxz.le, hzy.le⟩
    exact hxy.2 (show x < (⟨z, hz⟩ : s) from hxz) (show (⟨z, hz⟩ : s) < y from hzy)

/-- Catenarity passes to order-convex subsets: saturated chains between elements of an
`OrdConnected` set stay inside it, and covering there is covering in the ambient order. -/
theorem IsCatenaryOrder.subtype (hs : s.OrdConnected) (h : IsCatenaryOrder α) :
    IsCatenaryOrder s := by
  obtain ⟨hex, hlen⟩ := h
  have hstrict : StrictMono (Subtype.val : s → α) := fun _ _ hab => hab
  have map_sat : ∀ {p q : s} {u : LTSeries s}, IsSaturatedChain p q u →
      IsSaturatedChain (p : α) (q : α) (u.map Subtype.val hstrict) := by
    rintro p q u ⟨hu1, hu2, hu3⟩
    refine ⟨?_, ?_, fun i => (covBy_coe_iff hs).mpr (hu3 i)⟩
    · rw [LTSeries.head_map, hu1]
    · rw [LTSeries.last_map, hu2]
  constructor
  · rintro p q hpq
    obtain ⟨t, ht1, ht2, ht3⟩ := hex (p : α) (q : α) hpq
    have hmem : ∀ i, t i ∈ s := by
      intro i
      refine hs.out p.property q.property ⟨?_, ?_⟩
      · rw [← ht1]; exact t.head_le i
      · rw [← ht2]; exact t.monotone (Fin.le_last i)
    refine ⟨⟨t.length, fun i => ⟨t i, hmem i⟩, fun i => t.step i⟩, Subtype.ext ht1,
      Subtype.ext ht2, fun i => (covBy_coe_iff hs).mp (ht3 i)⟩
  · intro p q u v hu hv
    exact hlen (p : α) (q : α) _ _ (map_sat hu) (map_sat hv)

end Order

section Ring

variable {S : Type u} [CommRing S]

/-- A quotient of a catenary ring is catenary (Stacks 00NL; TauCeti's `isCatenary_quotient`, read
through `isCatenaryOrder_primeSpectrum_iff`). -/
theorem isCatenaryOrder_quotient (I : Ideal S) (h : IsCatenaryOrder (PrimeSpectrum S)) :
    IsCatenaryOrder (PrimeSpectrum (S ⧸ I)) :=
  have := (isCatenaryOrder_primeSpectrum_iff S).mp h
  (isCatenaryOrder_primeSpectrum_iff _).mpr inferInstance

/-- **Cohen-Macaulay rings jump height by exactly one across covers.**

Matsumura, *Commutative Ring Theory*, Theorem 17.4(ii): for primes `Q ⊆ P` of a CM ring,
`ht P - ht Q = ht (P/Q)`; the covering case `p ⋖ q` is the statement `ht q = ht p + 1`.

Following Matsumura's own proof, we localize at `q` (a CM local ring) and apply the dimension
formula 17.4(i), `ht I + dim A/I = dim A`, to the prime `P = p A_q`: `ht P = ht p`,
`dim A_q = ht q`, and `dim (A_q / P) ≤ 1` because the primes of `A_q ⧸ P` are exactly the primes
of `S` between `p` and `q`, of which the covering relation leaves only two.  The reverse
inequality `ht p + 1 ≤ ht q` is general (`Ideal.height_add_one_le_of_lt_of_isPrime`). -/
theorem height_eq_height_add_one_of_covBy [IsNoetherianRing S] [IsCohenMacaulayRing S]
    {p q : PrimeSpectrum S} (hpq : p ⋖ q) :
    q.asIdeal.height = p.asIdeal.height + 1 := by
  have hlt : p.asIdeal < q.asIdeal := hpq.1
  have := p.isPrime
  have := q.isPrime
  -- the CM local ring `A = S_q`
  set A := Localization.AtPrime q.asIdeal with hA
  have : IsCohenMacaulayLocalRing A := (isCohenMacaulayRing_def S).mp ‹_› q.asIdeal q.isPrime
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing q.asIdeal.primeCompl A ‹_›
  have hdisj : Disjoint (q.asIdeal.primeCompl : Set S) (p.asIdeal : Set S) :=
    Set.disjoint_left.mpr fun x hx hxp => hx (hlt.le hxp)
  set P : Ideal A := p.asIdeal.map (algebraMap S A) with hPdef
  have hPprime : P.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl A p.asIdeal p.isPrime hdisj
  have hPh : P.height = p.asIdeal.height :=
    IsLocalization.height_map_of_disjoint q.asIdeal.primeCompl p.asIdeal hdisj
  have hAdim : ringKrullDim A = (q.asIdeal.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal A
  have key := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim P hPprime.ne_top
  -- `dim (A ⧸ P) ≤ 1`
  have hdim : ringKrullDim (A ⧸ P) ≤ 1 := by
    rw [ringKrullDim_quotient, Order.krullDim_le_one_iff]
    have hmono : ∀ {x y : PrimeSpectrum A}, x ≤ y →
        PrimeSpectrum.comap (algebraMap S A) x ≤ PrimeSpectrum.comap (algebraMap S A) y :=
      fun hxy => Ideal.comap_mono hxy
    have hcomap : ∀ x : PrimeSpectrum A, PrimeSpectrum.comap (algebraMap S A) x ≤ q := by
      intro x a ha
      by_contra hnq
      exact (Set.disjoint_left.mp
        ((IsLocalization.isPrime_iff_isPrime_disjoint q.asIdeal.primeCompl A
          x.asIdeal).mp x.isPrime).2 hnq) ha
    have hPcomap : PrimeSpectrum.comap (algebraMap S A) ⟨P, hPprime⟩ = p :=
      PrimeSpectrum.ext
        (IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl A p.isPrime hdisj)
    have hinj : Function.Injective (PrimeSpectrum.comap (algebraMap S A)) :=
      PrimeSpectrum.localization_comap_injective A q.asIdeal.primeCompl
    have hple : ∀ x : PrimeSpectrum A, (P : Ideal A) ≤ x.asIdeal →
        p ≤ PrimeSpectrum.comap (algebraMap S A) x := by
      intro x hx
      rw [← hPcomap]
      exact hmono (show (⟨P, hPprime⟩ : PrimeSpectrum A) ≤ x from hx)
    rintro ⟨x, hx⟩
    simp only [PrimeSpectrum.mem_zeroLocus] at hx
    rcases hpq.eq_or_eq (hple x hx) (hcomap x) with heq | heq
    · left
      rintro ⟨y, hy⟩ hyx
      simp only [PrimeSpectrum.mem_zeroLocus] at hy
      have h1 : p ≤ PrimeSpectrum.comap (algebraMap S A) y := hple y hy
      have h2 : PrimeSpectrum.comap (algebraMap S A) y ≤ PrimeSpectrum.comap (algebraMap S A) x :=
        hmono (show y ≤ x from hyx)
      have h3 : PrimeSpectrum.comap (algebraMap S A) y
          = PrimeSpectrum.comap (algebraMap S A) x := by
        rw [heq]
        rw [heq] at h2
        exact le_antisymm h2 h1
      exact le_of_eq (Subtype.ext (hinj h3).symm)
    · right
      rintro ⟨y, hy⟩ hxy
      simp only [PrimeSpectrum.mem_zeroLocus] at hy
      have h2 : PrimeSpectrum.comap (algebraMap S A) x ≤ PrimeSpectrum.comap (algebraMap S A) y :=
        hmono (show x ≤ y from hxy)
      have h3 : PrimeSpectrum.comap (algebraMap S A) y
          = PrimeSpectrum.comap (algebraMap S A) x := by
        rw [heq]
        rw [heq] at h2
        exact le_antisymm (hcomap y) h2
      exact le_of_eq (Subtype.ext (hinj h3))
  -- assemble
  refine le_antisymm ?_ (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  have hle : (q.asIdeal.height : WithBot ℕ∞) ≤ (p.asIdeal.height : WithBot ℕ∞) + 1 := by
    rw [← hAdim, ← key, hPh]
    gcongr
  exact_mod_cast hle

/-- **A Noetherian Cohen-Macaulay ring is catenary** (Matsumura Theorem 17.4(ii)).

The height function `ht : Spec S → ℕ` is a grading in the sense of `isCatenaryOrder_of_grade`:
strictly monotone because heights are finite in a Noetherian ring, and jumping by one across
covers by `height_eq_height_add_one_of_covBy`. -/
theorem isCatenaryOrder_of_isCohenMacaulayRing [IsNoetherianRing S] [IsCohenMacaulayRing S] :
    IsCatenaryOrder (PrimeSpectrum S) := by
  refine isCatenaryOrder_of_grade (fun x => (x.asIdeal.height).toNat) (fun x y hxy => ?_)
    (fun x y hxy => ?_)
  · have := x.isPrime
    have := y.isPrime
    have h1 : x.asIdeal.height < y.asIdeal.height :=
      Ideal.height_strict_mono_of_isPrime (I := x.asIdeal) hxy
    have h2 : y.asIdeal.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    have h3 : x.asIdeal.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    lift x.asIdeal.height to ℕ using h3 with a ha
    lift y.asIdeal.height to ℕ using h2 with b hb
    simpa using h1
  · have := x.isPrime
    have := y.isPrime
    have h3 : x.asIdeal.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    have := height_eq_height_add_one_of_covBy hxy
    lift x.asIdeal.height to ℕ using h3 with a ha
    rw [this]
    simp

/-- **A Noetherian Cohen-Macaulay ring is universally catenary** (Matsumura Theorem 17.9: *any
quotient of a CM ring is universally catenary*).

Every finitely generated `R`-algebra `A` is a quotient of some `MvPolynomial (Fin n) R`, which is
again Noetherian and Cohen-Macaulay (Matsumura 17.7, mathlib PR #28599), hence catenary by
`isCatenaryOrder_of_isCohenMacaulayRing`; catenarity descends to the quotient by
`isCatenaryOrder_quotient`. -/
theorem isUniversallyCatenaryRing_of_isCohenMacaulayRing {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsCohenMacaulayRing R] : IsUniversallyCatenaryRing R := by
  intro A _ _ hft
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  have : IsNoetherianRing (MvPolynomial (Fin n) R) := inferInstance
  have : IsCohenMacaulayRing (MvPolynomial (Fin n) R) := MvPolynomial.fin_isCM_of_isCM R n
  have hquot : IsCatenaryOrder (PrimeSpectrum (MvPolynomial (Fin n) R ⧸ RingHom.ker f.toRingHom)) :=
    isCatenaryOrder_quotient _ isCatenaryOrder_of_isCohenMacaulayRing
  exact IsCatenaryOrder.of_orderIso
    (PrimeSpectrum.comapEquiv (Ideal.quotientKerAlgEquivOfSurjective hf).toRingEquiv) hquot

end Ring

end DartLean
