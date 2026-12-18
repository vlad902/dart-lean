module

public import DartLean.Slop.Dimension.Catenary
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import DartLean.Slop.Valuation.Prufer

@[expose] public section

/-! # Locally finite-dimensional Prüfer domains are universally catenary

Main result: `UCPrufer.isUniversallyCatenaryRing_of_locallyChain_of_height_ne_top` — a
commutative ring `R` all of whose primes have finite height such that every `R_q` (`q` prime) is a
chain ring (`LocallyChain q`) is universally catenary; in particular a (locally) finite-dimensional
Prüfer domain
(`isUniversallyCatenaryRing_of_prufer`; S. Malik, J. L. Mott, *Strong S-domains*, JPAA 28 (1983);
A. Bouvier, M. Fontana, LNM 1146 (1985) Thm 1.2; A. Bouvier, D. E. Dobbs, M. Fontana, *Universally
catenarian integral domains*, Adv. Math. 72 (1988), Thm 6.2).

The proof is self-contained (not BDF's).  For a finite-type `R`-algebra `A` and a prime `P` of
`A` over `𝔭 = P ∩ R`, put `t(P) = trdeg_{R/𝔭} (A/P)` (`relTrdeg`).  Then on `Spec A` the grading
`P ↦ ht(𝔭) + (N - t(P))` is strictly monotone and increases by exactly one across covers:
* same contraction, `P < Q`: `t(Q) < t(P)` (`relTrdeg_lt_of_lt_of_comap_eq`);
* `P ≤ Q`: `t(Q) ≤ t(P)`, the dimension inequality, by content scaling in the chain ring
  `R_{Q ∩ R}` (`exists_scaled`, `relTrdeg_le_of_le`);
* `P ⋖ Q`: `t(P) ≤ t(Q) + (0 or 1)` because `Q` is minimal over `P + (Q ∩ R)A (+ f)`; this is
  Zariski's Main Theorem (`relTrdeg_le_add_of_minimal`, via `quasiFiniteAt_of_isMin_isMax`);
* `P ⋖ Q` with different contractions forces `P ∩ R ⋖ Q ∩ R` (`exists_prime_between`), and then
  heights differ by one because the primes below `Q ∩ R` form a chain (`height_eq_of_covBy`).
-/

namespace DartLean

namespace UCPrufer

open Cardinal

universe u

variable (R : Type*) {A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The relative transcendence degree `trdeg_{R/𝔭} (A/P)` of a prime `P` of an `R`-algebra `A`
over `𝔭 = P ∩ R`, as a natural number (it is finite when `A` is of finite type). -/
noncomputable def relTrdeg (P : Ideal A) : ℕ :=
  (Algebra.trdeg (R ⧸ P.comap (algebraMap R A)) (A ⧸ P)).toNat

variable {R}

instance finiteType_quot [Algebra.FiniteType R A] (P : Ideal A) :
    Algebra.FiniteType (R ⧸ P.comap (algebraMap R A)) (A ⧸ P) :=
  Algebra.FiniteType.of_restrictScalars_finiteType R _ _

theorem trdeg_lt_aleph0 [Algebra.FiniteType R A] (P : Ideal A) [P.IsPrime] :
    Algebra.trdeg (R ⧸ P.comap (algebraMap R A)) (A ⧸ P) < ℵ₀ :=
  trdeg_lt_aleph0_of_finiteType

theorem relTrdeg_cast [Algebra.FiniteType R A] (P : Ideal A) [P.IsPrime] :
    ((relTrdeg R P : ℕ) : Cardinal) = Algebra.trdeg (R ⧸ P.comap (algebraMap R A)) (A ⧸ P) :=
  Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 P)

theorem aeval_map_mk {σ : Type*} (Q : Ideal A) (z : σ → A) (G : MvPolynomial σ R) :
    MvPolynomial.aeval (Ideal.Quotient.mk Q ∘ z)
        (G.map (Ideal.Quotient.mk (Q.comap (algebraMap R A)))) =
      Ideal.Quotient.mk Q (MvPolynomial.aeval z G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Algebraic independence of the images of `z` in `A ⧸ Q` over `R ⧸ (Q ∩ R)`, phrased with
polynomials over `R`. -/
theorem algebraicIndependent_mk_iff {σ : Type*} (Q : Ideal A) (z : σ → A) :
    AlgebraicIndependent (R ⧸ Q.comap (algebraMap R A)) (Ideal.Quotient.mk Q ∘ z) ↔
      ∀ G : MvPolynomial σ R, MvPolynomial.aeval z G ∈ Q →
        ∀ m, G.coeff m ∈ Q.comap (algebraMap R A) := by
  rw [algebraicIndependent_iff]
  constructor
  · intro h G hG m
    have := h _ (by rw [aeval_map_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hG])
    have hm := congrArg (fun H : MvPolynomial σ (R ⧸ Q.comap (algebraMap R A)) => H.coeff m) this
    simp only [MvPolynomial.coeff_map] at hm
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hm)
  · intro h g hg
    obtain ⟨G, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective g
    rw [aeval_map_mk, Ideal.Quotient.eq_zero_iff_mem] at hg
    refine MvPolynomial.ext _ _ fun m => ?_
    simpa [MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using h G hg m

instance faithfulSMul_quot (Q : Ideal A) :
    FaithfulSMul (R ⧸ Q.comap (algebraMap R A)) (A ⧸ Q) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr Ideal.algebraMap_quotient_injective

/-- A transcendence basis of `A ⧸ Q` over `R ⧸ (Q ∩ R)`, indexed by `Fin (relTrdeg R Q)` and
lifted to `A`. -/
theorem exists_lift_basis [Algebra.FiniteType R A] (Q : Ideal A) [Q.IsPrime] :
    ∃ z : Fin (relTrdeg R Q) → A,
      AlgebraicIndependent (R ⧸ Q.comap (algebraMap R A)) (Ideal.Quotient.mk Q ∘ z) ∧
      Algebra.IsAlgebraic (Algebra.adjoin (R ⧸ Q.comap (algebraMap R A))
        (Set.range (Ideal.Quotient.mk Q ∘ z))) (A ⧸ Q) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (R ⧸ Q.comap (algebraMap R A)) (A ⧸ Q)
  have hcard : #s = Algebra.trdeg (R ⧸ Q.comap (algebraMap R A)) (A ⧸ Q) :=
    hs.cardinalMk_eq_trdeg
  have hlt : #s < ℵ₀ := hcard ▸ trdeg_lt_aleph0 Q
  have : Finite s := Cardinal.lt_aleph0_iff_finite.mp hlt
  have hc : Nat.card s = relTrdeg R Q := by
    rw [relTrdeg, ← hcard, Nat.card]
  let e : s ≃ Fin (relTrdeg R Q) := (Finite.equivFin s).trans (finCongr hc)
  have hs' : IsTranscendenceBasis (R ⧸ Q.comap (algebraMap R A))
      (((↑) : s → A ⧸ Q) ∘ e.symm) := hs.comp_equiv e.symm
  let z : Fin (relTrdeg R Q) → A := fun i => (Ideal.Quotient.mk_surjective (e.symm i : A ⧸ Q)).choose
  have hz : Ideal.Quotient.mk Q ∘ z = ((↑) : s → A ⧸ Q) ∘ e.symm :=
    funext fun i => (Ideal.Quotient.mk_surjective (e.symm i : A ⧸ Q)).choose_spec
  refine ⟨z, ?_, ?_⟩
  · rw [hz]; exact hs'.1
  · rw [hz]; exact hs'.isAlgebraic

/-- An algebraically independent family in `A ⧸ P` has at most `relTrdeg R P` members. -/
theorem card_le_relTrdeg [Algebra.FiniteType R A] (P : Ideal A) [P.IsPrime] {n : ℕ}
    {x : Fin n → A ⧸ P} (hx : AlgebraicIndependent (R ⧸ P.comap (algebraMap R A)) x) :
    n ≤ relTrdeg R P := by
  have h := hx.lift_cardinalMk_le_trdeg
  rw [← relTrdeg_cast, Cardinal.mk_fin] at h
  simpa using h

/-- `relTrdeg` is bounded by the size of any generating set of `A`. -/
theorem relTrdeg_le_card (P : Ideal A) [P.IsPrime] (t : Finset A)
    (ht : Algebra.adjoin R (t : Set A) = ⊤) : relTrdeg R P ≤ t.card := by
  classical
  set k := R ⧸ P.comap (algebraMap R A)
  have htop : Algebra.adjoin k ((Ideal.Quotient.mk P) '' (t : Set A)) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hy : y ∈ Algebra.adjoin R (t : Set A) := ht ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r =>
      have : Ideal.Quotient.mk P (algebraMap R A r) =
          algebraMap k (A ⧸ P) (Ideal.Quotient.mk _ r) := rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have : Algebra.IsAlgebraic (Algebra.adjoin k ((Ideal.Quotient.mk P) '' (t : Set A))) (A ⧸ P) := by
    rw [htop]
    refine ⟨fun x => ?_⟩
    exact isAlgebraic_algebraMap (⟨x, Algebra.mem_top⟩ : (⊤ : Subalgebra k (A ⧸ P)))
  have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk k ((Ideal.Quotient.mk P) '' (t : Set A))
  have h2 : #((Ideal.Quotient.mk P) '' (t : Set A)) ≤ t.card := by
    refine (Cardinal.mk_image_le).trans ?_
    simp
  have h3 := h.trans h2
  unfold relTrdeg
  simpa using Cardinal.toNat_le_toNat h3 Cardinal.natCast_lt_aleph0

/-- Elements of the `R ⧸ (P ∩ R)`-algebra generated by the images of `z` in `A ⧸ P` are images of
polynomials in `z` with coefficients in `R`. -/
theorem exists_of_mem_adjoin {σ : Type*} (P : Ideal A) (z : σ → A) {d : A ⧸ P}
    (hd : d ∈ Algebra.adjoin (R ⧸ P.comap (algebraMap R A)) (Set.range (Ideal.Quotient.mk P ∘ z))) :
    ∃ G : MvPolynomial σ R, d = Ideal.Quotient.mk P (MvPolynomial.aeval z G) := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hd
  obtain ⟨g, rfl⟩ := hd
  obtain ⟨G, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective g
  exact ⟨G, aeval_map_mk P z G⟩

/-- **Strict drop of `relTrdeg` inside a fibre.**  If `P < Q` are primes of `A` with the same
contraction to `R`, then `trdeg (A ⧸ Q) < trdeg (A ⧸ P)` (over the common `R ⧸ 𝔭`). -/
theorem relTrdeg_lt_of_lt_of_comap_eq [Algebra.FiniteType R A] {P Q : Ideal A} [P.IsPrime]
    [Q.IsPrime] (hPQ : P < Q) (hc : Q.comap (algebraMap R A) = P.comap (algebraMap R A)) :
    relTrdeg R Q < relTrdeg R P := by
  obtain ⟨z, hind, -⟩ := exists_lift_basis (R := R) Q
  have hindP : AlgebraicIndependent (R ⧸ P.comap (algebraMap R A)) (Ideal.Quotient.mk P ∘ z) := by
    rw [algebraicIndependent_mk_iff]
    intro G hG m
    have := (algebraicIndependent_mk_iff Q z).mp hind G (hPQ.le hG) m
    rwa [hc] at this
  have hle := card_le_relTrdeg P hindP
  refine lt_of_le_of_ne hle fun heq => ?_
  have hTB : IsTranscendenceBasis (R ⧸ P.comap (algebraMap R A)) (Ideal.Quotient.mk P ∘ z) := by
    refine hindP.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    rw [← relTrdeg_cast, Cardinal.mk_fin, ← heq]
    simp
  have halg := hTB.isAlgebraic
  obtain ⟨x, hxQ, hxP⟩ := exists_mem_notMem_of_lt hPQ
  set D := Algebra.adjoin (R ⧸ P.comap (algebraMap R A)) (Set.range (Ideal.Quotient.mk P ∘ z))
  have hx0 : Ideal.Quotient.mk P x ∈ nonZeroDivisors (A ⧸ P) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  obtain ⟨d, hd0, w, hw⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := D) (Ideal.Quotient.mk P x)).exists_ne_zero_dvd hx0
  obtain ⟨G, hG⟩ := exists_of_mem_adjoin P z d.property
  obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective w
  have hdG : (algebraMap D (A ⧸ P) d) = Ideal.Quotient.mk P (MvPolynomial.aeval z G) := hG
  rw [hdG, ← map_mul, Ideal.Quotient.eq] at hw
  have hGQ : MvPolynomial.aeval z G ∈ Q := by
    have h1 := hPQ.le hw
    have h2 : x * w' ∈ Q := Q.mul_mem_right _ hxQ
    simpa using Q.add_mem h1 h2
  have hcoef := (algebraicIndependent_mk_iff Q z).mp hind G hGQ
  apply hd0
  apply Subtype.ext
  change (d : A ⧸ P) = 0
  rw [hG, ← aeval_map_mk]
  have : G.map (Ideal.Quotient.mk (P.comap (algebraMap R A))) = 0 := by
    refine MvPolynomial.ext _ _ fun m => ?_
    simpa [MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem, ← hc] using hcoef m
  rw [this, map_zero]

/-- `R_q` is a chain ring (e.g. a valuation ring), phrased inside `R`: any two elements are
comparable under divisibility after multiplying by an element outside `q`. -/
def LocallyChain (q : Ideal R) : Prop :=
  ∀ a b : R, ∃ s ∉ q, ∃ d : R, s * a = d * b ∨ s * b = d * a

theorem locallyChain_of_valuationRing [IsDomain R] (q : Ideal R) [q.IsPrime]
    [ValuationRing (Localization.AtPrime q)] : LocallyChain q := by
  intro a b
  have key : ∀ x y : R, ∀ c : Localization.AtPrime q,
      algebraMap R _ x * c = algebraMap R _ y → ∃ s ∉ q, ∃ d : R, s * y = d * x := by
    intro x y c hc
    obtain ⟨⟨d, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
    dsimp only at hc
    have h2 : algebraMap R (Localization.AtPrime q) (x * d) =
        algebraMap R (Localization.AtPrime q) (y * t) := by
      rw [map_mul (algebraMap R (Localization.AtPrime q)) y, ← hc, mul_assoc,
        IsLocalization.mk'_spec, map_mul]
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).mp h2
    exact ⟨u * t, q.primeCompl.mul_mem u.property t.property, u * d, by linear_combination -hu⟩
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap R (Localization.AtPrime q) a)
    (algebraMap R (Localization.AtPrime q) b)
  · obtain ⟨s, hs, d, h⟩ := key a b c hc
    exact ⟨s, hs, d, Or.inr h⟩
  · obtain ⟨s, hs, d, h⟩ := key b a c hc
    exact ⟨s, hs, d, Or.inl h⟩

theorem one_notMem (q : Ideal R) [q.IsPrime] : (1 : R) ∉ q := q.primeCompl.one_mem

/-- Under `LocallyChain q`, a finite nonempty family has a member dividing all the others
(after multiplying by elements outside `q`). -/
theorem exists_min_dvd {ι : Type*} (q : Ideal R) [hq' : q.IsPrime] (hq : LocallyChain q)
    (f : ι → R) (T : Finset ι) (hT : T.Nonempty) :
    ∃ i ∈ T, ∀ j ∈ T, ∃ s ∉ q, ∃ d : R, s * f j = d * f i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact absurd hT (by simp)
  | insert a T ha ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · refine ⟨a, by simp, fun j hj => ?_⟩
      obtain rfl : j = a := by simpa using hj
      exact ⟨1, one_notMem q, 1, rfl⟩
    · obtain ⟨i, hi, hmin⟩ := ih hne
      obtain ⟨s, hs, d, h | h⟩ := hq (f a) (f i)
      · refine ⟨i, Finset.mem_insert_of_mem hi, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨s, hs, d, h⟩
        · exact hmin j hj
      · refine ⟨a, Finset.mem_insert_self _ _, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨1, one_notMem q, 1, rfl⟩
        · obtain ⟨s', hs', d', h'⟩ := hmin j hj
          exact ⟨s * s', hq'.mul_notMem hs hs', d' * d, by linear_combination s * h' + d' * h⟩

/-- **Content scaling over a chain localization.** If `p ⊆ q` are primes, `R_q` is a chain ring and
a polynomial `G` has a coefficient outside `p`, then some `c ∉ p` times a polynomial `G'` with a
coefficient outside `q` is a multiple of `G`. -/
theorem exists_scaled {σ : Type*} {p q : Ideal R} [hp : p.IsPrime] [hq' : q.IsPrime]
    (hpq : p ≤ q) (hq : LocallyChain q) (G : MvPolynomial σ R) {m₀ : σ →₀ ℕ}
    (hm₀ : G.coeff m₀ ∉ p) :
    ∃ c ∉ p, ∃ b : R, ∃ G' : MvPolynomial σ R,
      MvPolynomial.C c * G' = MvPolynomial.C b * G ∧ ∃ m, G'.coeff m ∉ q := by
  classical
  set T := G.support.filter (fun m => G.coeff m ∉ p) with hTdef
  have hmemT : ∀ m, G.coeff m ∉ p → m ∈ T := fun m hm =>
    Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr fun h => hm (h ▸ p.zero_mem), hm⟩
  obtain ⟨i, hiT, hmin⟩ := exists_min_dvd q hq (fun m => G.coeff m) T ⟨m₀, hmemT m₀ hm₀⟩
  have hi : G.coeff i ∉ p := (Finset.mem_filter.mp hiT).2
  have hisupp : i ∈ G.support := (Finset.mem_filter.mp hiT).1
  have hall : ∀ m, ∃ sd : R × R, sd.1 ∉ q ∧ sd.1 * G.coeff m = sd.2 * G.coeff i ∧
      (m = i → sd = (1, 1)) := by
    intro m
    by_cases hmi : m = i
    · exact ⟨(1, 1), one_notMem q, by simp [hmi], fun _ => rfl⟩
    by_cases hmp : G.coeff m ∈ p
    · obtain ⟨s, hs, d, h | h⟩ := hq (G.coeff i) (G.coeff m)
      · exfalso
        have : s * G.coeff i ∈ p := h ▸ p.mul_mem_left d hmp
        rcases hp.mem_or_mem this with h1 | h1
        · exact hs (hpq h1)
        · exact hi h1
      · exact ⟨(s, d), hs, h, fun h' => absurd h' hmi⟩
    · obtain ⟨s, hs, d, h⟩ := hmin m (hmemT m hmp)
      exact ⟨(s, d), hs, h, fun h' => absurd h' hmi⟩
  choose f hf1 hf2 hf3 using hall
  refine ⟨G.coeff i, hi, ∏ m ∈ G.support, (f m).1,
    ∑ m ∈ G.support, MvPolynomial.monomial m ((f m).2 * ∏ m' ∈ G.support.erase m, (f m').1),
    ?_, i, ?_⟩
  · refine MvPolynomial.ext _ _ fun n => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hn
    · rw [← Finset.mul_prod_erase _ _ hn]
      linear_combination -(∏ m' ∈ G.support.erase n, (f m').1) * hf2 n
    · rw [MvPolynomial.notMem_support_iff.mp hn]; ring
  · rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', hisupp, ↓reduceIte, hf3 i rfl, one_mul]
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨m, -, hm⟩
    exact hf1 m hm

/-- **Dimension inequality over a chain localization.** If `P ⊆ Q` are primes of `A` and
`R_{Q ∩ R}` is a chain ring, then `trdeg_{κ(Q ∩ R)} κ(Q) ≤ trdeg_{κ(P ∩ R)} κ(P)`. -/
theorem relTrdeg_le_of_le [Algebra.FiniteType R A] {P Q : Ideal A} [P.IsPrime] [Q.IsPrime]
    (hPQ : P ≤ Q) (hq : LocallyChain (Q.comap (algebraMap R A))) :
    relTrdeg R Q ≤ relTrdeg R P := by
  obtain ⟨z, hind, -⟩ := exists_lift_basis (R := R) Q
  refine card_le_relTrdeg P ((algebraicIndependent_mk_iff P z).mpr fun G hG m => ?_)
  by_contra hm
  obtain ⟨c, hc, b, G', hG', m', hm'⟩ := exists_scaled (Ideal.comap_mono hPQ) hq G hm
  have h1 : algebraMap R A c * MvPolynomial.aeval z G' ∈ P := by
    have := congrArg (MvPolynomial.aeval z) hG'
    simp only [map_mul, MvPolynomial.aeval_C] at this
    rw [this]
    exact P.mul_mem_left _ hG
  have h2 : MvPolynomial.aeval z G' ∈ P :=
    (‹P.IsPrime›.mem_or_mem h1).resolve_left hc
  exact hm' ((algebraicIndependent_mk_iff Q z).mp hind G' (hPQ h2) m')

section QuasiFinite

variable {C S : Type*} [CommRing C] [CommRing S] [Algebra C S]

/-- A prime of a finite-type `C`-algebra which is both minimal and maximal in its fibre is a
quasi-finite point: in the fibre ring (Noetherian and Jacobson) it is a closed point that is stable
under generalization, hence open. -/
theorem quasiFiniteAt_of_isMin_isMax [Algebra.FiniteType C S] (q : Ideal S) [hq : q.IsPrime]
    (hmin : ∀ y : Ideal S, y.IsPrime → y.comap (algebraMap C S) = q.comap (algebraMap C S) →
      y ≤ q → y = q)
    (hmax : ∀ y : Ideal S, y.IsPrime → y.comap (algebraMap C S) = q.comap (algebraMap C S) →
      q ≤ y → y = q) :
    Algebra.QuasiFiniteAt C q := by
  let x : PrimeSpectrum S := ⟨q, hq⟩
  apply Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber x
  set p := PrimeSpectrum.comap (algebraMap C S) x
  let e := PrimeSpectrum.preimageHomeomorphFiber C S p
  let o := PrimeSpectrum.preimageOrderIsoFiber C S p
  have heo : ∀ y, e y = o y := fun _ => rfl
  rw [← e.isOpen_image, Set.image_singleton]
  have : IsNoetherianRing (p.asIdeal.Fiber S) :=
    Algebra.FiniteType.isNoetherianRing p.asIdeal.ResidueField _
  have : IsJacobsonRing (p.asIdeal.Fiber S) :=
    isJacobsonRing_of_finiteType (A := p.asIdeal.ResidueField)
  have hcomap : ∀ y : PrimeSpectrum.comap (algebraMap C S) ⁻¹' {p},
      y.val.asIdeal.comap (algebraMap C S) = q.comap (algebraMap C S) := fun y =>
    congrArg PrimeSpectrum.asIdeal y.property
  have key := (PrimeSpectrum.isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing
    (e ⟨x, rfl⟩)).out 1 3
  refine key.mpr ⟨?_, ?_⟩
  · rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal, ← PrimeSpectrum.isMax_iff]
    intro b hb
    obtain ⟨b', rfl⟩ := o.surjective b
    rw [heo, o.le_iff_le] at hb ⊢
    have := hmax b'.val.asIdeal b'.val.isPrime (hcomap b') hb
    exact le_of_eq (Subtype.ext (PrimeSpectrum.ext this))
  · intro a b hab ha
    rw [Set.mem_singleton_iff] at ha ⊢
    subst ha
    rw [← PrimeSpectrum.le_iff_specializes] at hab
    obtain ⟨b', rfl⟩ := o.surjective b
    rw [heo, o.le_iff_le] at hab
    rw [heo]
    congr 1
    exact Subtype.ext (PrimeSpectrum.ext (hmin b'.val.asIdeal b'.val.isPrime (hcomap b') hab))

/-- **Zariski's Main Theorem, generic consequence.** If a finite-type `C`-algebra `S` which is a
domain is quasi-finite at some prime, then `S` is algebraic over `C`. -/
theorem isAlgebraic_of_quasiFiniteAt [Algebra.FiniteType C S] [IsDomain S] [IsDomain C]
    (q : Ideal S) [q.IsPrime] [Algebra.QuasiFiniteAt C q] : Algebra.IsAlgebraic C S := by
  obtain ⟨r, hrq, hr, hm⟩ :=
    Algebra.zariskisMainProperty_iff.mp (Algebra.ZariskisMainProperty.of_finiteType (R := C) q)
  refine ⟨fun x => ?_⟩
  obtain ⟨m, hmx⟩ := hm x
  have hr0 : r ^ m ∈ nonZeroDivisors S :=
    mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ fun h => hrq (h ▸ q.zero_mem))
  exact IsAlgebraic.of_mul hr0 (hr.pow m).isAlgebraic hmx.isAlgebraic

end QuasiFinite

/-- **Lower bound for `relTrdeg` from Zariski's Main Theorem.** Let `P ⊆ Q` be primes of a
finite-type `R`-algebra `A` and `E ⊆ Q` finite, such that `Q` is minimal among the primes
containing `P`, `(Q ∩ R) A` and `E`.  Then `trdeg (A ⧸ P) ≤ trdeg (A ⧸ Q) + #E`.

Proof: lift a transcendence basis `z` of `A ⧸ Q`; in `S = A ⧸ P` let `C` be the subalgebra
generated by the images of `z` and `E`.  The prime `Q ⧸ P` is minimal in its fibre over `C` (by
the minimality hypothesis) and maximal in it (`A ⧸ Q` is algebraic over the image of `C`), so
`S` is quasi-finite over `C` there, and Zariski's Main Theorem makes `S` algebraic over `C`. -/
theorem relTrdeg_le_add_of_minimal [Algebra.FiniteType R A] {P Q : Ideal A} [hP : P.IsPrime]
    [hQ : Q.IsPrime] (hPQ : P ≤ Q) (E : Finset A) (hE : (E : Set A) ⊆ Q)
    (hmin : ∀ Q' : Ideal A, Q'.IsPrime → P ≤ Q' → Q' ≤ Q →
      (∀ r ∈ Q.comap (algebraMap R A), algebraMap R A r ∈ Q') → (E : Set A) ⊆ Q' → Q' = Q) :
    relTrdeg R P ≤ relTrdeg R Q + E.card := by
  classical
  obtain ⟨z, hind, halg⟩ := exists_lift_basis (R := R) Q
  set k := R ⧸ P.comap (algebraMap R A)
  set π := Ideal.Quotient.mk P
  let S0 : Set (A ⧸ P) := Set.range (π ∘ z) ∪ π '' (E : Set A)
  let C : Subalgebra k (A ⧸ P) := Algebra.adjoin k S0
  let 𝔔 : Ideal (A ⧸ P) := Q.map π
  have hker : RingHom.ker π ≤ Q := by rw [Ideal.mk_ker]; exact hPQ
  have h𝔔 : 𝔔.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hmem𝔔 : ∀ a : A, π a ∈ 𝔔 ↔ a ∈ Q := fun a => Ideal.mem_quotient_iff_mem hPQ
  have : Algebra.FiniteType C (A ⧸ P) := Algebra.FiniteType.of_restrictScalars_finiteType k C _
  have hCmem : ∀ G : MvPolynomial (Fin (relTrdeg R Q)) R, π (MvPolynomial.aeval z G) ∈ C := by
    intro G
    rw [← aeval_map_mk]
    refine Algebra.adjoin_mono Set.subset_union_left ?_
    rw [← MvPolynomial.aeval_range]
    exact ⟨_, rfl⟩
  have hqf : Algebra.QuasiFiniteAt C 𝔔 := by
    refine quasiFiniteAt_of_isMin_isMax 𝔔 ?_ ?_
    · intro y hy hyc hyle
      have hQ' : (y.comap π).IsPrime := Ideal.comap_isPrime _ _
      have key := hmin (y.comap π) hQ'
        (fun a ha => by
          rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact y.zero_mem)
        (fun a ha => (hmem𝔔 a).mp (hyle ha)) ?_ ?_
      · change y = Q.map π
        rw [← key]; exact (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective y).symm
      · intro r hr
        have hc : (algebraMap k C (Ideal.Quotient.mk _ r)) ∈ 𝔔.comap (algebraMap C (A ⧸ P)) :=
          (hmem𝔔 _).mpr hr
        rw [← hyc] at hc
        exact hc
      · intro e he
        have hc : (⟨π e, Algebra.subset_adjoin (Or.inr ⟨e, he, rfl⟩)⟩ : C) ∈
            𝔔.comap (algebraMap C (A ⧸ P)) := (hmem𝔔 e).mpr (hE he)
        rw [← hyc] at hc
        exact hc
    · intro y hy hyc hle
      by_contra hne
      obtain ⟨xt, hxy, hx𝔔⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xt
      set D := Algebra.adjoin (R ⧸ Q.comap (algebraMap R A)) (Set.range (Ideal.Quotient.mk Q ∘ z))
      have hx0 : Ideal.Quotient.mk Q x ∈ nonZeroDivisors (A ⧸ Q) :=
        mem_nonZeroDivisors_of_ne_zero (by
          rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact fun h => hx𝔔 ((hmem𝔔 x).mpr h))
      obtain ⟨d, hd0, w, hw⟩ :=
        (Algebra.IsAlgebraic.isAlgebraic (R := D) (Ideal.Quotient.mk Q x)).exists_ne_zero_dvd hx0
      obtain ⟨G, hG⟩ := exists_of_mem_adjoin Q z d.property
      obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective w
      have hdG : (algebraMap D (A ⧸ Q) d) = Ideal.Quotient.mk Q (MvPolynomial.aeval z G) := hG
      rw [hdG, ← map_mul, Ideal.Quotient.eq] at hw
      have hy1 : π (MvPolynomial.aeval z G) ∈ y := by
        have h1 : π (MvPolynomial.aeval z G - x * w') ∈ y := hle ((hmem𝔔 _).mpr hw)
        have h2 : π (x * w') ∈ y := by rw [map_mul]; exact y.mul_mem_right _ hxy
        simpa using y.add_mem h1 h2
      have hc : (⟨_, hCmem G⟩ : C) ∈ y.comap (algebraMap C (A ⧸ P)) := hy1
      rw [hyc] at hc
      have hGQ : MvPolynomial.aeval z G ∈ Q := (hmem𝔔 _).mp hc
      apply hd0
      apply Subtype.ext
      change (d : A ⧸ Q) = 0
      rw [hG, Ideal.Quotient.eq_zero_iff_mem]
      exact hGQ
  have halgC : Algebra.IsAlgebraic C (A ⧸ P) := isAlgebraic_of_quasiFiniteAt 𝔔
  have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk k S0
  have h2 : #S0 ≤ ((relTrdeg R Q + E.card : ℕ) : Cardinal) := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    push_cast
    gcongr
    · have := Cardinal.mk_range_le_lift (f := ⇑π ∘ z)
      simpa using this
    · exact Cardinal.mk_image_le.trans (Cardinal.mk_coe_finset).le
  have h3 := Cardinal.toNat_le_toNat (h.trans h2) Cardinal.natCast_lt_aleph0
  rw [Cardinal.toNat_natCast] at h3
  exact h3

/-- **Going-between over a chain localization.** Let `P ⊆ Q` be primes of an `R`-algebra `A` with
`R_{Q ∩ R}` a chain ring.  Every prime `𝔯` of `R` with `P ∩ R ⊆ 𝔯 ⊆ Q ∩ R` is the contraction
of a prime `Q'` with `P ⊆ Q' ⊆ Q`. -/
theorem exists_prime_between {P Q : Ideal A} [hP : P.IsPrime] [hQ : Q.IsPrime] (hPQ : P ≤ Q)
    (hq : LocallyChain (Q.comap (algebraMap R A))) (r : Ideal R) [hr : r.IsPrime]
    (hpr : P.comap (algebraMap R A) ≤ r) (hrq : r ≤ Q.comap (algebraMap R A)) :
    ∃ Q' : Ideal A, Q'.IsPrime ∧ P ≤ Q' ∧ Q' ≤ Q ∧ Q'.comap (algebraMap R A) = r := by
  set f := algebraMap R A
  let M : Submonoid A := Q.primeCompl ⊔ r.primeCompl.map f
  have hrQ : r.map f ≤ Q := Ideal.map_le_iff_le_comap.mpr hrq
  have hdisj : Disjoint ((P ⊔ r.map f : Ideal A) : Set A) M := by
    rw [Set.disjoint_left]
    intro t htI htM
    obtain ⟨a, ha, m, hm, rfl⟩ := Submonoid.mem_sup.mp htM
    obtain ⟨x, hx, rfl⟩ := Submonoid.mem_map.mp hm
    -- the ideal of elements made to land in `P + f x · 𝔯A` by some `s ∉ q`
    let N : Ideal A :=
      { carrier := {b | ∃ s ∉ Q.comap f, f s * b ∈ P ⊔ Ideal.span {f x} * r.map f}
        zero_mem' := ⟨1, one_notMem _, by simp⟩
        add_mem' := by
          rintro b c ⟨s, hs, hb⟩ ⟨s', hs', hc⟩
          refine ⟨s * s', (Ideal.comap_isPrime f Q).mul_notMem hs hs', ?_⟩
          have : f (s * s') * (b + c) = f s' * (f s * b) + f s * (f s' * c) := by
            rw [map_mul]; ring
          rw [this]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_left _ _ hc)
        smul_mem' := by
          rintro c b ⟨s, hs, hb⟩
          refine ⟨s, hs, ?_⟩
          have : f s * (c • b) = c * (f s * b) := by rw [smul_eq_mul]; ring
          rw [this]
          exact Ideal.mul_mem_left _ _ hb }
    have hIN : P ⊔ r.map f ≤ N := by
      refine sup_le (fun b hb => ⟨1, one_notMem _, by simpa using Ideal.mem_sup_left hb⟩) ?_
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      obtain ⟨s, hs, d, h | h⟩ := hq x y
      · exfalso
        have : s * x ∈ r := h ▸ r.mul_mem_left d hy
        rcases hr.mem_or_mem this with h1 | h1
        · exact hs (hrq h1)
        · exact hx h1
      · have hd : d ∈ r := by
          have : d * x ∈ r := h ▸ r.mul_mem_left s hy
          exact (hr.mem_or_mem this).resolve_right hx
        refine ⟨s, hs, Ideal.mem_sup_right ?_⟩
        rw [← map_mul, h, map_mul]
        exact Ideal.mem_span_singleton_mul.mpr ⟨f d, Ideal.mem_map_of_mem f hd, mul_comm _ _⟩
    obtain ⟨s, hs, hsN⟩ := hIN htI
    obtain ⟨π, hπ, k, hk, hπk⟩ := Submodule.mem_sup.mp hsN
    obtain ⟨j, hj, rfl⟩ := Ideal.mem_span_singleton_mul.mp hk
    have hxP : f x ∉ P := fun h => hx (hpr h)
    have h1 : f x * (f s * a - j) ∈ P := by
      have : f x * (f s * a - j) = π := by linear_combination -hπk
      rw [this]; exact hπ
    have h2 : f s * a - j ∈ Q := hPQ ((hP.mem_or_mem h1).resolve_left hxP)
    have h3 : f s * a ∈ Q := by simpa using Q.add_mem h2 (hrQ hj)
    rcases hQ.mem_or_mem h3 with h4 | h4
    · exact hs h4
    · exact ha h4
  obtain ⟨Q', hQ', hIQ', hdisj'⟩ := Ideal.exists_le_prime_disjoint (P ⊔ r.map f) M hdisj
  refine ⟨Q', hQ', le_sup_left.trans hIQ', fun a ha => ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · by_contra haQ
    exact Set.disjoint_left.mp hdisj' ha (Submonoid.mem_sup_left haQ)
  · by_contra hxr
    exact Set.disjoint_left.mp hdisj' hx
      (Submonoid.mem_sup_right (Submonoid.mem_map_of_mem f hxr))
  · exact Ideal.map_le_iff_le_comap.mp (le_sup_right.trans hIQ')

/-- Under `LocallyChain q`, the primes contained in `q` form a chain. -/
theorem le_total_of_locallyChain {q a b : Ideal R} [ha : a.IsPrime] [hb : b.IsPrime]
    (hq : LocallyChain q) (haq : a ≤ q) (hbq : b ≤ q) : a ≤ b ∨ b ≤ a := by
  by_contra h
  rw [not_or] at h
  obtain ⟨⟨x, hxa, hxb⟩, ⟨y, hyb, hya⟩⟩ :=
    And.intro (Set.not_subset.mp h.1) (Set.not_subset.mp h.2)
  obtain ⟨s, hs, d, h1 | h1⟩ := hq x y
  · have : s * x ∈ b := h1 ▸ b.mul_mem_left d hyb
    rcases hb.mem_or_mem this with h2 | h2
    · exact hs (hbq h2)
    · exact hxb h2
  · have : s * y ∈ a := h1 ▸ a.mul_mem_left d hxa
    rcases ha.mem_or_mem this with h2 | h2
    · exact hs (haq h2)
    · exact hya h2

/-- Under `LocallyChain q`, a covering `p ⋖ q` in `Spec R` raises the height by exactly one. -/
theorem height_eq_of_covBy {p q : PrimeSpectrum R} (hq : LocallyChain q.asIdeal) (h : p ⋖ q) :
    Order.height q = Order.height p + 1 := by
  refine le_antisymm ?_ (Order.height_add_one_le h.1)
  rw [Order.height_eq_iSup_lt_height q]
  refine iSup₂_le fun y hy => ?_
  gcongr
  rcases le_total_of_locallyChain (a := y.asIdeal) (b := p.asIdeal) hq hy.le h.1.le with h1 | h1
  · exact h1
  · rcases h1.lt_or_eq with h2 | h2
    · exact absurd hy (h.2 h2)
    · exact le_of_eq (PrimeSpectrum.ext h2.symm)

/-- **Main theorem.** Let `R` be a commutative ring all of whose primes have finite height and all of
whose localizations at primes are chain rings (e.g. a locally finite-dimensional Prüfer domain).  Then every
finite-type `R`-algebra `A` is catenary (in the pair-local sense of `P_131`: saturated chains exist
and have a common length).

The grading `g P = ht(P ∩ R) + (N - trdeg_{κ(P ∩ R)} κ(P))` (with `N` the number of generators of
`A`) is strictly monotone and jumps by exactly one across covers, by `relTrdeg_lt_of_lt_of_comap_eq`,
`relTrdeg_le_of_le`, `relTrdeg_le_add_of_minimal` (Zariski's Main Theorem),
`exists_prime_between` and `height_eq_of_covBy`. -/
theorem isCatenaryOrder_of_locallyChain_of_height_ne_top [Algebra.FiniteType R A]
    (hfin : ∀ x : PrimeSpectrum R, Order.height x ≠ ⊤)
    (hval : ∀ q : Ideal R, q.IsPrime → LocallyChain q) :
    IsCatenaryOrder (PrimeSpectrum A) := by
  classical
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := R) (A := A)
  set f := algebraMap R A
  let H : PrimeSpectrum A → ℕ := fun P => (Order.height (PrimeSpectrum.comap f P)).toNat
  let g : PrimeSpectrum A → ℕ := fun P => H P + (t.card - relTrdeg R P.asIdeal)
  have hbound : ∀ P : PrimeSpectrum A, relTrdeg R P.asIdeal ≤ t.card :=
    fun P => relTrdeg_le_card P.asIdeal t ht
  have hcomap : ∀ P : PrimeSpectrum A, (PrimeSpectrum.comap f P).asIdeal = P.asIdeal.comap f :=
    fun _ => rfl
  have hcmono : ∀ P Q : PrimeSpectrum A, P ≤ Q → PrimeSpectrum.comap f P ≤ PrimeSpectrum.comap f Q :=
    fun P Q h => Ideal.comap_mono (f := f) h
  have Hlt : ∀ P Q : PrimeSpectrum A, PrimeSpectrum.comap f P < PrimeSpectrum.comap f Q →
      H P < H Q := by
    intro P Q h
    have h1 := Order.height_strictMono h (lt_top_iff_ne_top.mpr (hfin _))
    simp only [H]
    rw [← ENat.natCast_toNat (hfin (PrimeSpectrum.comap f P)),
      ← ENat.natCast_toNat (hfin (PrimeSpectrum.comap f Q))] at h1
    exact_mod_cast h1
  -- the key facts about a cover `P ⋖ Q`
  have hcov : ∀ P Q : PrimeSpectrum A, P ⋖ Q → g Q = g P + 1 := by
    intro P Q hPQ
    have hle : P.asIdeal ≤ Q.asIdeal := hPQ.1.le
    have hqv := hval (Q.asIdeal.comap f) inferInstance
    -- no prime strictly between
    have hbetw : ∀ Q' : Ideal A, Q'.IsPrime → P.asIdeal ≤ Q' → Q' ≤ Q.asIdeal →
        Q' ≠ P.asIdeal → Q' = Q.asIdeal := by
      intro Q' hQ' h1 h2 h3
      by_contra h4
      exact hPQ.2 (c := ⟨Q', hQ'⟩)
        (lt_of_le_of_ne h1 fun h => h3 (congrArg PrimeSpectrum.asIdeal h).symm)
        (lt_of_le_of_ne h2 fun h => h4 (congrArg PrimeSpectrum.asIdeal h))
    rcases (hcmono P Q hPQ.1.le).eq_or_lt with heq | hlt
    · have hc : Q.asIdeal.comap f = P.asIdeal.comap f := (congrArg PrimeSpectrum.asIdeal heq).symm
      have hH : H Q = H P := by simp only [H, heq]
      have h1 := relTrdeg_lt_of_lt_of_comap_eq (R := R) (P := P.asIdeal) (Q := Q.asIdeal) hPQ.1 hc
      obtain ⟨x, hxQ, hxP⟩ := exists_mem_notMem_of_lt (show P.asIdeal < Q.asIdeal from hPQ.1)
      have h2 := relTrdeg_le_add_of_minimal (R := R) hle {x} (by simpa using hxQ)
        fun Q' hQ' h1 h2 _ h4 => hbetw Q' hQ' h1 h2 fun h => hxP (h ▸ h4 (by simp))
      have := hbound P
      have := hbound Q
      simp only [g, hH, Finset.card_singleton] at h2 ⊢
      omega
    · have hcov' : PrimeSpectrum.comap f P ⋖ PrimeSpectrum.comap f Q := by
        refine ⟨hlt, fun r h1 h2 => ?_⟩
        obtain ⟨Q', hQ', hPQ', hQ'Q, hQ'c⟩ := exists_prime_between (R := R) hle hqv r.asIdeal
          h1.le h2.le
        have hne1 : Q' ≠ P.asIdeal := by
          rintro rfl
          exact h1.ne (PrimeSpectrum.ext hQ'c)
        have hne2 : Q' ≠ Q.asIdeal := by
          rintro rfl
          exact h2.ne (PrimeSpectrum.ext hQ'c.symm)
        exact hne2 (hbetw Q' hQ' hPQ' hQ'Q hne1)
      have hH : H Q = H P + 1 := by
        simp only [H]
        rw [height_eq_of_covBy hqv hcov', ENat.toNat_add (hfin _) (by simp)]
        simp
      have h1 := relTrdeg_le_of_le (R := R) hle hqv
      have h2 := relTrdeg_le_add_of_minimal (R := R) hle ∅ (by simp)
        fun Q' hQ' h1 h2 h3 _ => by
          refine hbetw Q' hQ' h1 h2 ?_
          rintro rfl
          apply hlt.ne
          refine PrimeSpectrum.ext (le_antisymm (Ideal.comap_mono hle) fun r hr => ?_)
          exact h3 r hr
      have := hbound P
      have := hbound Q
      simp only [g, hH, Finset.card_empty, add_zero] at h2 ⊢
      omega
  refine isCatenaryOrder_of_grade g ?_ hcov
  intro P Q hPQ
  have hle : P.asIdeal ≤ Q.asIdeal := hPQ.le
  rcases (hcmono P Q hPQ.le).eq_or_lt with heq | hlt
  · have hc : Q.asIdeal.comap f = P.asIdeal.comap f := (congrArg PrimeSpectrum.asIdeal heq).symm
    have hH : H Q = H P := by simp only [H, heq]
    have h1 := relTrdeg_lt_of_lt_of_comap_eq (R := R) (P := P.asIdeal) (Q := Q.asIdeal) hPQ hc
    have := hbound P
    simp only [g, hH]
    omega
  · have h1 := Hlt P Q hlt
    have h2 := relTrdeg_le_of_le (R := R) hle (hval _ inferInstance)
    have := hbound P
    simp only [g]
    omega

/-- The finite-dimensional case of `isCatenaryOrder_of_locallyChain_of_height_ne_top`. -/
theorem isCatenaryOrder_of_locallyChain [Algebra.FiniteType R A] (hdim : ringKrullDim R < ⊤)
    (hval : ∀ q : Ideal R, q.IsPrime → LocallyChain q) :
    IsCatenaryOrder (PrimeSpectrum A) := by
  refine isCatenaryOrder_of_locallyChain_of_height_ne_top (fun x hx => ?_) hval
  have h1 := Order.height_le_krullDim x
  rw [hx] at h1
  have h2 : (⊤ : WithBot ℕ∞) ≤ ringKrullDim R := h1
  exact absurd (h2.trans_lt hdim) (lt_irrefl _)

theorem LocallyChain.mono {q q' : Ideal R} (h : LocallyChain q') (hle : q ≤ q') :
    LocallyChain q := fun a b => by
  obtain ⟨s, hs, d, hd⟩ := h a b
  exact ⟨s, fun h' => hs (hle h'), d, hd⟩

/-- **Universal catenarity, locally finite-dimensional form.** A commutative ring all of whose
primes have finite height and whose localizations at primes are chain rings is universally
catenary. -/
theorem isUniversallyCatenaryRing_of_locallyChain_of_height_ne_top {R : Type u} [CommRing R]
    (hfin : ∀ x : PrimeSpectrum R, Order.height x ≠ ⊤)
    (hval : ∀ q : Ideal R, q.IsPrime → LocallyChain q) :
    IsUniversallyCatenaryRing R :=
  fun _ _ _ _ => isCatenaryOrder_of_locallyChain_of_height_ne_top hfin hval

/-- **Universal catenarity.** A commutative ring of finite Krull dimension whose localizations at
primes are chain rings is universally catenary. -/
theorem isUniversallyCatenaryRing_of_locallyChain {R : Type u} [CommRing R]
    (hdim : ringKrullDim R < ⊤) (hval : ∀ q : Ideal R, q.IsPrime → LocallyChain q) :
    IsUniversallyCatenaryRing R :=
  fun _ _ _ _ => isCatenaryOrder_of_locallyChain hdim hval

/-- **A finite-dimensional Prüfer domain is universally catenary** (Bouvier–Fontana; Malik–Mott;
Bouvier–Dobbs–Fontana 1988, Thm 6.2 (4) ⟹ (1)). -/
theorem isUniversallyCatenaryRing_of_prufer {R : Type u} [CommRing R] [IsDomain R]
    (hpr : ∀ I : Ideal R, I.FG → Module.Projective R I) (hdim : ringKrullDim R < ⊤) :
    IsUniversallyCatenaryRing R :=
  isUniversallyCatenaryRing_of_locallyChain hdim fun q _ =>
    have := valuationRing_localization_atPrime hpr q
    locallyChain_of_valuationRing q

end UCPrufer

open UCPrufer in
/-- **Arithmetical rings are locally chain rings.** If the ideal lattice of `R` is distributive,
then for every prime `q` and all `a, b` one divides the other after multiplying by an element
outside `q`.  From `(a) ⊆ (b) + (a - b)` and distributivity, `a = x b + y (a - b)` with
`y (a - b) ∈ (a)`; then `(1 - y) a = (x - y) b` and `y b ∈ (a)`, and one of `1 - y`, `y` is
outside `q`. -/
theorem locallyChain_of_distrib {R : Type*} [CommRing R]
    (h : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) (q : Ideal R) [hq : q.IsPrime] :
    LocallyChain q := by
  intro a b
  have ha : a ∈ Ideal.span {a} ⊓ (Ideal.span {b} ⊔ Ideal.span {a - b}) := by
    refine ⟨Ideal.mem_span_singleton_self a, ?_⟩
    have := Ideal.add_mem (Ideal.span {b} ⊔ Ideal.span {a - b})
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self b))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (a - b)))
    simpa using this
  rw [h] at ha
  obtain ⟨u, ⟨-, hub⟩, v, ⟨hva, hvab⟩, huv⟩ := Submodule.mem_sup.mp ha
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hub
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hvab
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hva
  by_cases hy : 1 - y ∈ q
  · have hy' : y ∉ q := fun h' => one_notMem q (by simpa using q.add_mem hy h')
    exact ⟨y, hy', y - t, Or.inr (by linear_combination ht)⟩
  · exact ⟨1 - y, hy, x - y, Or.inl (by linear_combination -huv)⟩

end DartLean
