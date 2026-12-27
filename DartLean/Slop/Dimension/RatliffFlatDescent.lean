module

public import DartLean.Slop.Excellence.Excellence

@[expose] public section

/-!
# Ratliff: an analytically irreducible local ring is universally catenary

The quasi-unmixed ⟹ universally catenary direction of Ratliff's theorem (H. Matsumura,
*Commutative Ring Theory*, Cambridge Stud. Adv. Math. 8 (1986), Theorems 31.5 and 31.6(iv)), in
the case where the completion is a domain.

* **Order theory.** `length_eq_height_of_isSaturatedChain`, `height_eq_add_one_of_covBy`: in a
  catenary order with `⊥` and finite heights, heights are lengths of saturated chains from `⊥`,
  so height jumps by one across covers.
* **Height-graded rings.** `HeightGraded S`: `ht y = ht x + 1` for every cover `x ⋖ y` in
  `Spec S`.  Noetherian height-graded ⟹ catenary (`isCatenaryOrder_of_heightGraded`); Noetherian
  catenary domain ⟹ height-graded (`heightGraded_of_isCatenaryOrder`).
* **Heights in quotients.** `height_map_mk_eq` (height in `S ⧸ I` = order height in `Z(I)`),
  `height_map_mk_mono`, `length_le_height_map_mk`, `height_map_mk_eq_zero_of_mem_minimalPrimes`,
  `height_map_mk_le_one_of_covBy`, `map_mk_mem_minimalPrimes`.
* **Descent.** `heightGraded_of_flat`: height-gradedness descends along a flat map of Noetherian
  rings that is surjective on spectra (the argument of Matsumura 31.5, using Mathlib's
  `Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown` and its easy half).
* **Assembly.** `isUniversallyCatenaryRing_of_isDomain_localCompletion`: `Â` a domain ⟹ `A`
  universally catenary, via `A[X₁,…,Xₙ] → Â[X₁,…,Xₙ]`.
-/

universe u

namespace DartLean

namespace RatliffUC

section Order

variable {α : Type*} [PartialOrder α]

/-- Appending a cover to a saturated chain gives a saturated chain. -/
theorem isSaturatedChain_snoc {p q r : α} {s : LTSeries α} (hs : IsSaturatedChain p q s)
    (hqr : q ⋖ r) : IsSaturatedChain p r (s.snoc r (by rw [hs.2.1]; exact hqr.1)) := by
  obtain ⟨hs1, hs2, hs3⟩ := hs
  have hsq : s.last < r := by rw [hs2]; exact hqr.1
  refine ⟨by simpa using hs1, by simp, ?_⟩
  rintro ⟨m, hm⟩
  simp only [RelSeries.snoc_length] at hm
  rcases Nat.lt_or_ge m s.length with hm' | hm'
  · have e1 : (s.snoc r hsq) (⟨m, hm⟩ : Fin (s.snoc r hsq).length).castSucc
        = s ⟨m, by omega⟩ := RelSeries.snoc_castSucc s r hsq ⟨m, by omega⟩
    have e2 : (s.snoc r hsq) (⟨m, hm⟩ : Fin (s.snoc r hsq).length).succ
        = s ⟨m + 1, by omega⟩ := RelSeries.snoc_castSucc s r hsq ⟨m + 1, by omega⟩
    rw [e1, e2]
    exact hs3 ⟨m, hm'⟩
  · obtain rfl : m = s.length := by omega
    have e1 : (s.snoc r hsq) (⟨s.length, hm⟩ : Fin (s.snoc r hsq).length).castSucc = s.last :=
      RelSeries.snoc_castSucc s r hsq (Fin.last s.length)
    have e2 : (s.snoc r hsq) (⟨s.length, hm⟩ : Fin (s.snoc r hsq).length).succ = r :=
      RelSeries.last_snoc' s r hsq
    rw [e1, e2, hs2]
    exact hqr

variable [OrderBot α]

/-- In a catenary order with a bottom element and finite heights, every saturated chain from `⊥`
to `x` has length `height x`. -/
theorem length_eq_height_of_isSaturatedChain (hcat : IsCatenaryOrder α)
    (hfin : ∀ x : α, Order.height x < ⊤) {x : α} {s : LTSeries α}
    (hs : IsSaturatedChain ⊥ x s) : (s.length : ℕ∞) = Order.height x := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hfin x).ne
  obtain ⟨l, hl1, hl2⟩ := Order.exists_series_of_le_height x (n := n) (by rw [← hn])
  have hll : (l.length : ℕ∞) = Order.height l.last := by rw [hl1, hl2, hn]
  have hidx := Order.height_eq_index_of_length_eq_height_last hll
  have hsat : IsSaturatedChain ⊥ x l := by
    refine ⟨?_, hl1, fun i => ⟨l.step i, fun z hz1 hz2 => ?_⟩⟩
    · have h0 := hidx 0
      simp only [Fin.val_zero, Nat.cast_zero, Order.height_eq_zero] at h0
      exact h0.eq_bot
    · have h1 := Order.height_strictMono hz1 (hfin _)
      have h2 := Order.height_strictMono hz2 (hfin _)
      rw [hidx, Fin.val_castSucc] at h1
      rw [hidx, Fin.val_succ] at h2
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hfin z).ne
      rw [← hk] at h1 h2
      norm_cast at h1 h2
      omega
  rw [hcat.2 ⊥ x s l hs hsat, hl2, hn]

/-- In a catenary order with a bottom element and finite heights, height jumps by one across
covers. -/
theorem height_eq_add_one_of_covBy (hcat : IsCatenaryOrder α)
    (hfin : ∀ x : α, Order.height x < ⊤) {a b : α} (hab : a ⋖ b) :
    Order.height b = Order.height a + 1 := by
  obtain ⟨s, hs⟩ := hcat.1 ⊥ a bot_le
  have h1 := length_eq_height_of_isSaturatedChain hcat hfin hs
  have h2 := length_eq_height_of_isSaturatedChain hcat hfin (isSaturatedChain_snoc hs hab)
  rw [← h1, ← h2, RelSeries.snoc_length]
  push_cast
  rfl

end Order


section Ring

open Ideal

variable {S : Type*} [CommRing S]

/-- `S` is **height-graded** if the height of primes jumps by exactly one across every covering
relation of `Spec S`. -/
def HeightGraded (S : Type*) [CommRing S] : Prop :=
  ∀ x y : PrimeSpectrum S, x ⋖ y → y.asIdeal.height = x.asIdeal.height + 1

theorem height_lt_top_of_isNoetherianRing [IsNoetherianRing S] (x : PrimeSpectrum S) :
    x.asIdeal.height < ⊤ :=
  Ideal.height_lt_top_of_isPrime

/-- A Noetherian height-graded ring is catenary. -/
theorem isCatenaryOrder_of_heightGraded [IsNoetherianRing S] (h : HeightGraded S) :
    IsCatenaryOrder (PrimeSpectrum S) := by
  refine isCatenaryOrder_of_grade (fun x => (x.asIdeal.height).toNat) (fun x y hxy => ?_)
    (fun x y hxy => ?_)
  · have h1 := Ideal.height_strict_mono_of_isPrime (I := x.asIdeal) (J := y.asIdeal) hxy
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (height_lt_top_of_isNoetherianRing x).ne
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (height_lt_top_of_isNoetherianRing y).ne
    rw [← ha, ← hb] at h1 ⊢
    simpa using h1
  · simp only [h x y hxy]
    rw [ENat.toNat_add (height_lt_top_of_isNoetherianRing x).ne (by simp)]
    rfl

/-- A Noetherian catenary domain is height-graded. -/
theorem heightGraded_of_isCatenaryOrder [IsNoetherianRing S] [IsDomain S]
    (hcat : IsCatenaryOrder (PrimeSpectrum S)) : HeightGraded S := by
  intro x y hxy
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  refine height_eq_add_one_of_covBy hcat (fun z => ?_) hxy
  rw [← PrimeSpectrum.height_eq_orderHeight]
  exact height_lt_top_of_isNoetherianRing z

/-- The height of the image of a prime `Q ⊇ I` in `S ⧸ I` is the order height of `Q` inside the
closed set `Z(I)`. -/
theorem height_map_mk_eq (I Q : Ideal S) [Q.IsPrime] (hIQ : I ≤ Q) :
    (Q.map (Ideal.Quotient.mk I)).height =
      Order.height (⟨⟨Q, ‹_›⟩, hIQ⟩ : PrimeSpectrum.zeroLocus (R := S) I) := by
  set e := I.primeSpectrumQuotientOrderIsoZeroLocus
  have := PrimeSpectrum.height_eq_orderHeight (e.symm ⟨⟨Q, ‹_›⟩, hIQ⟩)
  rw [Order.height_orderIso] at this
  rw [← this]
  rfl

theorem height_map_mk_mono {I P Q : Ideal S} [P.IsPrime] [Q.IsPrime] (hIP : I ≤ P) (hPQ : P ≤ Q) :
    (Q.map (Ideal.Quotient.mk P)).height ≤ (Q.map (Ideal.Quotient.mk I)).height := by
  rw [height_map_mk_eq P Q hPQ, height_map_mk_eq I Q (hIP.trans hPQ)]
  let f : PrimeSpectrum.zeroLocus (R := S) P → PrimeSpectrum.zeroLocus (R := S) I :=
    fun x => ⟨x.val, fun _ hy => x.property (hIP hy)⟩
  exact Order.height_le_height_apply_of_strictMono f (fun _ _ h => h) _

theorem length_le_height_map_mk {P Q : Ideal S} [P.IsPrime] [Q.IsPrime]
    (s : LTSeries (PrimeSpectrum S))
    (hhead : P ≤ s.head.asIdeal) (hlast : s.last.asIdeal = Q) :
    (s.length : ℕ∞) ≤ (Q.map (Ideal.Quotient.mk P)).height := by
  have hPQ : P ≤ Q := by
    rw [← hlast]; exact hhead.trans (s.monotone (Fin.zero_le _))
  rw [height_map_mk_eq P Q hPQ]
  have hmem : ∀ i, s i ∈ PrimeSpectrum.zeroLocus (R := S) P := fun i =>
    (show P ≤ (s i).asIdeal from hhead.trans (s.monotone (Fin.zero_le _)))
  let t : LTSeries (PrimeSpectrum.zeroLocus (R := S) P) :=
    ⟨s.length, fun i => ⟨s i, hmem i⟩, fun i => s.step i⟩
  refine Order.length_le_height (p := t) ?_
  change s.last ≤ _
  rw [← PrimeSpectrum.asIdeal_le_asIdeal, hlast]

theorem height_map_mk_eq_zero_of_mem_minimalPrimes {I Q : Ideal S} (hQ : Q ∈ I.minimalPrimes) :
    have : Q.IsPrime := hQ.1.1
    (Q.map (Ideal.Quotient.mk I)).height = 0 := by
  have : Q.IsPrime := hQ.1.1
  rw [height_map_mk_eq I Q hQ.1.2, Order.height_eq_zero]
  intro y hy
  have := hQ.2 ⟨y.val.isPrime, y.property⟩ hy
  exact this

theorem height_map_mk_le_one_of_covBy {p q : PrimeSpectrum S} (hpq : p ⋖ q) :
    (q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)).height ≤ 1 := by
  rw [height_map_mk_eq p.asIdeal q.asIdeal hpq.1.le]
  have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
  rw [h1, Order.height_le_coe_iff]
  intro y hy
  have hpy : p ≤ y.val := y.property
  have hyq : y.val < q := hy
  have : y.val = p := by
    by_contra hne
    exact hpq.2 (lt_of_le_of_ne hpy (Ne.symm hne)) hyq
  have hmin : IsMin y := fun z hz => by
    have : p ≤ z.val := z.property
    exact (show y.val ≤ z.val by rw [‹y.val = p›]; exact this)
  rw [Order.height_eq_zero.mpr hmin]
  norm_num

end Ring

section Descent

open Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- A prime minimal over `qS` stays minimal over the image of `qS` modulo any `pS ≤ qS`. -/
theorem map_mk_mem_minimalPrimes {I J Q : Ideal S} (hIJ : I ≤ J) (hQ : Q ∈ J.minimalPrimes) :
    Q.map (Ideal.Quotient.mk I) ∈ (J.map (Ideal.Quotient.mk I)).minimalPrimes := by
  have hQp : Q.IsPrime := hQ.1.1
  have hIQ : I ≤ Q := hIJ.trans hQ.1.2
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ Q := by rw [Ideal.mk_ker]; exact hIQ
  have hQbar : (Q.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hcomapQ : (Q.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = Q := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_eq_left.mpr hIQ
  refine ⟨⟨hQbar, Ideal.map_mono hQ.1.2⟩, fun Y hY hYQ => ?_⟩
  have hYp : Y.IsPrime := hY.1
  have hJY : J ≤ Y.comap (Ideal.Quotient.mk I) := Ideal.map_le_iff_le_comap.mp hY.2
  have hle : Y.comap (Ideal.Quotient.mk I) ≤ Q := by
    rw [← hcomapQ]; exact Ideal.comap_mono hYQ
  have := hQ.2 ⟨Ideal.comap_isPrime Y (Ideal.Quotient.mk I), hJY⟩ hle
  calc Q.map (Ideal.Quotient.mk I) ≤ (Y.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) :=
        Ideal.map_mono this
    _ = Y := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Y

/-- **Descent of height-gradedness along a faithfully flat map** (the heart of Matsumura,
*Commutative Ring Theory*, Theorem 31.5).  Let `R → S` be a flat map of Noetherian rings which is
surjective on spectra.  If `S` is height-graded, so is `R`.

For a cover `p ⋖ q` choose `Q` minimal over `qS` (so `ht Q = ht q`), and `P ⊆ Q` minimal over
`pS` lying over `p` (so `ht P = ht p`); a saturated chain from `P` to `Q` has length
`ht Q - ht P`, and its length is at most the height of `Q` in `S ⧸ pS`, which is at most the height
of `q` in `R ⧸ p` (`≤ 1`) plus the height of `Q` in its fibre (`0`). -/
theorem heightGraded_of_flat [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S))) (hS : HeightGraded S) :
    HeightGraded R := by
  intro p q hpq
  refine le_antisymm ?_ (Ideal.height_add_one_le_of_lt_of_isPrime hpq.1)
  -- `Q` minimal over `qS`, lying over `q`
  obtain ⟨Q0, hQ0⟩ := hsurj q
  have hqQ0 : q.asIdeal.map (algebraMap R S) ≤ Q0.asIdeal := by
    rw [Ideal.map_le_iff_le_comap, ← PrimeSpectrum.comap_asIdeal, hQ0]
  obtain ⟨Q, hQmin, hQle⟩ := Ideal.exists_minimalPrimes_le hqQ0
  have hQp : Q.IsPrime := hQmin.1.1
  have hQover : Q.comap (algebraMap R S) = q.asIdeal := by
    refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp hQmin.1.2)
    rw [← hQ0]; exact Ideal.comap_mono hQle
  have hQlies : Q.LiesOver q.asIdeal := ⟨hQover.symm⟩
  -- `P ≤ Q` minimal over `pS`, lying over `p`
  obtain ⟨P0, hP0Q, hP0p, hP0lies⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := p.asIdeal) (q := q.asIdeal) Q hpq.1.le
  have hpP0 : p.asIdeal.map (algebraMap R S) ≤ P0 := by
    rw [Ideal.map_le_iff_le_comap, ← Ideal.under_def, ← hP0lies.over]
  obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le hpP0
  have hPp : P.IsPrime := hPmin.1.1
  have hPover : P.comap (algebraMap R S) = p.asIdeal := by
    refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp hPmin.1.2)
    rw [hP0lies.over, Ideal.under_def]; exact Ideal.comap_mono hPle
  have hPlies : P.LiesOver p.asIdeal := ⟨hPover.symm⟩
  have hPQ : P ≤ Q := hPle.trans hP0Q
  -- heights of `Q` and `P`
  have h1 : q.asIdeal.height ≤ Q.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q.asIdeal Q]
    exact le_self_add
  have h2 : P.height ≤ p.asIdeal.height := by
    have := Ideal.height_le_height_add_of_liesOver p.asIdeal P
    rwa [height_map_mk_eq_zero_of_mem_minimalPrimes hPmin, add_zero] at this
  -- a saturated chain from `P` to `Q`
  obtain ⟨s, hs⟩ := (isCatenaryOrder_of_heightGraded hS).1 ⟨P, hPp⟩ ⟨Q, hQp⟩ hPQ
  have h3 : Q.height = P.height + s.length := by
    have hcov : ∀ ⦃x y : PrimeSpectrum S⦄, x ⋖ y →
        (y.asIdeal.height).toNat = (x.asIdeal.height).toNat + 1 := by
      intro x y hxy
      rw [hS x y hxy, ENat.toNat_add (height_lt_top_of_isNoetherianRing x).ne (by simp)]
      rfl
    have := grade_eq_of_isSaturatedChain hcov hs
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp
      (height_lt_top_of_isNoetherianRing (⟨P, hPp⟩ : PrimeSpectrum S)).ne
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp
      (height_lt_top_of_isNoetherianRing (⟨Q, hQp⟩ : PrimeSpectrum S)).ne
    change (Q.height).toNat = (P.height).toNat + s.length at this
    change (a : ℕ∞) = P.height at ha
    change (b : ℕ∞) = Q.height at hb
    rw [← ha, ← hb] at this ⊢
    simp only [ENat.toNat_natCast] at this
    rw [this]; push_cast; rfl
  -- the chain length is bounded by the height of `Q` in `S ⧸ pS`
  have h4 : (s.length : ℕ∞) ≤ (Q.map (Ideal.Quotient.mk (p.asIdeal.map (algebraMap R S)))).height :=
    (length_le_height_map_mk s (by rw [hs.1]) (by rw [hs.2.1])).trans
      (height_map_mk_mono hPmin.1.2 hPQ)
  -- ... which is bounded by the height of `q` in `R ⧸ p`
  have h5 : (Q.map (Ideal.Quotient.mk (p.asIdeal.map (algebraMap R S)))).height ≤ 1 := by
    set pS := p.asIdeal.map (algebraMap R S)
    have hpSQ : pS ≤ Q := hPmin.1.2.trans hPQ
    have hker : RingHom.ker (Ideal.Quotient.mk pS) ≤ Q := by rw [Ideal.mk_ker]; exact hpSQ
    set Qb := Q.map (Ideal.Quotient.mk pS)
    have hQb : Qb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    set qb := q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)
    have hkerq : RingHom.ker (Ideal.Quotient.mk p.asIdeal) ≤ q.asIdeal := by
      rw [Ideal.mk_ker]; exact hpq.1.le
    have hqb : qb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hkerq
    have hcomp : (algebraMap (R ⧸ p.asIdeal) (S ⧸ pS)).comp (Ideal.Quotient.mk p.asIdeal) =
        (Ideal.Quotient.mk pS).comp (algebraMap R S) := by
      ext x; exact Ideal.Quotient.algebraMap_quotient_map_quotient x
    have hlies : Qb.LiesOver qb := by
      refine ⟨?_⟩
      rw [Ideal.under_def]
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.mem_comap, Ideal.Quotient.algebraMap_quotient_map_quotient,
        Ideal.mem_quotient_iff_mem hpSQ, Ideal.mem_quotient_iff_mem hpq.1.le, ← Ideal.mem_comap,
        hQover]
    have key := Ideal.height_le_height_add_of_liesOver qb Qb
    have hmin : Qb ∈ (qb.map (algebraMap (R ⧸ p.asIdeal) (S ⧸ pS))).minimalPrimes := by
      have : qb.map (algebraMap (R ⧸ p.asIdeal) (S ⧸ pS)) =
          (q.asIdeal.map (algebraMap R S)).map (Ideal.Quotient.mk pS) := by
        rw [Ideal.map_map, hcomp, ← Ideal.map_map]
      rw [this]
      exact map_mk_mem_minimalPrimes (Ideal.map_mono hpq.1.le) hQmin
    rw [height_map_mk_eq_zero_of_mem_minimalPrimes hmin, add_zero] at key
    exact key.trans (height_map_mk_le_one_of_covBy hpq)
  calc q.asIdeal.height ≤ Q.height := h1
    _ = P.height + s.length := h3
    _ ≤ p.asIdeal.height + 1 := add_le_add h2 (h4.trans h5)

end Descent

section Completion

open scoped TensorProduct

/-- **An analytically irreducible Noetherian local ring is universally catenary.**  If the
completion `Â` of a Noetherian local ring `A` is a domain, then `A` is universally catenary.

This is Matsumura, *Commutative Ring Theory*, Theorem 31.6(iv) (Ratliff) in the special case of a
domain completion.  For each `n`, `A[X₁,…,Xₙ] → A[X₁,…,Xₙ] ⊗_A Â ≅ Â[X₁,…,Xₙ]` is faithfully
flat; `Â[X₁,…,Xₙ]` is a catenary (`Â` complete, `isUniversallyCatenaryRing_of_isAdicComplete`)
Noetherian domain, hence height-graded, and height-gradedness descends
(`heightGraded_of_flat`). -/
theorem isUniversallyCatenaryRing_of_isDomain_localCompletion (A : Type u) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsDomain (localCompletion A)] :
    IsUniversallyCatenaryRing A := by
  intro B _ _ hft
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  suffices hcat : IsCatenaryOrder (PrimeSpectrum (MvPolynomial (Fin n) A)) by
    have hquot : IsCatenaryOrder (PrimeSpectrum (MvPolynomial (Fin n) A ⧸ RingHom.ker f.toRingHom)) :=
      isCatenaryOrder_quotient _ hcat
    exact IsCatenaryOrder.of_orderIso
      (PrimeSpectrum.comapEquiv (Ideal.quotientKerAlgEquivOfSurjective hf).toRingEquiv) hquot
  have : Module.FaithfullyFlat A (localCompletion A) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let R := MvPolynomial (Fin n) A
  let S := R ⊗[A] localCompletion A
  have hff : Module.FaithfullyFlat R S := inferInstance
  let e : S ≃+* MvPolynomial (Fin n) (localCompletion A) :=
    (Algebra.TensorProduct.comm A R (localCompletion A)).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv A (localCompletion A)).toRingEquiv
  have : IsNoetherianRing S := isNoetherianRing_of_ringEquiv _ e.symm
  have : IsDomain S := e.toMulEquiv.isDomain
  have hcatT : IsCatenaryOrder (PrimeSpectrum (MvPolynomial (Fin n) (localCompletion A))) :=
    isUniversallyCatenaryRing_of_isAdicComplete (localCompletion A) _ inferInstance
  have hcatS : IsCatenaryOrder (PrimeSpectrum S) :=
    IsCatenaryOrder.of_orderIso (PrimeSpectrum.comapEquiv e.symm) hcatT
  exact isCatenaryOrder_of_heightGraded (heightGraded_of_flat (R := R) (S := S)
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat) (heightGraded_of_isCatenaryOrder hcatS))

end Completion

end RatliffUC

end DartLean
