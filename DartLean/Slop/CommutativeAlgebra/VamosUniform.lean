module

public import DartLean.Slop.Distributive.ArithmeticalCriterion
public import DartLean.Slop.Valuation.FGCWaist
public import DartLean.Slop.RingTheorems.T_100032
public import DartLean.Slop.RingProperties.P_85.Meta

@[expose] public section

universe u

namespace DartLean

/-! # Uniform dimension `1` from Vámos (1977), Lemmas 0, 7 and 10

P. Vámos, *The decomposition of finitely generated modules and fractionally self-injective
rings*, J. London Math. Soc. (2) **16** (1977), 209–220.

* `VamosUniform.exists_split_of_span_inf_eq_bot` — **Lemma 0** (p. 211): in an arithmetical ring,
  `Ru ∩ Rv = 0` gives `s + t = 1` with `s v = 0 = t u` (so `Ann u + Ann v = R`, and
  `Ru + Rv = R(u + v)`).
* `VamosUniform.isDomain_of_arith` — **Lemma 7** (p. 213), strengthened: a reduced, connected,
  arithmetical ring of finite uniform dimension is a *domain*.
* `VamosUniform.exists_least_prime_of_isFGCRing` — the step `(i) ⟹ (ii)` of **Lemma 10**
  (p. 216), with no "finitary" hypothesis: a connected FGC ring has a prime contained in every
  prime (its minimal primes are finite and pairwise comaximal, so two of them would split off a
  nontrivial idempotent modulo the nilradical, which lifts).
* `VamosUniform.P_85_left_of_isFGCRing` — an FGC ring has finite uniform dimension (Vámos's
  remark after Lemma 9, p. 215).
* `VamosUniform.P_105_right_of_left`, `VamosUniform.udim_both_of_P_105` — for commutative rings,
  uniformity (hence `udim = 1`) on one side gives it on the other. -/

namespace VamosUniform

section Comm

variable {R : Type u} [CommRing R]

/-- **Vámos, Lemma 0** (p. 211). In an arithmetical ring, if `Ru ∩ Rv = 0` then
`1 = s + t` with `s ∈ Ann v` and `t ∈ Ann u`. -/
theorem exists_split_of_span_inf_eq_bot (h : ArithCriterion R) {u v : R}
    (huv : Ideal.span {u} ⊓ Ideal.span {v} = ⊥) :
    ∃ s t : R, s + t = 1 ∧ s * v = 0 ∧ t * u = 0 := by
  obtain ⟨s, t, a, b, hst, hs, ht⟩ := h u v
  have hmem : ∀ x, x ∈ Ideal.span {u} → x ∈ Ideal.span {v} → x = 0 := fun x hu hv => by
    have : x ∈ Ideal.span {u} ⊓ Ideal.span {v} := ⟨hu, hv⟩
    rwa [huv, Submodule.mem_bot] at this
  refine ⟨s, t, hst, hmem _ ?_ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self v)),
    hmem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self u)) ?_⟩
  · rw [hs]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self u)
  · rw [ht]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self v)

/-- In a reduced commutative ring, `x c = 0` forces `Rc ∩ Rx = 0`. -/
theorem span_inf_eq_bot_of_mul_eq_zero [IsReduced R] {c x : R} (h : x * c = 0) :
    Ideal.span {c} ⊓ Ideal.span {x} = ⊥ := by
  refine le_bot_iff.mp fun y hy => ?_
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy.1
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp hy.2
  refine (Submodule.mem_bot R).mpr (IsNilpotent.eq_zero ⟨2, ?_⟩)
  calc (r * c) ^ 2 = (r' * x) * (r * c) := by rw [sq, hr']
    _ = r' * r * (x * c) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- **Vámos, Lemma 7** (p. 213), with the stronger conclusion *domain*: a nontrivial reduced
arithmetical ring with no idempotents but `0, 1` and finite uniform dimension is a domain.

Proof: if `a b = 0` with `a, b ≠ 0`, grow `c₀ = a`, `c_{n+1} = c_n + x_n` where `x_n ≠ 0` kills
`c_n`. Each step `R c_{n+1} = R c_n ⊕ R x_n` (Lemma 0), so `R c_n` contains `n` independent
nonzero ideals, contradicting finite uniform dimension. A step can fail to continue only if
`Ann c ∩ Ann x = 0` for some `c, x ≠ 0` with `Rc ∩ Rx = 0`; then the Lemma 0 splitting
`1 = s + t` has `s t ∈ Ann c ∩ Ann x = 0`, so `s` is a nontrivial idempotent. -/
theorem isDomain_of_arith [Nontrivial R] [IsReduced R] (harith : ArithCriterion R)
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hfin : HasFiniteUniformDimension R R) : IsDomain R := by
  have hgood : ∀ c x : R, c ≠ 0 → x ≠ 0 → Ideal.span {c} ⊓ Ideal.span {x} = ⊥ →
      ∃ y : R, y ≠ 0 ∧ y * c = 0 ∧ y * x = 0 := by
    intro c x hc hx hcx
    by_contra hno
    push Not at hno
    obtain ⟨s, t, hst, hsx, htc⟩ := exists_split_of_span_inf_eq_bot harith hcx
    have hst0 : s * t = 0 := by
      by_contra hne
      exact hno (s * t) hne (by linear_combination s * htc) (by linear_combination t * hsx)
    have hs : IsIdempotentElem s := by
      unfold IsIdempotentElem; linear_combination s * hst - hst0
    rcases hconn s hs with h | h
    · exact hc (by linear_combination htc - c * hst + c * h)
    · exact hx (by linear_combination hsx - x * h)
  have key : ∀ a b : R, a ≠ 0 → b ≠ 0 → b * a = 0 → ∀ n : ℕ, ∃ c : R, c ≠ 0 ∧
      HasIndepChain n (Ideal.span {c}) ∧ ∃ x : R, x ≠ 0 ∧ x * c = 0 := by
    intro a b ha hb hab n
    induction n with
    | zero => exact ⟨a, ha, trivial, b, hb, hab⟩
    | succ n ih =>
      obtain ⟨c, hc, hch, x, hx, hxc⟩ := ih
      have hcx := span_inf_eq_bot_of_mul_eq_zero hxc
      obtain ⟨y, hy, hyc, hyx⟩ := hgood c x hc hx hcx
      obtain ⟨s, t, hst, hsx, htc⟩ := exists_split_of_span_inf_eq_bot harith hcx
      refine ⟨c + x, fun h => hx ?_, ?_, y, hy, by linear_combination hyc + hyx⟩
      · linear_combination (-x) * hst + hsx + t * h - htc
      · have hx1 : HasIndepChain 1 (Ideal.span {x}) :=
          hasIndepChain_one_iff.mpr (by simpa [Ideal.span_singleton_eq_bot] using hx)
        have hdis : Disjoint (Ideal.span {x}) (Ideal.span {c}) := by
          rw [disjoint_iff, inf_comm]; exact hcx
        have h2 := HasIndepChain.add hdis hx1 hch
        rw [add_comm] at h2
        refine h2.mono (sup_le ?_ ?_)
        · rw [Ideal.span_singleton_le_span_singleton]
          exact ⟨t, by linear_combination hsx - htc - x * hst⟩
        · rw [Ideal.span_singleton_le_span_singleton]
          exact ⟨s, by linear_combination htc - hsx - c * hst⟩
  have : NoZeroDivisors R := by
    refine ⟨fun {a b} hab => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨c, -, hch, -⟩ :=
      key a b hne.1 hne.2 (by rw [mul_comm]; exact hab) ((udim R R).toNat + 1)
    have := (hasIndepChain_le_udim (hch.mono le_top)).trans (udim_eq_toNat hfin).le
    norm_cast at this
    omega
  exact NoZeroDivisors.to_isDomain R

/-- **Vámos, Lemma 10, `(i) ⟹ (ii)`** (p. 216), without the "finitary" hypothesis: a nontrivial
FGC ring with no idempotents but `0, 1` has a prime contained in every prime.

The minimal primes are finite (`IsFGCRing.finite_minimalPrimes`, Brandal–Wiegand) and pairwise
comaximal. If `q ≠ p` were two of them, `p + ⋂_{r ≠ p} r = R` gives `1 = a + b` with `a b` in
every minimal prime, i.e. nilpotent; `a` is idempotent mod the nilradical and lifts to an
idempotent `e`, which is neither `0` (else `1 = a + b ∈ q`) nor `1` (else `1 ∈ p`). -/
theorem exists_least_prime_of_isFGCRing [Nontrivial R] (hR : IsFGCRing R)
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∃ P : Ideal R, P.IsPrime ∧ ∀ Q : Ideal R, Q.IsPrime → P ≤ Q := by
  classical
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := m) bot_le
  have hfin := hR.finite_minimalPrimes
  have hnilQ : ∀ x : R, (∀ Q : Ideal R, Q.IsPrime → x ∈ Q) → IsNilpotent x := fun x hx => by
    rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
    exact fun Q hQ => hx Q hQ
  have huniq : ∀ q ∈ minimalPrimes R, q = p := by
    intro q hq
    by_contra hne
    set s : Finset (Ideal R) := hfin.toFinset.erase p with hs
    have hqs : q ∈ s := Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr hq⟩
    have hcop : IsCoprime p (⨅ r ∈ s, r) := by
      refine Ideal.isCoprime_biInf fun r hr => Ideal.isCoprime_iff_sup_eq.mpr ?_
      obtain ⟨hrp, hr⟩ := Finset.mem_erase.mp hr
      exact hR.sup_eq_top_of_mem_minimalPrimes hp (hfin.mem_toFinset.mp hr) (Ne.symm hrp)
    have h1 : (1 : R) ∈ p ⊔ ⨅ r ∈ s, r := by
      rw [Ideal.isCoprime_iff_sup_eq.mp hcop]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    have hbr : ∀ r ∈ s, b ∈ r := fun r hr => by
      have := Submodule.mem_iInf _ |>.mp hb r
      exact (Submodule.mem_iInf _).mp this hr
    have hprod : ∀ Q : Ideal R, Q.IsPrime → a * b ∈ Q := by
      intro Q hQ
      obtain ⟨r, hr, hrQ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := Q) bot_le
      by_cases hrp : r = p
      · exact hrQ (Ideal.mul_mem_right _ _ (hrp ▸ ha))
      · exact hrQ (Ideal.mul_mem_left _ _
          (hbr r (Finset.mem_erase.mpr ⟨hrp, hfin.mem_toFinset.mpr hr⟩)))
    set f := Ideal.Quotient.mk (nilradical R) with hf
    have hker : ∀ x ∈ RingHom.ker f, IsNilpotent x := fun x hx => by
      rw [hf, Ideal.mk_ker] at hx; exact hx
    have hidem : IsIdempotentElem (f a) := by
      unfold IsIdempotentElem
      rw [← map_mul, Ideal.Quotient.eq]
      have : a * a - a = -(a * b) := by linear_combination a * hab
      rw [this]
      exact neg_mem (hnilQ _ hprod)
    obtain ⟨e, he, hfe⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent f hker (f a) ⟨a, rfl⟩
      hidem
    have hea : e - a ∈ nilradical R := Ideal.Quotient.eq.mp hfe
    have hqp : q.IsPrime := hq.1.1
    have hpp : p.IsPrime := hp.1.1
    rcases hconn e he with h | h
    · subst h
      have haq : a ∈ q := by
        have := nilradical_le_prime q (neg_mem hea)
        simpa using this
      exact hqp.ne_top ((Ideal.eq_top_iff_one _).mpr (hab ▸ q.add_mem haq (hbr q hqs)))
    · subst h
      have h1a : 1 - a ∈ p := nilradical_le_prime p hea
      exact hpp.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using p.add_mem h1a ha))
  refine ⟨p, hp.1.1, fun Q hQ => ?_⟩
  obtain ⟨q, hq, hqQ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := Q) bot_le
  rwa [huniq q hq] at hqQ

/-- An FGC ring with a prime contained in every prime is uniform or zero: any two nonzero ideals
meet (`inf_ne_bot_of_unique_minimalPrime`, Vámos Lemma 9). -/
theorem P_105_left_of_isFGCRing [Nontrivial R] (hR : IsFGCRing R)
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : P_105.left R := by
  obtain ⟨P, hP, hmin⟩ := exists_least_prime_of_isFGCRing hR hconn
  exact ⟨inferInstance, fun I J hI hJ =>
    UniformFGC.inf_ne_bot_of_unique_minimalPrime hR hP hmin hI hJ⟩

/-- **An FGC ring has finite uniform dimension** (Vámos, remark after Lemma 9, p. 215): it is a
finite product `∏ R ⧸ (1 - eᵢ)` of FGC rings each with a least prime
(`IsFGCRing.exists_idempotent_decomposition`), each factor is zero or uniform, and finite
uniform dimension survives finite products (`MP_5_P_85`). -/
theorem P_85_left_of_isFGCRing (hR : IsFGCRing R) : P_85.left R := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have : Finite R := Finite.of_subsingleton
    exact P_85_of_finite
  obtain ⟨ι, hι, e, hbij, hleast⟩ := hR.exists_idempotent_decomposition
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : Subsingleton (∀ i, R ⧸ Ideal.span {1 - e i}) := inferInstance
    exact zero_ne_one (hbij.1 (Subsingleton.elim (_ : ∀ i, R ⧸ Ideal.span {1 - e i}) _))
  have hfac : ∀ i, P_85.left (R ⧸ Ideal.span {1 - e i}) := by
    intro i
    obtain ⟨P, hP, hmin⟩ := hleast i
    have hA := hR.quotient (Ideal.span {1 - e i})
    exact hasFiniteUniformDimension_of_inf_ne_bot fun I J hI hJ =>
      UniformFGC.inf_ne_bot_of_unique_minimalPrime hA hP hmin hI hJ
  have hpi := MP_5_P_85 (ι := ι) (fun i => R ⧸ Ideal.span {1 - e i}) hfac
  exact P_85.well_defined (RingEquiv.ofBijective _ hbij).symm hpi

end Comm

section Transport

variable {R : Type u} [Ring R]

/-- For a commutative ring, uniform on the left gives uniform on the right. -/
theorem P_105_right_of_left (hc : IsMulCommutative R) (h : P_105.left R) : P_105.right R := by
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact P_105.well_defined (RingEquiv.toOpposite R) h

/-- For a commutative ring, finite uniform dimension on the left gives it on the right. -/
theorem P_85_right_of_left (hc : IsMulCommutative R) (h : P_85.left R) : P_85.right R := by
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact P_85.well_defined (RingEquiv.toOpposite R) h

/-- For a commutative ring, uniform ⟹ uniform dimension `1` on both sides (`T_100032`). -/
theorem udim_both_of_P_105 (hc : IsMulCommutative R) (h : P_105.left R) :
    udim R R = 1 ∧ udim Rᵐᵒᵖ Rᵐᵒᵖ = 1 :=
  ⟨T_100032.mp h, T_100032.mp (P_105_right_of_left hc h)⟩

/-- A ring that is uniform on the left has no idempotents but `0` and `1`:
`Re ∩ R(1 - e) = 0`. -/
theorem isIdempotentElem_eq_zero_or_one_of_P_105 (h : P_105.left R) {e : R}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  by_contra hne
  push Not at hne
  have h1 : Submodule.span R {e} ≠ ⊥ := by simpa using hne.1
  have h2 : Submodule.span R {1 - e} ≠ ⊥ := by
    simpa [sub_eq_zero] using fun h => hne.2 h.symm
  refine h.2 _ _ h1 h2 (le_bot_iff.mp fun y hy => ?_)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy.1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hy.2
  have : a • e = a • e * e := by rw [smul_eq_mul, mul_assoc, he.eq]
  rw [Submodule.mem_bot, this, ← hb, smul_eq_mul, mul_assoc, sub_mul, one_mul, he.eq, sub_self,
    mul_zero]

end Transport

end VamosUniform

end DartLean
