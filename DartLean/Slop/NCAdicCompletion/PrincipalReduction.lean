module

public import DartLean.Slop.NCAdicCompletion.Comparison
public import DartLean.Slop.Completion.PIRGradedPrime
public import DartLean.Slop.Divisibility.PIRJohnson
public import DartLean.Slop.Divisibility.PIRSemiprimeSplit

/-! # The `I`-adic completion of a left principal ideal ring is a left principal ideal ring

Let `R` be a left principal ideal ring and `I ≠ R` a two-sided ideal.  Then the (noncommutative)
`I`-adic completion `R̂_I` is again a left principal ideal ring
(`NCAdicCompletion.isPrincipalIdealRing_of_isPrincipalIdealRing`).

The proof reduces to the prime case
`DartLean.PIRGradedPrime.isPrincipalIdealRing_completion_of_prime` (a prime `P = R a` with `a`
left regular), using the structure theory of left principal ideal rings of A. V. Jategaonkar,
*Left Principal Ideal Rings*, Lecture Notes in Mathematics 123, Springer (1970), §II.4 (4.4–4.10),
formalized in `DartLean.PIRJohnson` and `DartLean.PIRSemiprimeSplit`.

* **Prime ideals** (`isPrincipalIdealRing_of_prime`).  Let `P` be a proper two-sided ideal with
  `R ⧸ P` prime, and `N` the largest nilpotent ideal.  Write `N = ⋂ Q j` with pairwise comaximal
  primes `Q j` (LNM II.4.9); some `Q := Q j₀` lies in `P`.  With `Q' := ⋂_{j ≠ j₀} Q j`, the
  decomposition `R ⧸ N = Q/N × Q'/N` lifts (LNM II.4.10): `Qˢ ⊔ Q'ˢ = R`, `Qˢ ⊓ Q'ˢ = 0`, whence
  `T := Qˢ` satisfies `T ≤ T Q`, so `T ≤ Pⁿ` for all `n` and `R̂_P ≅ (R ⧸ T)^_{P/T}`.  In `R ⧸ T`
  the ideal `Q/T` is nilpotent and prime, which is the situation of
  `isPrincipalIdealRing_of_prime_of_nilpotent`: either `P` is nilpotent (stable filtration), or
  `P = R c` with `c` not nilpotent and Johnson's third theorem (LNM II.4.6) gives `N ≤ Pⁿ` for all
  `n`, reducing to the prime ring `R ⧸ N` at `P/N = R ā`, `ā ≠ 0` left regular.
* **General `I`** (`isPrincipalIdealRing_of_isPrincipalIdealRing`).  Replace `I` by its radical
  `S` (`Sᵏ ≤ I ≤ S`, `R ⧸ S` semiprime), split `S = ⋂ P i` into pairwise comaximal primes, and
  show that `(⋂ P iᵐ)` is cofinal in `(Sⁿ)` (`exists_iInf_pow_eq_bot`, via LNM II.4.10 in
  `R ⧸ Sⁿ`), so that `R̂_I ≅ R̂_S ≅ Π i, R̂_{P i}`. -/

@[expose] public section

open Ideal

namespace NCAdicCompletion

namespace PrincipalReduction

variable {R : Type*} [Ring R]

/-! ### Prime ideals in element form -/

/-- A prime ideal (element form) containing a product `A B` of ideals, `A` two-sided, contains
`A` or `B`. -/
theorem le_or_le_of_mul_le_of_prime {P : Ideal R}
    (hP : ∀ x y : R, (∀ r, x * r * y ∈ P) → x ∈ P ∨ y ∈ P) (A B : Ideal R) [A.IsTwoSided]
    (h : A * B ≤ P) : A ≤ P ∨ B ≤ P := by
  by_contra hc
  obtain ⟨hA, hB⟩ := not_or.mp hc
  obtain ⟨a, ha, haP⟩ := IsConcreteLE.not_le_iff_exists.mp hA
  obtain ⟨b, hb, hbP⟩ := IsConcreteLE.not_le_iff_exists.mp hB
  rcases hP a b (fun r ↦ h (Submodule.mul_mem_mul (Ideal.mul_mem_right r A ha) hb)) with h' | h'
  · exact haP h'
  · exact hbP h'

/-- A prime ideal (element form) containing a power of a two-sided ideal `T` contains `T`. -/
theorem le_of_pow_le_of_prime {P : Ideal R}
    (hP : ∀ x y : R, (∀ r, x * r * y ∈ P) → x ∈ P ∨ y ∈ P) (T : Ideal R) [T.IsTwoSided] :
    ∀ j, T ^ j ≤ P → T ≤ P
  | 0, h => by
    rw [Submodule.pow_zero, one_eq_top] at h
    exact le_top.trans h
  | j + 1, h => by
    rw [Submodule.pow_succ] at h
    exact (le_or_le_of_mul_le_of_prime hP _ _ h).elim (le_of_pow_le_of_prime hP T j) id

/-- A prime ideal (element form) containing a finite intersection of two-sided ideals contains
one of them. -/
theorem exists_le_of_iInf_le_of_prime {ι : Type*} [Finite ι] {P : Ideal R} (hPtop : P ≠ ⊤)
    (hP : ∀ x y : R, (∀ r, x * r * y ∈ P) → x ∈ P ∨ y ∈ P) (Q : ι → Ideal R)
    [∀ i, (Q i).IsTwoSided] (h : (⨅ i, Q i) ≤ P) : ∃ i, Q i ≤ P := by
  classical
  have := Fintype.ofFinite ι
  by_contra hc
  have hc' : ∀ i, ¬ Q i ≤ P := not_exists.mp hc
  have key : ∀ s : Finset ι, ∃ x, x ∉ P ∧ ∀ i ∈ s, x ∈ Q i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, fun h1 ↦ hPtop ((Ideal.eq_top_iff_one P).mpr h1), by simp⟩
    | insert a s has ih =>
      obtain ⟨x, hxP, hx⟩ := ih
      obtain ⟨y, hy, hyP⟩ := IsConcreteLE.not_le_iff_exists.mp (hc' a)
      obtain ⟨r, hr⟩ : ∃ r, y * r * x ∉ P := by
        by_contra hr
        exact (hP y x fun r ↦ not_not.mp (not_exists.mp hr r)).elim hyP hxP
      refine ⟨y * r * x, hr, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Ideal.mul_mem_right x _ (Ideal.mul_mem_right r _ hy)
      · exact Ideal.mul_mem_left _ _ (hx i hi)
  obtain ⟨x, hxP, hx⟩ := key Finset.univ
  exact hxP (h ((Submodule.mem_iInf _).mpr fun i ↦ hx i (Finset.mem_univ i)))

/-- Primeness (element form) passes to `P ⧸ T` for `T ≤ P`. -/
theorem prime_map_mk {T P : Ideal R} [T.IsTwoSided] (hTP : T ≤ P)
    (hP : ∀ x y : R, (∀ r, x * r * y ∈ P) → x ∈ P ∨ y ∈ P) :
    ∀ x y : R ⧸ T, (∀ r, x * r * y ∈ P.map (Ideal.Quotient.mk T)) →
      x ∈ P.map (Ideal.Quotient.mk T) ∨ y ∈ P.map (Ideal.Quotient.mk T) := by
  intro x y h
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [Ideal.mem_quotient_iff_mem hTP]
  exact hP x y fun r ↦ (Ideal.mem_quotient_iff_mem hTP).mp
    (by simpa only [map_mul] using h (Ideal.Quotient.mk T r))

theorem map_mk_ne_top {T P : Ideal R} [T.IsTwoSided] (hTP : T ≤ P) (hPtop : P ≠ ⊤) :
    P.map (Ideal.Quotient.mk T) ≠ ⊤ := by
  intro h
  apply hPtop
  rw [Ideal.eq_top_iff_one, ← Ideal.mem_quotient_iff_mem hTP, map_one, h]
  exact Submodule.mem_top

/-! ### Lifting a finite decomposition modulo a nilpotent ideal -/

/-- **Finite form of LNM II.4.10**: in a left principal ideal ring, if `N` is nilpotent and
`N = ⋂ P i` for finitely many pairwise comaximal two-sided `P i ⊇ N`, then `⋂ P iˢ = 0` for some
`s`. -/
theorem exists_iInf_pow_eq_bot [IsPrincipalIdealRing R] (N : Ideal R) [N.IsTwoSided] {t : ℕ}
    (ht : N ^ t = ⊥) {ι : Type*} [Finite ι] (P : ι → Ideal R) [∀ i, (P i).IsTwoSided]
    (hNP : ∀ i, N ≤ P i) (hcom : ∀ i j, i ≠ j → P i ⊔ P j = ⊤) (hinf : (⨅ i, P i) ≤ N) :
    ∃ s, (⨅ i, P i ^ s) = ⊥ := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ i, ∃ s, ∀ k, s ≤ k → (P i ^ k ⊔ (⨅ j ∈ Finset.univ.erase i, P j) ^ k = ⊤ ∧
      P i ^ k ⊓ (⨅ j ∈ Finset.univ.erase i, P j) ^ k = ⊥) := by
    intro i
    have hsup : P i ⊔ ⨅ j ∈ Finset.univ.erase i, P j = ⊤ :=
      Ideal.sup_iInf_eq_top fun j hj ↦ hcom i j (Ne.symm (Finset.ne_of_mem_erase hj))
    have hinf' : P i ⊓ (⨅ j ∈ Finset.univ.erase i, P j) ≤ N := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
      refine hinf ((Submodule.mem_iInf _).mpr fun j ↦ ?_)
      by_cases hij : j = i
      · exact hij ▸ hx1
      · exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx2 j)
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
    obtain ⟨h1, s, hs⟩ := DartLean.PIRJohnson.lift_decomposition N ht (P i)
      (⨅ j ∈ Finset.univ.erase i, P j) hsup hinf' (hNP i) (le_iInf₂ fun j _ ↦ hNP j)
    exact ⟨s, fun k hk ↦ ⟨h1 k k, hs k hk⟩⟩
  choose s hs using key
  obtain ⟨s', hs'0, hs'⟩ : ∃ s', s' ≠ 0 ∧ ∀ i, s i ≤ s' :=
    ⟨(∑ i, s i) + 1, Nat.succ_ne_zero _, fun i ↦
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (s j)) (Finset.mem_univ i)).trans
        (Nat.le_succ _)⟩
  have hdec : ∀ i, ∃ e ∈ P i ^ s', ∃ f ∈ (⨅ j ∈ Finset.univ.erase i, P j) ^ s', e + f = 1 :=
    fun i ↦ Submodule.mem_sup.mp ((hs i s' (hs' i)).1 ▸ Submodule.mem_top)
  choose e he f hf hef using hdec
  refine ⟨s', eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hxi : ∀ i, x ∈ P i ^ s' := fun i ↦ (Submodule.mem_iInf _).mp hx i
  have hxe : ∀ i, x * e i = x := by
    intro i
    have h0 : x * f i = 0 := by
      have hmem : x * f i ∈ P i ^ s' ⊓ (⨅ j ∈ Finset.univ.erase i, P j) ^ s' :=
        Submodule.mem_inf.mpr ⟨Ideal.mul_mem_right _ _ (hxi i), Ideal.mul_mem_left _ _ (hf i)⟩
      rwa [(hs i s' (hs' i)).2, Submodule.mem_bot] at hmem
    calc x * e i = x * (e i + f i) - x * f i := by rw [mul_add, add_sub_cancel_right]
      _ = x := by rw [hef, mul_one, h0, sub_zero]
  have hlist : ∀ l : List ι, x * (l.map e).prod = x := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => rw [List.map_cons, List.prod_cons, ← mul_assoc, hxe a, ih]
  have hmemP : ∀ i, ∀ l : List ι, i ∈ l → (l.map e).prod ∈ P i := by
    intro i l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hi
      rw [List.map_cons, List.prod_cons]
      by_cases hai : a = i
      · subst hai
        exact Ideal.mul_mem_right _ _ (Ideal.pow_le_self hs'0 (he a))
      · exact Ideal.mul_mem_left _ _ (ih ((List.mem_cons.mp hi).resolve_left (Ne.symm hai)))
  set y := ((Finset.univ : Finset ι).toList.map e).prod with hy
  have hyN : y ∈ N := hinf ((Submodule.mem_iInf _).mpr fun i ↦
    hmemP i _ (Finset.mem_toList.mpr (Finset.mem_univ i)))
  have hpow : ∀ m, x * y ^ m = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, hy, hlist]
  have hyt : y ^ t = 0 := by
    have := Ideal.pow_mem_pow hyN t
    rwa [ht, Submodule.mem_bot] at this
  rw [Submodule.mem_bot, ← hpow t, hyt, mul_zero]

/-! ### Prime ideals -/

/-- **Prime case modulo a nilpotent prime.**  Let `R` be a left PIR with a nilpotent two-sided
ideal `N` such that `R ⧸ N` is prime.  Then the completion at any proper two-sided `P` with
`R ⧸ P` prime is a left PIR. -/
theorem isPrincipalIdealRing_of_prime_of_nilpotent [IsPrincipalIdealRing R]
    (N : Ideal R) [N.IsTwoSided] {t : ℕ} (ht : N ^ t = ⊥)
    (hN : ∀ x y : R, (∀ r, x * r * y ∈ N) → x ∈ N ∨ y ∈ N)
    (P : Ideal R) [P.IsTwoSided] (hPtop : P ≠ ⊤)
    (hP : ∀ x y : R, (∀ r, x * r * y ∈ P) → x ∈ P ∨ y ∈ P) :
    IsPrincipalIdealRing (NCAdicCompletion P R) := by
  have hNP : N ≤ P := le_of_pow_le_of_prime hP N t (by rw [ht]; exact bot_le)
  by_cases hnil : ∃ m, P ^ m = ⊥
  · obtain ⟨m, hm⟩ := hnil
    have hstab : ∀ n, m ≤ n → P ^ n = P ^ m := fun n hn ↦ by
      rw [hm]
      exact le_bot_iff.mp (hm ▸ Ideal.pow_le_pow_right hn)
    let e := equivQuotientOfPowStable P m hstab
    have := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (P ^ m • ⊤ : Ideal R))
      Ideal.Quotient.mk_surjective
    exact IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
  obtain ⟨c, hc⟩ : ∃ c, P = span {c} := (IsPrincipalIdealRing.principal P).principal
  have hcnil : ∀ n, ¬ IsNilpotent (c ^ n) := by
    rintro n ⟨m, hm⟩
    refine hnil ⟨n * m, ?_⟩
    rw [DartLean.PIRGradedPrime.pow_eq_span hc, pow_mul, hm]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  have hNPn : ∀ n, N ≤ P ^ n := by
    intro n
    have : (span {c ^ n}).IsTwoSided := by
      rw [← DartLean.PIRGradedPrime.pow_eq_span hc]
      infer_instance
    rw [DartLean.PIRGradedPrime.pow_eq_span hc]
    exact (DartLean.PIRJohnson.johnson_third N hN ⟨t, ht⟩ (c ^ n) (hcnil n)).1
  let e := equivQuotientOfLePow P N hNPn
  have : IsPrincipalIdealRing (R ⧸ N) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk N) Ideal.Quotient.mk_surjective
  set a := Ideal.Quotient.mk N c with ha
  have hPa : P.map (Ideal.Quotient.mk N) = span {a} := by
    rw [hc, Ideal.map_span, Set.image_singleton]
  have ha0 : a ≠ 0 := by
    intro h0
    refine hnil ⟨t, le_bot_iff.mp ?_⟩
    rw [← ht]
    refine Ideal.pow_right_mono ?_ t
    rw [hc, Ideal.span_singleton_le_iff_mem]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hprimeB : ∀ x y : R ⧸ N, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0 := by
    intro x y h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [Ideal.Quotient.eq_zero_iff_mem]
    exact hN x y fun r ↦ Ideal.Quotient.eq_zero_iff_mem.mp
      (by simpa only [map_mul] using h (Ideal.Quotient.mk N r))
  have : (span {a}).IsTwoSided := hPa ▸ inferInstance
  have hreg : ∀ n (x : R ⧸ N), x * a ^ n = 0 → x = 0 :=
    DartLean.PIRJohnson.mul_pow_eq_zero_of_prime hprimeB a ha0
  have := DartLean.PIRGradedPrime.isPrincipalIdealRing_completion_of_prime _ a hPa
    (map_mk_ne_top hNP hPtop) hreg (prime_map_mk hNP hP)
  exact IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective

/-- **The completion of a left PIR at a prime ideal** (`R ⧸ P` prime, `P ≠ R`) is a left PIR. -/
theorem isPrincipalIdealRing_of_prime [IsPrincipalIdealRing R] (P : Ideal R) [P.IsTwoSided]
    (hPtop : P ≠ ⊤) (hP : ∀ x y : R, (∀ r, x * r * y ∈ P) → x ∈ P ∨ y ∈ P) :
    IsPrincipalIdealRing (NCAdicCompletion P R) := by
  classical
  obtain ⟨N, hN2, ⟨t, ht⟩, -, hsemi⟩ := DartLean.PIRJohnson.exists_largest_nilpotent (R := R)
  have := hN2
  have hNP : N ≤ P := le_of_pow_le_of_prime hP N t (by rw [ht]; exact bot_le)
  obtain ⟨k, Q, hQ2, hNQ, -, hQprime, hQcom, hQinf⟩ :=
    DartLean.PIRSemiprimeSplit.exists_prime_split N (ne_top_of_le_ne_top hPtop hNP) hsemi
  have := hQ2
  obtain ⟨j₀, hj₀⟩ := exists_le_of_iInf_le_of_prime hPtop hP Q (hQinf.le.trans hNP)
  have hsup : Q j₀ ⊔ ⨅ j ∈ Finset.univ.erase j₀, Q j = ⊤ :=
    Ideal.sup_iInf_eq_top fun j hj ↦ hQcom j₀ j (Ne.symm (Finset.ne_of_mem_erase hj))
  have hinf : Q j₀ ⊓ (⨅ j ∈ Finset.univ.erase j₀, Q j) ≤ N := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
    rw [← hQinf]
    refine (Submodule.mem_iInf _).mpr fun j ↦ ?_
    by_cases hij : j = j₀
    · exact hij ▸ hx1
    · exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx2 j)
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
  obtain ⟨hsup', s, hs⟩ := DartLean.PIRJohnson.lift_decomposition N ht (Q j₀)
    (⨅ j ∈ Finset.univ.erase j₀, Q j) hsup hinf (hNQ j₀) (le_iInf₂ fun j _ ↦ hNQ j)
  set T := Q j₀ ^ (s + 1) with hTdef
  have hTQ : T ≤ Q j₀ := Ideal.pow_le_self (Nat.succ_ne_zero s)
  have hT : T ≤ T * Q j₀ := by
    intro x hx
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
      ((hsup' (s + 1) (s + 1)).symm ▸ Submodule.mem_top : (1 : R) ∈ _)
    have hxv : x * v = 0 := by
      have hmem : x * v ∈ Q j₀ ^ (s + 1) ⊓ (⨅ j ∈ Finset.univ.erase j₀, Q j) ^ (s + 1) :=
        Submodule.mem_inf.mpr ⟨Ideal.mul_mem_right _ _ hx, Ideal.mul_mem_left _ _ hv⟩
      rwa [hs (s + 1) (Nat.le_succ s), Submodule.mem_bot] at hmem
    have hxu : x = x * u :=
      calc x = x * (u + v) := by rw [huv, mul_one]
        _ = x * u := by rw [mul_add, hxv, add_zero]
    rw [hxu]
    exact Submodule.mul_mem_mul hx (hTQ hu)
  have hTm : ∀ m, T ≤ Q j₀ ^ (s + 1 + m) := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [← add_assoc, Submodule.pow_succ]
      exact hT.trans (Ideal.mul_mono_left ih)
  have hTP : ∀ n, T ≤ P ^ n := fun n ↦ (hTm n).trans
    ((Ideal.pow_le_pow_right (Nat.le_add_left n (s + 1))).trans (Ideal.pow_right_mono hj₀ n))
  let e := equivQuotientOfLePow P T hTP
  have : IsPrincipalIdealRing (R ⧸ T) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk T) Ideal.Quotient.mk_surjective
  have hnil : (Q j₀).map (Ideal.Quotient.mk T) ^ (s + 1) = ⊥ := by
    rw [← map_pow_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.map_quotient_self]
  have := isPrincipalIdealRing_of_prime_of_nilpotent ((Q j₀).map (Ideal.Quotient.mk T)) hnil
    (prime_map_mk hTQ (hQprime j₀)) (P.map (Ideal.Quotient.mk T))
    (map_mk_ne_top (hTQ.trans hj₀) hPtop) (prime_map_mk (hTQ.trans hj₀) hP)
  exact IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective

end PrincipalReduction

open PrincipalReduction

/-- **The `I`-adic completion of a left principal ideal ring is a left principal ideal ring**
(`I ≠ R` two-sided).  Reduction to the prime case via the radical of `I`, the splitting of a
semiprime left PIR into prime factors (A. V. Jategaonkar, *Left Principal Ideal Rings*, LNM 123,
Springer 1970, II.4.9) and the lifting of decompositions modulo nilpotent ideals (ibid. II.4.10). -/
theorem isPrincipalIdealRing_of_isPrincipalIdealRing {R : Type*} [Ring R] [IsPrincipalIdealRing R]
    (I : Ideal R) [I.IsTwoSided] (hI : I ≠ ⊤) : IsPrincipalIdealRing (NCAdicCompletion I R) := by
  obtain ⟨S, hS2, hIS, ⟨k, hk⟩, -, hsemi⟩ := DartLean.PIRJohnson.exists_radical_rel I
  have := hS2
  have hStop : S ≠ ⊤ := by
    rintro rfl
    exact hI (eq_top_iff.mpr ((Ideal.top_pow R k).symm.le.trans hk))
  obtain ⟨K, P, hP2, hSP, hPtop, hPprime, hPcom, hPinf⟩ :=
    DartLean.PIRSemiprimeSplit.exists_prime_split S hStop hsemi
  have := hP2
  have hcof : ∀ n, ∃ m, (⨅ i, P i ^ m) ≤ S ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by rw [Submodule.pow_zero, one_eq_top]; exact le_top⟩
    have hSnS : S ^ n ≤ S := Ideal.pow_le_self hn.ne'
    have : IsPrincipalIdealRing (R ⧸ S ^ n) :=
      IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (S ^ n)) Ideal.Quotient.mk_surjective
    have hmem : ∀ i r, Ideal.Quotient.mk (S ^ n) r ∈ (P i).map (Ideal.Quotient.mk (S ^ n)) ↔
        r ∈ P i := fun i r ↦ Ideal.mem_quotient_iff_mem (hSnS.trans (hSP i))
    have hnil : S.map (Ideal.Quotient.mk (S ^ n)) ^ n = ⊥ := by
      rw [← map_pow_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.map_quotient_self]
    obtain ⟨m, hm⟩ := exists_iInf_pow_eq_bot (S.map (Ideal.Quotient.mk (S ^ n))) hnil
      (fun i ↦ (P i).map (Ideal.Quotient.mk (S ^ n))) (fun i ↦ Ideal.map_mono (hSP i))
      (fun i j hij ↦ by rw [← Ideal.map_sup, hPcom i j hij, Ideal.map_top]) (by
        intro z hz
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
        have hr : r ∈ ⨅ i, P i :=
          (Submodule.mem_iInf _).mpr fun i ↦ (hmem i r).mp ((Submodule.mem_iInf _).mp hz i)
        rw [hPinf] at hr
        exact Ideal.mem_map_of_mem _ hr)
    refine ⟨m, fun r hr ↦ ?_⟩
    have hz : Ideal.Quotient.mk (S ^ n) r ∈ ⨅ i, ((P i).map (Ideal.Quotient.mk (S ^ n))) ^ m := by
      refine (Submodule.mem_iInf _).mpr fun i ↦ ?_
      rw [← map_pow_of_surjective _ _ Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ ((Submodule.mem_iInf _).mp hr i)
    rw [hm, Submodule.mem_bot] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  let e := (equivOfLeOfPowLe I S hIS k hk).symm.trans (piEquivOfCofinal P S hPcom hSP hcof)
  have : ∀ i, IsPrincipalIdealRing (NCAdicCompletion (P i) R) := fun i ↦
    isPrincipalIdealRing_of_prime (P i) (hPtop i) (hPprime i)
  exact IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective

end NCAdicCompletion
