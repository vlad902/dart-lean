module

public import DartLean.Slop.Injectivity.InjectivityRules

@[expose] public section

universe u

namespace DartLean

/-! # Shared engine for the `¬ ?-ring` rules (T_100498–T_100503)

Throughout, `A` is commutative and `P` is a prime ideal contained in every prime ideal whose
ideals form a chain (the "uniserial least prime" clause of `P_175`).

* `QRing.eq_of_ann_le` / `QRing.exists_maximal_ann_le` — lemma **(L1)**: for
  `p ∈ P` the ideals containing `ann p` form a chain, so for `p ≠ 0` there is exactly one maximal
  ideal `M₀` above `ann p`, and it is the same `M₀` for every nonzero `p ∈ P`.
* `QRing.exists_regular_mem_maximal` — if moreover `P ≠ 0` and `A` is not local, a maximal
  ideal contains a non-zero-divisor (any element of another maximal ideal outside `M₀`).
* `QRing.not_wellFoundedGT_principal` — with `A` arithmetical as well, ACC on principal ideals
  fails: for `a ∈ M₀ ∖ P` one has `a P = P`, giving a strictly ascending chain `p₀ A ⊊ p₁ A ⊊ ⋯`
  with `pₖ = a pₖ₊₁`.
* `QRing.false_of_ann_pow_stable` — with `A` arithmetical, the chains `ann t ⊆ ann t² ⊆ ⋯`
  cannot all stabilize: otherwise every `t ∉ P` acts injectively on `P = tⁿ P`, so `ann p ⊆ P`
  for `0 ≠ p ∈ P`, and then two distinct maximal ideals both contain `ann p`.

The argument for (L1) is the one inside `InjectivityRules.not_P_95_left_of_least_prime`, stated
here in reusable form. -/

namespace QRing

variable {A : Type u} [CommRing A] {P : Ideal A}

section Chain

variable (hch : ∀ I J : Ideal A, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I)

include hch in
/-- For `p ∈ P`, the ideals containing `ann p` form a chain. -/
theorem ann_chain {p : A} (hp : p ∈ P) {I J : Ideal A} (hI : ∀ r, r * p = 0 → r ∈ I)
    (hJ : ∀ r, r * p = 0 → r ∈ J) : I ≤ J ∨ J ≤ I := by
  have hle : ∀ D : Ideal A, Ideal.span {p} * D ≤ P := fun D =>
    le_trans Ideal.mul_le_left ((Ideal.span_singleton_le_iff_mem P).mpr hp)
  have key : ∀ {I J : Ideal A}, (∀ r, r * p = 0 → r ∈ J) →
      Ideal.span {p} * I ≤ Ideal.span {p} * J → I ≤ J := by
    intro I J hJ hsub i hi
    obtain ⟨j, hj, hji⟩ := Ideal.mem_span_singleton_mul.mp
      (hsub (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self p) hi))
    have : i - j ∈ J := hJ _ (by linear_combination -hji)
    simpa using J.add_mem this hj
  rcases hch _ _ (hle I) (hle J) with h | h
  · exact Or.inl (key hJ h)
  · exact Or.inr (key hI h)

include hch in
/-- For `p ∈ P`, at most one maximal ideal contains `ann p`. -/
theorem eq_of_ann_le {p : A} (hp : p ∈ P) {M N : Ideal A} (hM : M.IsMaximal) (hN : N.IsMaximal)
    (hMp : ∀ r, r * p = 0 → r ∈ M) (hNp : ∀ r, r * p = 0 → r ∈ N) : M = N := by
  rcases ann_chain hch hp hMp hNp with h | h
  · exact hM.eq_of_le hN.ne_top h
  · exact (hN.eq_of_le hM.ne_top h).symm

/-- `ann p` is a proper ideal for `p ≠ 0`, so some maximal ideal contains it. -/
theorem exists_maximal_ann {p : A} (hp0 : p ≠ 0) :
    ∃ M : Ideal A, M.IsMaximal ∧ ∀ r, r * p = 0 → r ∈ M := by
  let ann : Ideal A :=
    { carrier := {r | r * p = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [add_mul, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at *; rw [mul_assoc, hx, mul_zero] }
  have hne : ann ≠ ⊤ := fun h => hp0 (by
    have : (1 : A) ∈ ann := h ▸ Submodule.mem_top
    simpa [ann] using this)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal ann hne
  exact ⟨M, hM, fun r hr => hle hr⟩

include hch in
/-- **(L1)**: one maximal ideal `M₀` contains `ann p` for every nonzero `p ∈ P`. -/
theorem exists_maximal_ann_le (hP0 : P ≠ ⊥) :
    ∃ M₀ : Ideal A, M₀.IsMaximal ∧ ∀ p ∈ P, p ≠ 0 → ∀ r : A, r * p = 0 → r ∈ M₀ := by
  obtain ⟨p₀, hp₀P, hp₀⟩ := Submodule.ne_bot_iff _ |>.mp hP0
  obtain ⟨M₀, hM₀, hM₀le⟩ := exists_maximal_ann hp₀
  refine ⟨M₀, hM₀, fun p hp hp0 r hr => ?_⟩
  rcases hch _ _ ((Ideal.span_singleton_le_iff_mem P).mpr hp₀P)
    ((Ideal.span_singleton_le_iff_mem P).mpr hp) with h | h
  · -- `p₀ = c p`
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self p₀))
    exact hM₀le r (by rw [← hc]; linear_combination c * hr)
  · -- `p = c p₀`, so `ann p₀ ⊆ ann p`
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self p))
    obtain ⟨N, hN, hNle⟩ := exists_maximal_ann hp0
    have hNp₀ : ∀ s, s * p₀ = 0 → s ∈ N := fun s hs => hNle s (by
      rw [← hc]; linear_combination c * hs)
    rw [eq_of_ann_le hch hp₀P hN hM₀ hNp₀ hM₀le] at hNle
    exact hNle r hr

end Chain

section NonLocal

variable (hP : P.IsPrime) (hmin : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q)
  (hch : ∀ I J : Ideal A, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I)

/-- A non-local ring has a maximal ideal other than any given one. -/
theorem exists_maximal_ne (hnl : ¬ IsLocalRing A) {M : Ideal A} (hM : M.IsMaximal) :
    ∃ N : Ideal A, N.IsMaximal ∧ N ≠ M := by
  by_contra hcon
  push Not at hcon
  exact hnl (IsLocalRing.of_unique_max_ideal ⟨M, hM, fun N hN => hcon N hN⟩)

include hmin in
/-- In a non-local ring, a prime contained in every prime is not maximal. -/
theorem not_isMaximal (hnl : ¬ IsLocalRing A) : ¬ P.IsMaximal := fun hPm => by
  obtain ⟨N, hN, hNP⟩ := exists_maximal_ne hnl hPm
  exact hNP (hPm.eq_of_le hN.ne_top (hmin N hN.isPrime)).symm

include hP hmin hch in
/-- **A maximal ideal contains a non-zero-divisor** (`P ≠ 0`, `A` not local). -/
theorem exists_regular_mem_maximal (hP0 : P ≠ ⊥) (hnl : ¬ IsLocalRing A) :
    ∃ N : Ideal A, N.IsMaximal ∧ ∃ x ∈ N, ∀ y, x * y = 0 → y = 0 := by
  obtain ⟨M₀, hM₀, hann⟩ := exists_maximal_ann_le hch hP0
  obtain ⟨N, hN, hNM⟩ := exists_maximal_ne hnl hM₀
  obtain ⟨x, hxN, hxM⟩ : ∃ x ∈ N, x ∉ M₀ := by
    by_contra hcon
    push Not at hcon
    exact hNM (hN.eq_of_le hM₀.ne_top hcon)
  have hxP : x ∉ P := fun h => hxM (hmin M₀ hM₀.isPrime h)
  refine ⟨N, hN, x, hxN, fun y hy => ?_⟩
  have hyP : y ∈ P :=
    (hP.mem_or_mem (show x * y ∈ P by rw [hy]; exact P.zero_mem)).resolve_left hxP
  by_contra hy0
  exact hxM (hann y hyP hy0 x hy)

include hmin in
/-- Some element of `M₀` lies outside `P` (`A` not local). -/
theorem exists_mem_not_mem (hnl : ¬ IsLocalRing A) {M : Ideal A} (hM : M.IsMaximal) :
    ∃ a ∈ M, a ∉ P := by
  by_contra hcon
  push Not at hcon
  exact not_isMaximal hmin hnl
    (by rwa [le_antisymm hcon (hmin M hM.isPrime)] at hM)

variable (harith : ArithCriterion A)

include harith hP hmin hch in
/-- **ACC on principal ideals fails** for a commutative arithmetical non-local ring with a
nonzero uniserial prime below every prime (the T_100499 engine). -/
theorem not_wellFoundedGT_principal (hP0 : P ≠ ⊥) (hnl : ¬ IsLocalRing A) :
    ¬ WellFoundedGT {I : Ideal A // I.IsPrincipal} := by
  intro hwf
  obtain ⟨M₀, hM₀, hann⟩ := exists_maximal_ann_le hch hP0
  obtain ⟨a, haM, haP⟩ := exists_mem_not_mem hmin hnl hM₀
  obtain ⟨p₀, hp₀P, hp₀⟩ := Submodule.ne_bot_iff _ |>.mp hP0
  have step : ∀ p : P, ∃ q : P, (p : A) = a * q := fun p => by
    obtain ⟨q, hq, e⟩ := InjectivityRules.exists_eq_mul_of_not_mem harith hP hmin haP p.property
    exact ⟨⟨q, hq⟩, e⟩
  choose g hg using step
  let y : ℕ → P := fun n => g^[n] ⟨p₀, hp₀P⟩
  have hy : ∀ n, (y n : A) = a * y (n + 1) := fun n => by
    simp only [y, Function.iterate_succ_apply']
    exact hg _
  have hy0 : ∀ n, (y n : A) ≠ 0 := by
    intro n
    induction n with
    | zero => exact hp₀
    | succ n ih => exact fun h => ih (by rw [hy n, h, mul_zero])
  let f : ℕ → {I : Ideal A // I.IsPrincipal} := fun n => ⟨Ideal.span {(y n : A)}, ⟨_, rfl⟩⟩
  have hlt : ∀ n, f n < f (n + 1) := by
    intro n
    change Ideal.span {(y n : A)} < Ideal.span {(y (n + 1) : A)}
    refine lt_of_le_not_ge ?_ fun hle => ?_
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨a, by rw [hy n, mul_comm]⟩
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
        (hle (Ideal.mem_span_singleton_self (y (n + 1) : A)))
      have h1 : (1 - c * a) * y (n + 1) = 0 := by
        linear_combination (-1 : A) * hc + c * hy n
      have : (1 : A) ∈ M₀ := by
        have := hann _ (y (n + 1)).property (hy0 (n + 1)) _ h1
        simpa using M₀.add_mem this (M₀.mul_mem_left c haM)
      exact hM₀.ne_top ((Ideal.eq_top_iff_one _).mpr this)
  obtain ⟨n, hn⟩ := hwf.not_rel_apply_succ f
  exact hn (hlt n)

include harith hP hmin hch in
/-- **The chains `ann t ⊆ ann t² ⊆ ⋯` cannot all stabilize** in a commutative arithmetical
non-local ring with a nonzero uniserial prime below every prime (the T_100503 engine). -/
theorem false_of_ann_pow_stable (hP0 : P ≠ ⊥) (hnl : ¬ IsLocalRing A)
    (hacc : ∀ t : A, ∃ n : ℕ, ∀ r : A, r * t ^ (n + 1) = 0 → r * t ^ n = 0) : False := by
  -- every `t ∉ P` acts injectively on `P`
  have hinj : ∀ t ∉ P, ∀ x ∈ P, t * x = 0 → x = 0 := by
    intro t ht x hx htx
    obtain ⟨n, hn⟩ := hacc t
    have htn : t ^ n ∉ P := fun h => ht (hP.mem_of_pow_mem n h)
    obtain ⟨q, -, rfl⟩ := InjectivityRules.exists_eq_mul_of_not_mem harith hP hmin htn hx
    rw [mul_comm]
    exact hn q (by linear_combination htx)
  obtain ⟨p₀, hp₀P, hp₀⟩ := Submodule.ne_bot_iff _ |>.mp hP0
  have hannP : ∀ r, r * p₀ = 0 → r ∈ P := fun r hr => by
    by_contra hrP
    exact hp₀ (hinj r hrP p₀ hp₀P hr)
  obtain ⟨M, hM, -⟩ := exists_maximal_ann hp₀
  obtain ⟨N, hN, hNM⟩ := exists_maximal_ne hnl hM
  exact hNM (eq_of_ann_le hch hp₀P hN hM (fun r hr => hmin N hN.isPrime (hannP r hr))
    (fun r hr => hmin M hM.isPrime (hannP r hr)))

end NonLocal

end QRing

end DartLean
