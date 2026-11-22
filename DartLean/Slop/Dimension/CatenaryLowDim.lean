module

public import DartLean.Slop.RingProperties.P_131.Def

@[expose] public section

namespace DartLean

open Order

universe u

/-! # Low-dimensional orders are catenary

`IsCatenaryOrder` (`DartLean/Slop/RingProperties/P_131/Def.lean`) is the *pair-local* reading of
DART's `PROP_000131`: between any two comparable elements there is a saturated chain, and any two
saturated chains between the same pair have the same length.

**Krull dimension `≤ 2` already forces both conjuncts**, and `2` is sharp: for `p ≤ q` there are
only three possibilities — `p = q` (only the singleton chain), `p ⋖ q` (only the two-term chain),
or `p < r < q` for some `r`, in which case `dim ≤ 2` forces `p ⋖ r ⋖ q` and every saturated chain
from `p` to `q` has length exactly `2`.  At dimension `3` this breaks: the poset
`p ⋖ a ⋖ b ⋖ q`, `p ⋖ c ⋖ q` has maximal chains from `p` to `q` of lengths `3` and `2`.

This is the single lemma behind DART's stock justifications *"Krull dimension 0/1/2 implies
catenary"*, *"zero dimensional ring is trivially catenary"*, *"1 dimensional domain is clearly
catenary"* — used by `RING_000033, 36, 43, 47, 51, 52, 54, 57, 63, 64, 65, 71, 89, 90, 94, 117,
122, 123, 131, 150, 177`. -/

section Order

variable {α : Type*} [PartialOrder α] {p q : α} {s : LTSeries α}

/-- `Order.krullDim α ≤ n` bounds the length of every `LTSeries` by `n`. -/
theorem LTSeries.length_le_of_krullDim_le {n : ℕ} (h : Order.krullDim α ≤ (n : ℕ∞))
    (s : LTSeries α) : s.length ≤ n := by
  have h1 : (s.length : WithBot ℕ∞) ≤ (n : ℕ∞) := (Order.LTSeries.length_le_krullDim s).trans h
  exact_mod_cast h1

/-- A saturated chain of length `0` forces its endpoints to agree. -/
theorem IsSaturatedChain.eq_of_length_eq_zero (hs : IsSaturatedChain p q s) (h : s.length = 0) :
    p = q := by
  obtain ⟨hh, hl, -⟩ := hs
  rw [← hh, ← hl]
  exact congrArg s (Fin.ext (by simp [Fin.last, h]))

/-- A saturated chain of positive length forces its endpoints to be strictly comparable. -/
theorem IsSaturatedChain.lt_of_length_pos (hs : IsSaturatedChain p q s) (h : 0 < s.length) :
    p < q := by
  obtain ⟨hh, hl, -⟩ := hs
  rw [← hh, ← hl]
  exact s.strictMono (show (0 : Fin (s.length + 1)) < Fin.last s.length by
    simp [Fin.lt_def, Fin.last, h])

/-- A saturated chain of length `1` exhibits its endpoints as a covering pair. -/
theorem IsSaturatedChain.covBy_of_length_eq_one (hs : IsSaturatedChain p q s)
    (h : s.length = 1) : p ⋖ q := by
  obtain ⟨hh, hl, hstep⟩ := hs
  have h0 : (0 : ℕ) < s.length := by omega
  have := hstep ⟨0, h0⟩
  have e1 : (⟨0, h0⟩ : Fin s.length).castSucc = (0 : Fin (s.length + 1)) := rfl
  have e2 : (⟨0, h0⟩ : Fin s.length).succ = Fin.last s.length := Fin.ext (by simp [Fin.last, h])
  rw [e1, e2] at this
  rwa [← hh, ← hl]

/-- A saturated chain of length `≥ 2` produces a strict intermediate element. -/
theorem IsSaturatedChain.exists_lt_lt_of_two_le (hs : IsSaturatedChain p q s)
    (h : 2 ≤ s.length) : ∃ r, p < r ∧ r < q := by
  obtain ⟨hh, hl, -⟩ := hs
  refine ⟨s ⟨1, by omega⟩, ?_, ?_⟩
  · rw [← hh]
    exact s.strictMono (show (0 : Fin (s.length + 1)) < ⟨1, by omega⟩ by simp [Fin.lt_def])
  · rw [← hl]
    exact s.strictMono (show (⟨1, by omega⟩ : Fin (s.length + 1)) < Fin.last s.length by
      simp [Fin.lt_def, Fin.last]; omega)

/-- The two-term chain `p < q`. -/
private def ltSeries₁ (h : p < q) : LTSeries α where
  length := 1
  toFun := ![p, q]
  step := fun i => by fin_cases i; exact h

/-- The three-term chain `p < r < q`. -/
private def ltSeries₂ {r : α} (h₁ : p < r) (h₂ : r < q) : LTSeries α where
  length := 2
  toFun := ![p, r, q]
  step := fun i => by fin_cases i <;> assumption

/-- The four-term chain `p < a < b < q`. -/
private def ltSeries₃ {a b : α} (h₁ : p < a) (h₂ : a < b) (h₃ : b < q) : LTSeries α where
  length := 3
  toFun := ![p, a, b, q]
  step := fun i => by fin_cases i <;> assumption

/-- **An order of Krull dimension `≤ 2` is catenary** (in the pair-local sense of `P_131`).

`2` is sharp — see the module docstring. -/
theorem isCatenaryOrder_of_krullDim_le_two (h : Order.krullDim α ≤ (2 : ℕ∞)) :
    IsCatenaryOrder α := by
  classical
  have hlen : ∀ t : LTSeries α, t.length ≤ 2 := fun t =>
    LTSeries.length_le_of_krullDim_le (n := 2) (by exact_mod_cast h) t
  -- The length of a saturated chain from `p` to `q` is dictated by the pair alone.
  have hlen0 : ∀ (p q : α) (t : LTSeries α), IsSaturatedChain p q t → p = q → t.length = 0 := by
    intro p q t ht hpq
    by_contra hne
    have := ht.lt_of_length_pos (Nat.pos_of_ne_zero hne)
    rw [hpq] at this
    exact lt_irrefl q this
  have hlen1 : ∀ (p q : α) (t : LTSeries α), IsSaturatedChain p q t → p ⋖ q → t.length = 1 := by
    intro p q t ht hc
    have h2 : ¬ (2 ≤ t.length) := by
      intro h2
      obtain ⟨r, hr1, hr2⟩ := ht.exists_lt_lt_of_two_le h2
      exact hc.2 hr1 hr2
    have h0 : t.length ≠ 0 := fun h0 => hc.1.ne (ht.eq_of_length_eq_zero h0)
    omega
  have hlen2 : ∀ (p q : α) (t : LTSeries α), IsSaturatedChain p q t → p ≠ q → ¬ p ⋖ q →
      t.length = 2 := by
    intro p q t ht hne hc
    have h0 : t.length ≠ 0 := fun h0 => hne (ht.eq_of_length_eq_zero h0)
    have h1 : t.length ≠ 1 := fun h1 => hc (ht.covBy_of_length_eq_one h1)
    have := hlen t
    omega
  refine ⟨fun p q hpq => ?_, fun p q t u ht hu => ?_⟩
  · rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact ⟨RelSeries.singleton _ p, rfl, rfl, fun i => i.elim0⟩
    by_cases hcov : p ⋖ q
    · refine ⟨ltSeries₁ hlt, rfl, rfl, fun i => ?_⟩
      fin_cases i
      exact hcov
    · obtain ⟨r, hr1, hr2⟩ := (not_covBy_iff hlt).1 hcov
      have hcov1 : p ⋖ r := by
        refine ⟨hr1, fun z hz1 hz2 => ?_⟩
        exact absurd (hlen (ltSeries₃ hz1 hz2 hr2)) (by simp [ltSeries₃])
      have hcov2 : r ⋖ q := by
        refine ⟨hr2, fun z hz1 hz2 => ?_⟩
        exact absurd (hlen (ltSeries₃ hr1 hz1 hz2)) (by simp [ltSeries₃])
      refine ⟨ltSeries₂ hr1 hr2, rfl, rfl, fun i => ?_⟩
      fin_cases i
      · exact hcov1
      · exact hcov2
  · by_cases hpq : p = q
    · rw [hlen0 p q t ht hpq, hlen0 p q u hu hpq]
    by_cases hc : p ⋖ q
    · rw [hlen1 p q t ht hc, hlen1 p q u hu hc]
    · rw [hlen2 p q t ht hpq hc, hlen2 p q u hu hpq hc]

/-- **An order of Krull dimension `≤ 0` is catenary** — there are no strict inequalities at all,
so the singletons are the only saturated chains. -/
theorem isCatenaryOrder_of_krullDim_le_zero (h : Order.krullDim α ≤ (0 : ℕ∞)) :
    IsCatenaryOrder α :=
  isCatenaryOrder_of_krullDim_le_two (h.trans (by exact_mod_cast (by norm_num : (0:ℕ) ≤ 2)))

/-- An order in which comparable elements are equal has Krull dimension `≤ 0`, hence is
catenary. -/
theorem isCatenaryOrder_of_eq_of_le (h : ∀ p q : α, p ≤ q → p = q) : IsCatenaryOrder α :=
  isCatenaryOrder_of_krullDim_le_zero
    ((Order.krullDim_nonpos_iff_forall_isMax.2 fun x y hxy => (h x y hxy) ▸ le_rfl).trans
      (by exact_mod_cast le_rfl))

/-- **An order of Krull dimension `≤ 1` is catenary.** -/
theorem isCatenaryOrder_of_krullDim_le_one (h : Order.krullDim α ≤ (1 : ℕ∞)) :
    IsCatenaryOrder α :=
  isCatenaryOrder_of_krullDim_le_two (h.trans (by exact_mod_cast (by norm_num : (1:ℕ) ≤ 2)))

end Order

section Ring

variable (R : Type u) [CommRing R]

/-- **A commutative ring of Krull dimension `≤ 2` is catenary** (`PROP_000131`). -/
theorem isCatenaryOrder_of_ringKrullDim_le_two (h : ringKrullDim R ≤ (2 : ℕ∞)) :
    IsCatenaryOrder (PrimeSpectrum R) :=
  isCatenaryOrder_of_krullDim_le_two h

/-- **A commutative ring of Krull dimension `≤ 1` is catenary** (`PROP_000131`). -/
theorem isCatenaryOrder_of_ringKrullDim_le_one (h : ringKrullDim R ≤ (1 : ℕ∞)) :
    IsCatenaryOrder (PrimeSpectrum R) :=
  isCatenaryOrder_of_krullDim_le_one h

/-- A commutative ring of Krull dimension exactly `1` is catenary. -/
theorem isCatenaryOrder_of_ringKrullDim_eq_one (h : ringKrullDim R = 1) :
    IsCatenaryOrder (PrimeSpectrum R) :=
  isCatenaryOrder_of_ringKrullDim_le_one R (le_of_eq (by rw [h]; rfl))

/-- A commutative ring of Krull dimension `0` is catenary. -/
theorem isCatenaryOrder_of_ringKrullDim_eq_zero (h : ringKrullDim R = 0) :
    IsCatenaryOrder (PrimeSpectrum R) :=
  isCatenaryOrder_of_ringKrullDim_le_one R (by rw [h]; exact_mod_cast (by norm_num : (0:ℕ) ≤ 1))

/-- **A commutative ring of Krull dimension `≤ 2` satisfies `PROP_000131`.**  This is the single
lemma behind DART's *"Krull dimension `n` implies catenary"* justifications for `n ≤ 2`. -/
theorem P_131_of_ringKrullDim_le_two (h : ringKrullDim R ≤ (2 : ℕ∞)) : P_131.left R :=
  ⟨⟨⟨mul_comm⟩⟩, isCatenaryOrder_of_ringKrullDim_le_two R h⟩

/-- `PROP_000131` for a ring of Krull dimension `≤ 1`. -/
theorem P_131_of_ringKrullDim_le_one (h : ringKrullDim R ≤ (1 : ℕ∞)) : P_131.left R :=
  P_131_of_ringKrullDim_le_two R (h.trans (by exact_mod_cast (by norm_num : (1:ℕ) ≤ 2)))

/-- `PROP_000131` for a ring of Krull dimension exactly `n ≤ 2` — the form DART's ring data
records (`DIM_000001`). -/
theorem P_131_of_ringKrullDim_eq_zero (h : ringKrullDim R = 0) : P_131.left R :=
  P_131_of_ringKrullDim_le_one R (by rw [h]; exact_mod_cast (by norm_num : (0:ℕ) ≤ 1))

theorem P_131_of_ringKrullDim_eq_one (h : ringKrullDim R = 1) : P_131.left R :=
  P_131_of_ringKrullDim_le_one R (le_of_eq (by rw [h]; rfl))

theorem P_131_of_ringKrullDim_eq_two (h : ringKrullDim R = 2) : P_131.left R :=
  P_131_of_ringKrullDim_le_two R (le_of_eq (by rw [h]; rfl))


/-- **A commutative ring in which every element is a unit or nilpotent is catenary.**  Such a ring
is local with nil maximal ideal, so `Spec R` is a single point: a nonunit lies in every prime
(it is nilpotent, and every prime contains the nilradical), so any two comparable primes agree.

This is DART's *"zero dimensional ring is trivially catenary"* for the rings it presents as
"every nonunit is nilpotent" (`RING_000051`, `RING_000071`). -/
theorem isCatenaryOrder_of_forall_isUnit_or_isNilpotent
    (h : ∀ x : R, IsUnit x ∨ IsNilpotent x) : IsCatenaryOrder (PrimeSpectrum R) := by
  refine isCatenaryOrder_of_eq_of_le fun p q hpq => PrimeSpectrum.ext (le_antisymm hpq ?_)
  intro x hx
  have hnu : ¬ IsUnit x := fun hu => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)
  obtain ⟨n, hn⟩ := (h x).resolve_left hnu
  exact p.isPrime.mem_of_pow_mem n (hn ▸ p.asIdeal.zero_mem)

/-- `PROP_000131` for a commutative ring whose elements are each a unit or nilpotent. -/
theorem P_131_of_forall_isUnit_or_isNilpotent (h : ∀ x : R, IsUnit x ∨ IsNilpotent x) :
    P_131.left R :=
  ⟨⟨⟨mul_comm⟩⟩, isCatenaryOrder_of_forall_isUnit_or_isNilpotent R h⟩

end Ring

end DartLean
