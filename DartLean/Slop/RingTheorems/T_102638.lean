module

public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

universe u

namespace DartLean

/-! # `T_102638` — fully prime ∧ finite classical Krull dimension ⟹ subdirectly irreducible

**Statement.** *"ring is fully prime AND has Krull dimension (classical) 1 `===>` ring is
subdirectly irreducible"* (`T_102638/LOG.yaml`).  The Lean result is stronger: it holds for
`ringClassicalKrullDim R ≤ 1` and indeed for every finite classical Krull dimension
`ringClassicalKrullDim R < ⊤` (`T_102638_of_lt_top`).  `T_102638` is the dimension `1` case.

**`Nontrivial R` is needed.**  The zero ring satisfies `P_17` vacuously and has
`ringClassicalKrullDim R = ⊥ ≤ 1`, but not `P_178` (it has no nonzero two-sided ideal).  DaRT
assumes all rings are nontrivial, so this extra hypothesis is free.

**Proof.**  Let `R` be nontrivial, fully prime (`P_17`) and assume it has no monolith (`¬ P_178`).
1. *Proper ideals are prime.*  Unfolding `P_17` via `prime_quotient_iff` gives
   `IsPrimeIdeal I` for every proper two-sided ideal `I`.
2. *Proper ideals are linearly ordered.*  For proper `I, J`, the intersection `I ⊓ J` is proper,
   hence prime.  For `a ∈ I` and `b ∈ J`, every `a * r * b` lies in both `I` and `J`, so
   `a ∈ I ⊓ J` or `b ∈ I ⊓ J`.  Thus if `I ⊄ J`, every `b ∈ J` lies in `I`, i.e. `J ≤ I`.
3. *No monolith produces arbitrary descending chains.*  `¬ P_178` gives a nonzero proper ideal
   `I₀` (else `⊤` is a monolith).  For any nonzero `I`, failure of `I` being a monolith gives a
   nonzero `J` with `¬ I ≤ J`; comparability yields `J < I`.  By induction there are chains of
   prime two-sided ideals of every finite length.  Hence `ringClassicalKrullDim R = ⊤`, so any
   finite classical Krull dimension forces `P_178`.

No published source is known; the argument is elementary and this project's own. -/

section Aux

variable {R : Type u} [Ring R]

/-- Unfold `P_17` to the elementwise `IsPrimeIdeal` condition on proper two-sided ideals. -/
theorem isPrimeIdeal_of_P_17 (h17 : P_17 R) {I : TwoSidedIdeal R} (hI : I ≠ ⊤) :
    IsPrimeIdeal I :=
  ⟨hI, (prime_quotient_iff I).mp (h17 I hI)⟩

/-- In a fully prime ring, a proper two-sided ideal is comparable with any two-sided ideal. -/
theorem twoSidedIdeal_le_or_ge_of_P_17 (h17 : P_17 R) {I J : TwoSidedIdeal R}
    (hI : I ≠ ⊤) : I ≤ J ∨ J ≤ I := by
  have hKne : I ⊓ J ≠ ⊤ := by
    intro hK
    exact hI (top_unique (hK ▸ (inf_le_left : I ⊓ J ≤ I)))
  have hKprime : IsPrimeIdeal (I ⊓ J) := isPrimeIdeal_of_P_17 h17 hKne
  by_cases hIJ : I ≤ J
  · exact Or.inl hIJ
  · refine Or.inr fun b hb => ?_
    obtain ⟨a, haI, haJ⟩ := not_le_iff_exists_mem_notMem.mp hIJ
    have haK : a ∉ I ⊓ J := fun h => haJ ((TwoSidedIdeal.mem_inf _).mp h).2
    have hmem : ∀ r : R, a * r * b ∈ I ⊓ J := fun r =>
      (TwoSidedIdeal.mem_inf _).mpr
        ⟨I.mul_mem_right (a * r) b (I.mul_mem_right a r haI),
          by rw [mul_assoc]; exact J.mul_mem_left a (r * b) (J.mul_mem_left r b hb)⟩
    rcases hKprime.2 a b hmem with ha | hbK
    · exact absurd ha haK
    · exact ((TwoSidedIdeal.mem_inf _).mp hbK).1

/-- In a fully prime ring without a monolith, every nonzero two-sided ideal strictly contains
a nonzero two-sided ideal. -/
theorem exists_lt_of_P_17_of_not_P_178 (h17 : P_17 R) (hno : ¬ P_178 R)
    {I : TwoSidedIdeal R} (hI : I ≠ ⊥) :
    ∃ J : TwoSidedIdeal R, J ≠ ⊥ ∧ J < I := by
  have hnot : ∃ J : TwoSidedIdeal R, J ≠ ⊥ ∧ ¬ I ≤ J := by
    by_contra hcon
    apply hno
    refine ⟨I, hI, fun J hJ => ?_⟩
    by_contra hle
    exact hcon ⟨J, hJ, hle⟩
  obtain ⟨J, hJbot, hInot⟩ := hnot
  have hJnotop : J ≠ ⊤ := fun h => hInot (h ▸ le_top)
  have hJI : J ≤ I := by
    rcases eq_or_ne I ⊤ with hItop | hItop
    · exact hItop ▸ le_top
    · rcases twoSidedIdeal_le_or_ge_of_P_17 h17 (I := J) (J := I) hJnotop with h | h
      · exact h
      · exact absurd h hInot
  exact ⟨J, hJbot, lt_of_le_of_ne hJI fun h => hInot (h ▸ le_rfl)⟩

/-- A fully prime ring with no monolith has a nonzero proper prime two-sided ideal. -/
theorem exists_primeIdeal_ne_bot_ne_top_of_P_17 (h17 : P_17 R) [Nontrivial R]
    (hno : ¬ P_178 R) :
    ∃ P : TwoSidedIdeal R, P ≠ ⊥ ∧ P ≠ ⊤ ∧ IsPrimeIdeal P := by
  by_contra h
  apply hno
  refine ⟨⊤, ?_, fun J hJ => ?_⟩
  · intro hbot
    have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) :=
      hbot ▸ (TwoSidedIdeal.mem_top R : (1 : R) ∈ (⊤ : TwoSidedIdeal R))
    rw [TwoSidedIdeal.mem_bot] at h1
    exact one_ne_zero h1
  · by_contra hJtop
    have hJne : J ≠ ⊤ := fun he => hJtop (le_of_eq he.symm)
    exact h ⟨J, hJ, hJne, isPrimeIdeal_of_P_17 h17 hJne⟩

/-- A nontrivial fully prime ring with no monolith has prime two-sided ideals forming an
infinite-dimensional order: arbitrarily long strictly ascending chains exist. -/
theorem infiniteDimensionalOrder_of_P_17_of_not_P_178 (h17 : P_17 R) [Nontrivial R]
    (hno : ¬ P_178 R) :
    InfiniteDimensionalOrder {P : TwoSidedIdeal R // IsPrimeIdeal P} := by
  obtain ⟨P0, hP0bot, hP0top, hP0prime⟩ :=
    exists_primeIdeal_ne_bot_ne_top_of_P_17 h17 hno
  have step : ∀ (p : LTSeries {P : TwoSidedIdeal R // IsPrimeIdeal P}),
      p.head.val ≠ ⊥ →
      ∃ q : LTSeries {P : TwoSidedIdeal R // IsPrimeIdeal P},
        q.length = p.length + 1 ∧ q.head.val ≠ ⊥ := by
    intro p hphead
    obtain ⟨J, hJbot, hJlt⟩ := exists_lt_of_P_17_of_not_P_178 h17 hno hphead
    have hJtop : J ≠ ⊤ := by
      intro hJt
      exact p.head.property.1 (top_unique (hJt ▸ le_of_lt hJlt))
    let Q : {P : TwoSidedIdeal R // IsPrimeIdeal P} :=
      ⟨J, isPrimeIdeal_of_P_17 h17 hJtop⟩
    refine ⟨p.cons Q ?_, ?_, ?_⟩
    · exact hJlt
    · simp [RelSeries.cons_length]
    · simpa [Q] using hJbot
  have chain : ∀ n : ℕ, ∃ p : LTSeries {P : TwoSidedIdeal R // IsPrimeIdeal P},
      p.length = n ∧ p.head.val ≠ ⊥ := by
    intro n
    induction n with
    | zero =>
      refine ⟨(RelSeries.singleton _ ⟨P0, hP0prime⟩ :
        LTSeries {P : TwoSidedIdeal R // IsPrimeIdeal P}), ?_, ?_⟩
      · simp
      · simpa using hP0bot
    | succ n ih =>
      obtain ⟨p, hp, hhead⟩ := ih
      obtain ⟨q, hqlen, hqhead⟩ := step p hhead
      exact ⟨q, hqlen.trans (by rw [hp]), hqhead⟩
  refine ⟨fun n => ?_⟩
  obtain ⟨p, hp, -⟩ := chain n
  exact ⟨p, hp⟩

end Aux

variable {R : Type u} [Ring R]

/-- **Uniform strengthening of `T_102638`**: a nontrivial fully prime ring of finite classical
Krull dimension is subdirectly irreducible. -/
theorem T_102638_of_lt_top [Nontrivial R] (h17 : P_17 R)
    (hdim : ringClassicalKrullDim R < ⊤) : P_178 R := by
  by_contra hno
  have : InfiniteDimensionalOrder {P : TwoSidedIdeal R // IsPrimeIdeal P} :=
    infiniteDimensionalOrder_of_P_17_of_not_P_178 h17 hno
  exact (ne_of_lt hdim) (Order.krullDim_eq_top (α := {P : TwoSidedIdeal R // IsPrimeIdeal P}))

/-- A nontrivial fully prime ring of classical Krull dimension `≤ 1` is subdirectly
irreducible. -/
theorem T_102638_le_one [Nontrivial R] (h17 : P_17 R)
    (hdim : ringClassicalKrullDim R ≤ 1) : P_178 R :=
  T_102638_of_lt_top h17 (lt_of_le_of_lt hdim (by
    rw [← WithBot.coe_one]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 1)))

/-- **T_102638** (`T_102638/LOG.yaml`, side codes `0:17 ∧ dim1 = 1 ⟹ 0:178`): *fully prime ∧
classical Krull dimension 1 ⟹ subdirectly irreducible*. -/
@[dart_ring_theorem]
theorem T_102638 [Nontrivial R] :
    P_17 R ∧ ringClassicalKrullDim R = 1 → P_178 R :=
  fun h => T_102638_le_one h.1 h.2.le

end DartLean
