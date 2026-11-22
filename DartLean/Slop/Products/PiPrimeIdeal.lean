module

public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.Products.PiTwoSidedIdeal

@[expose] public section

universe u

namespace DartLean

/-! # Prime two-sided ideals of a **finite** product of rings

The `TwoSidedIdeal` analogue of the classical "primes of `R × S` are `P × S` and `R × Q`"
statement, in exactly the form the `MP_5` (finite products) column needs.  Mathlib has the
prime correspondence along a surjective ring hom only for one-sided `Ideal`s; this file supplies
what is needed for `TwoSidedIdeal` in the product case, without developing `map`/`comap`
correspondence theory in general — the coordinate projection is split by `Pi.single`, so the
`TwoSidedIdeal.map` of Mathlib (span of the image) is unnecessary: `PiTwoSidedIdeal.proj`
(the literal image, `PiTwoSidedIdeal.lean`) is already an ideal.

The whole file rests on one observation.  For a prime `P` of `A = ∏ᵢ Rᵢ` the coordinate
idempotents `e i = Pi.single i 1` satisfy `e i * x * e j = 0` for `i ≠ j`, so primeness puts all
but at most one of them inside `P`; and `∑ᵢ e i = 1 ∉ P` — a **finite** sum, the only place
`Finite ι` is used — leaves at least one outside.  So there is a unique surviving coordinate
`i₀`, and `P` is completely determined by its `i₀`-th projection
(`PiPrime.mem_iff_proj`).  Primeness, complete primeness and *minimality* all then transfer
between `P` and `proj P i₀` in both directions.

Reference for the classical statement: Lam, *A First Course in Noncommutative Rings*, GTM 131,
§10 (primes of a finite direct product); the 2-primal consequence is Marks, *Direct product and
power series formations over 2-primal rings*, in *Advances in Ring Theory*, Birkhäuser (1997),
239–245 (finite products of 2-primal rings are 2-primal, infinite ones need not be). -/

namespace PiPrime

variable {ι : Type u} [DecidableEq ι] {R : ι → Type u} [∀ i, Ring (R i)]

/-- The coordinate idempotent `e i = Pi.single i 1` of a product of rings. -/
abbrev e (i : ι) : ∀ j, R j := Pi.single i (1 : R i)

theorem single_mul_mul_single (i : ι) (x : ∀ j, R j) :
    e i * x * e i = Pi.single i (x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [e]
  · simp [e, h]

theorem single_mul_mul_single_of_ne {i j : ι} (h : i ≠ j) (x : ∀ k, R k) :
    (e i : ∀ k, R k) * x * e j = 0 := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [e, Ne.symm h]
  · simp [e, hk]

/-- **The surviving coordinate.**  A prime two-sided ideal of a *finite* product of rings omits
exactly one coordinate idempotent.  This is where `Finite ι` enters: `∑ᵢ e i = 1`. -/
theorem exists_single_notMem [Finite ι] {P : TwoSidedIdeal (∀ j, R j)} (hP : IsPrimeIdeal P) :
    ∃ i₀ : ι, (e i₀ : ∀ j, R j) ∉ P := by
  classical
  cases nonempty_fintype ι
  by_contra hcon
  push Not at hcon
  refine hP.1 (TwoSidedIdeal.eq_top P ?_)
  have hsum : ∑ i : ι, (e i : ∀ j, R j) = 1 := by
    simpa using Finset.univ_sum_single (1 : ∀ j, R j)
  rw [← TwoSidedIdeal.mem_asIdeal, ← hsum]
  exact Submodule.sum_mem _ fun i _ => TwoSidedIdeal.mem_asIdeal.mpr (hcon i)

/-- Every *other* coordinate idempotent lies in the prime. -/
theorem single_mem_of_ne {P : TwoSidedIdeal (∀ j, R j)} (hP : IsPrimeIdeal P) {i₀ : ι}
    (h₀ : (e i₀ : ∀ j, R j) ∉ P) {i : ι} (hi : i ≠ i₀) : (e i : ∀ j, R j) ∈ P := by
  rcases hP.2 (e i) (e i₀) (fun x => by
    rw [single_mul_mul_single_of_ne hi x]; exact P.zero_mem) with h | h
  · exact h
  · exact absurd h h₀

variable {P : TwoSidedIdeal (∀ j, R j)} {i₀ : ι}

/-- **`P` is determined by its surviving coordinate.**  Once every `e i`, `i ≠ i₀`, lies in `P`,
membership in `P` is membership of the `i₀`-th coordinate in the `i₀`-th projection.  (Finiteness
is used through `PiTwoSidedIdeal.mem_of_forall_mem_proj`.) -/
theorem mem_iff_proj [Finite ι] (hother : ∀ i ≠ i₀, (e i : ∀ j, R j) ∈ P) (x : ∀ j, R j) :
    x ∈ P ↔ x i₀ ∈ PiTwoSidedIdeal.proj P i₀ := by
  refine ⟨fun hx => PiTwoSidedIdeal.mem_proj_of_mem hx i₀, fun hx => ?_⟩
  refine PiTwoSidedIdeal.mem_of_forall_mem_proj fun i => ?_
  by_cases hi : i = i₀
  · subst hi; exact hx
  · exact PiTwoSidedIdeal.mem_proj_iff.mpr
      ⟨e i * x, P.mul_mem_right _ _ (hother i hi), by simp [e]⟩

theorem proj_ne_top [Finite ι] (hP : IsPrimeIdeal P) (hother : ∀ i ≠ i₀, (e i : ∀ j, R j) ∈ P) :
    PiTwoSidedIdeal.proj P i₀ ≠ ⊤ := by
  intro h
  refine hP.1 (TwoSidedIdeal.eq_top P ?_)
  exact (mem_iff_proj hother 1).mpr (by simpa using (TwoSidedIdeal.one_mem_iff _).mpr h)

/-- **The surviving projection is prime.**  Lift `a`, `b : R i₀` to `Pi.single i₀ a`,
`Pi.single i₀ b`; every sandwich `Pi.single i₀ a * s * Pi.single i₀ b` is
`Pi.single i₀ (a * s i₀ * b)`, so it lies in `P` by `mem_iff_proj`. -/
theorem isPrimeIdeal_proj [Finite ι] (hP : IsPrimeIdeal P)
    (hother : ∀ i ≠ i₀, (e i : ∀ j, R j) ∈ P) : IsPrimeIdeal (PiTwoSidedIdeal.proj P i₀) := by
  refine ⟨proj_ne_top hP hother, fun a b hab => ?_⟩
  have hkey : ∀ s : ∀ j, R j,
      (Pi.single i₀ a : ∀ j, R j) * s * Pi.single i₀ b ∈ P := by
    intro s
    refine (mem_iff_proj hother _).mpr ?_
    simpa using hab (s i₀)
  rcases hP.2 _ _ hkey with h | h
  · exact Or.inl (by simpa using PiTwoSidedIdeal.mem_proj_of_mem h i₀)
  · exact Or.inr (by simpa using PiTwoSidedIdeal.mem_proj_of_mem h i₀)

omit [DecidableEq ι] in
/-- **Pulling a prime back.**  The `i₀`-th evaluation is a surjective ring hom split by
`Pi.single i₀`, so the `TwoSidedIdeal.comap` of a prime is prime. -/
theorem isPrimeIdeal_comap {Q : TwoSidedIdeal (R i₀)} (hQ : IsPrimeIdeal Q) :
    IsPrimeIdeal (TwoSidedIdeal.comap (Pi.evalRingHom R i₀) Q) := by
  classical
  have hmem : ∀ z : ∀ j, R j,
      z ∈ TwoSidedIdeal.comap (Pi.evalRingHom R i₀) Q ↔ z i₀ ∈ Q := fun z => by
    rw [TwoSidedIdeal.mem_comap]; rfl
  refine ⟨fun h => hQ.1 (TwoSidedIdeal.eq_top Q ?_), fun x y hxy => ?_⟩
  · have h1 : (1 : ∀ j, R j) ∈ TwoSidedIdeal.comap (Pi.evalRingHom R i₀) Q := by
      rw [h]; trivial
    simpa using (hmem 1).mp h1
  · have hkey : ∀ r : R i₀, x i₀ * r * y i₀ ∈ Q := by
      intro r
      have h2 := (hmem _).mp (hxy (Pi.single i₀ r))
      simpa using h2
    rcases hQ.2 _ _ hkey with h | h
    · exact Or.inl ((hmem x).mpr h)
    · exact Or.inr ((hmem y).mpr h)

/-- **Minimality transfers.**  If `P` is a minimal prime of the finite product, its surviving
projection is a minimal prime of that coordinate ring.  Given a smaller prime `Q ≤ proj P i₀`,
the pullback `comap (eval i₀) Q` is a prime of the product below `P`, so it equals `P` by
minimality, and projecting back gives `proj P i₀ ≤ Q`. -/
theorem minimal_isPrimeIdeal_proj [Finite ι] (hP : Minimal IsPrimeIdeal P)
    (h₀ : (e i₀ : ∀ j, R j) ∉ P) :
    Minimal IsPrimeIdeal (PiTwoSidedIdeal.proj P i₀) := by
  have hother : ∀ i ≠ i₀, (e i : ∀ j, R j) ∈ P := fun i hi => single_mem_of_ne hP.1 h₀ hi
  refine ⟨isPrimeIdeal_proj hP.1 hother, fun Q hQ hQle => ?_⟩
  have hle : TwoSidedIdeal.comap (Pi.evalRingHom R i₀) Q ≤ P := by
    intro x hx
    refine (mem_iff_proj hother x).mpr (hQle ?_)
    simpa [TwoSidedIdeal.mem_comap] using hx
  have hPle := hP.2 (isPrimeIdeal_comap hQ) hle
  intro a ha
  obtain ⟨y, hy, rfl⟩ := PiTwoSidedIdeal.mem_proj_iff.mp ha
  simpa [TwoSidedIdeal.mem_comap] using hPle hy

/-- **Complete primeness descends.**  If the surviving projection is completely prime then so
is `P`. -/
theorem isPrime_asIdeal_of_proj [Finite ι] (hP : IsPrimeIdeal P)
    (hother : ∀ i ≠ i₀, (e i : ∀ j, R j) ∈ P)
    (hQ : (PiTwoSidedIdeal.proj P i₀).asIdeal.IsPrime) : P.asIdeal.IsPrime := by
  refine ⟨(asIdeal_ne_top_iff P).mpr hP.1, fun {x y} hxy => ?_⟩
  have hxy' : x i₀ * y i₀ ∈ (PiTwoSidedIdeal.proj P i₀).asIdeal := by
    rw [TwoSidedIdeal.mem_asIdeal]
    have := (mem_iff_proj hother (x * y)).mp (TwoSidedIdeal.mem_asIdeal.mp hxy)
    simpa using this
  rcases hQ.mem_or_mem hxy' with h | h
  · exact Or.inl (TwoSidedIdeal.mem_asIdeal.mpr
      ((mem_iff_proj hother x).mpr (TwoSidedIdeal.mem_asIdeal.mp h)))
  · exact Or.inr (TwoSidedIdeal.mem_asIdeal.mpr
      ((mem_iff_proj hother y).mpr (TwoSidedIdeal.mem_asIdeal.mp h)))

end PiPrime

end DartLean
