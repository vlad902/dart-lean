module

public import DartLean.Slop.Products.EvConstTail
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Localization.Ideal

@[expose] public section

/-! # Krull dimension from a cover of the prime spectrum by closed pieces

If every prime of `R` contains one of the ideals `I i`, then every chain of primes of `R` lives
inside a single closed set `V(I i) ≅ Spec (R ⧸ I i)` (its bottom element already contains some
`I i`, and the rest of the chain lies above it), so

  `ringKrullDim R ≤ ⨆ i, ringKrullDim (R ⧸ I i)`   (`ringKrullDim_le_iSup_quotient`).

Two special cases:
* surjections `fᵢ : R ↠ Tᵢ` whose kernels cover `Spec R` (`ringKrullDim_le_iSup_of_surjective`);
* two ideals with `I * J = ⊥` (`ringKrullDim_le_max_of_mul_eq_bot`), since a prime contains `I`
  or `J`.

Application: the eventually-constant ring `R(D, S) = EvConst S` (`EventuallyConstSubring.lean`).
Every prime contains `ker evalᵢ` for some coordinate `i`, or the kernel of the tail map
`R(D, S) ↠ S`, and all of these maps are onto, so
`ringKrullDim (EvConst S) = max (ringKrullDim D) (ringKrullDim S)` (`EvConst.ringKrullDim_eq`).
-/

namespace DartLean

section Cover

variable {R : Type*} [CommRing R]

/-- **Krull dimension is bounded by a closed cover of `Spec R`.** -/
theorem ringKrullDim_le_iSup_quotient {ι : Type*} (I : ι → Ideal R)
    (h : ∀ P : Ideal R, P.IsPrime → ∃ i, I i ≤ P) :
    ringKrullDim R ≤ ⨆ i, ringKrullDim (R ⧸ I i) := by
  simp_rw [ringKrullDim_quotient]
  refine iSup_le fun p => ?_
  obtain ⟨i, hi⟩ := h p.head.asIdeal p.head.isPrime
  have hmem : ∀ j, p j ∈ PrimeSpectrum.zeroLocus (R := R) (I i : Set R) := fun j =>
    (PrimeSpectrum.mem_zeroLocus _ _).2 (le_trans hi (p.head_le j))
  let q : LTSeries (PrimeSpectrum.zeroLocus (R := R) (I i : Set R)) :=
    { length := p.length, toFun := fun j => ⟨p j, hmem j⟩, step := fun j => p.step j }
  exact le_trans (Order.LTSeries.length_le_krullDim q)
    (le_iSup (fun i => Order.krullDim (PrimeSpectrum.zeroLocus (R := R) (I i : Set R))) i)

/-- **Krull dimension is bounded by surjections whose kernels cover `Spec R`.** -/
theorem ringKrullDim_le_iSup_of_surjective {ι : Type*} {T : ι → Type*}
    [∀ i, CommRing (T i)] (f : ∀ i, R →+* T i) (hf : ∀ i, Function.Surjective (f i))
    (h : ∀ P : Ideal R, P.IsPrime → ∃ i, RingHom.ker (f i) ≤ P) :
    ringKrullDim R ≤ ⨆ i, ringKrullDim (T i) := by
  refine (ringKrullDim_le_iSup_quotient (fun i => RingHom.ker (f i)) h).trans ?_
  refine iSup_mono fun i => ?_
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (hf i))]

/-- **Two ideals with zero product**: every prime contains one of them, so
`dim R ≤ max (dim R/I) (dim R/J)`. -/
theorem ringKrullDim_le_max_of_mul_eq_bot (I J : Ideal R) (h : I * J = ⊥) :
    ringKrullDim R ≤ max (ringKrullDim (R ⧸ I)) (ringKrullDim (R ⧸ J)) := by
  have := ringKrullDim_le_iSup_quotient (fun b : Bool => if b then I else J) fun P hP => by
    rcases hP.mul_le.mp (h.le.trans bot_le) with hI | hJ
    · exact ⟨true, hI⟩
    · exact ⟨false, hJ⟩
  refine this.trans (iSup_le fun b => ?_)
  cases b
  · exact le_max_of_le_right le_rfl
  · exact le_max_of_le_left le_rfl

/-- **A localization has Krull dimension at most that of the base**: contraction of primes is
strictly monotone (`IsLocalization.orderEmbedding`). -/
theorem ringKrullDim_le_of_isLocalization (M : Submonoid R) (S : Type*) [CommRing S]
    [Algebra R S] [IsLocalization M S] : ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono
    (fun p : PrimeSpectrum S => (⟨p.asIdeal.comap (algebraMap R S), inferInstance⟩ :
      PrimeSpectrum R))
    fun _ _ h => (IsLocalization.orderEmbedding M S).strictMono h

/-- `a + 1 ≤ 3 → a ≤ 2` in `WithBot ℕ∞` (the arithmetic step after
`ringKrullDim_quotient_succ_le_of_nonZeroDivisor` in a three-dimensional ring). -/
theorem withBot_le_two_of_add_one_le_three {a : WithBot ℕ∞} (h : a + 1 ≤ 3) : a ≤ 2 := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe n =>
    have h' : n + 1 ≤ 3 := WithBot.coe_le_coe.mp h
    induction n using ENat.recTopCoe with
    | top => exact absurd h' (by decide)
    | coe m =>
      have : m + 1 ≤ 3 := by exact_mod_cast h'
      have hm : (m : ℕ∞) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
      exact WithBot.coe_le_coe.mpr hm

end Cover

/-! ### The eventually-constant ring `R(D, S)` -/

namespace EvConstKrull

variable {D : Type*} [CommRing D] (S : Subring D)

/-- The coordinate idempotent `eᵢ` of `R(D, S)`. -/
def idem (i : ℕ) : EvConst S :=
  ⟨fun j => if j = i then 1 else 0,
    evZero_subset_EvConst ⟨i + 1, fun j hj => by simp [show j ≠ i by omega]⟩⟩

theorem mul_idem_eq_zero_of_mem_ker {i : ℕ} {x : EvConst S}
    (hx : x ∈ RingHom.ker (EvConst.eval S i)) : x * idem S i = 0 := by
  rw [RingHom.mem_ker, EvConst.eval_apply] at hx
  apply Subtype.ext
  funext j
  change (x : ℕ → D) j * (if j = i then 1 else 0) = 0
  by_cases hj : j = i
  · subst hj; simp [hx]
  · simp [hj]

theorem mem_of_eventually_zero {P : Ideal (EvConst S)} (hP : ∀ i, idem S i ∈ P) :
    ∀ N : ℕ, ∀ x : EvConst S, (∀ j ≥ N, (x : ℕ → D) j = 0) → x ∈ P := by
  intro N
  induction N with
  | zero =>
    intro x hx
    have : x = 0 := Subtype.ext (funext fun j => hx j (Nat.zero_le j))
    rw [this]; exact P.zero_mem
  | succ N ih =>
    intro x hx
    have hsplit : x = idem S N * x + (x - idem S N * x) := by ring
    rw [hsplit]
    refine P.add_mem (P.mul_mem_right _ (hP N)) (ih _ fun j hj => ?_)
    change (x : ℕ → D) j - (if j = N then 1 else 0) * (x : ℕ → D) j = 0
    by_cases hjN : j = N
    · subst hjN; simp
    · simpa [hjN] using hx j (by omega)

theorem eventually_zero_of_mem_ker_tail {x : EvConst S}
    (hx : x ∈ RingHom.ker (EvConst.tail S)) : ∃ N : ℕ, ∀ j ≥ N, (x : ℕ → D) j = 0 := by
  obtain ⟨b, -, N, hN⟩ := mem_EvConst.mp x.property
  refine ⟨N, fun j hj => ?_⟩
  have h1 : ((EvConst.tail S x : S) : D) = b := EvConst.tailFun_eq S hN
  rw [RingHom.mem_ker] at hx
  rw [hN j hj, ← h1, hx]
  rfl

/-- **Every prime of `R(D, S)` contains `ker evalᵢ` for some `i`, or `ker tail`** (any
commutative `D`). -/
theorem ker_le_of_isPrime (P : Ideal (EvConst S)) (hP : P.IsPrime) :
    (∃ i, RingHom.ker (EvConst.eval S i) ≤ P) ∨ RingHom.ker (EvConst.tail S) ≤ P := by
  by_cases h : ∀ i, idem S i ∈ P
  · right
    intro x hx
    obtain ⟨N, hN⟩ := eventually_zero_of_mem_ker_tail S hx
    exact mem_of_eventually_zero S h N x hN
  · left
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine ⟨i, fun x hx => ?_⟩
    have : x * idem S i ∈ P := by rw [mul_idem_eq_zero_of_mem_ker S hx]; exact P.zero_mem
    exact (hP.mem_or_mem this).resolve_right hi

end EvConstKrull

/-- **`dim R(D, S) = max (dim D) (dim S)`** for the ring of eventually-constant `D`-sequences
whose eventual value lies in the subring `S`. -/
theorem EvConst.ringKrullDim_eq {D : Type*} [CommRing D] (S : Subring D) :
    ringKrullDim (EvConst S) = max (ringKrullDim D) (ringKrullDim S) := by
  refine le_antisymm ?_ (max_le
    (ringKrullDim_le_of_surjective _ (EvConst.eval_surjective S 0))
    (ringKrullDim_le_of_surjective _ (EvConst.tail_surjective S)))
  let I : Option ℕ → Ideal (EvConst S) := fun o =>
    o.elim (RingHom.ker (EvConst.tail S)) fun i => RingHom.ker (EvConst.eval S i)
  refine (ringKrullDim_le_iSup_quotient I fun P hP => ?_).trans (iSup_le fun o => ?_)
  · rcases EvConstKrull.ker_le_of_isPrime S P hP with ⟨i, hi⟩ | h
    · exact ⟨some i, hi⟩
    · exact ⟨none, h⟩
  · cases o with
    | none =>
      exact (ringKrullDim_eq_of_ringEquiv
        (RingHom.quotientKerEquivOfSurjective (EvConst.tail_surjective S))).le.trans
        (le_max_right _ _)
    | some i =>
      exact (ringKrullDim_eq_of_ringEquiv
        (RingHom.quotientKerEquivOfSurjective (EvConst.eval_surjective S i))).le.trans
        (le_max_left _ _)

end DartLean
