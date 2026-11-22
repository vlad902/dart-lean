module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_39.Def
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

namespace DartLean

/-! # Self-injectivity interpolates along an orthogonal family of idempotents

Let `R` be a **left self-injective** ring (`PROP_000080`) and let `e : ℕ → R` be a family of
pairwise orthogonal idempotents.  Then for *any* prescribed targets `a : ℕ → R` there is a single
`c : R` with

`e n * c = e n * a n` for every `n`.

Indeed, on the left ideal `I = ∑ₙ R eₙ` the assignment `y ↦ ∑ᶠ n, y eₙ aₙ` is a well-defined
`R`-linear map (the sum is finite because `y eₙ = 0` for all but finitely many `n`), and Baer's
criterion extends it to `R`; the extension is right multiplication by `c = g'(1)`.

This is the cheap half of J. Lawrence's theorem *"a countable left self-injective ring is
quasi-Frobenius"* (**J. Lawrence, *A countable self-injective ring is quasi-Frobenius*,
Proc. Amer. Math. Soc. 65 (1977), no. 2, 217–220**): the interpolation property already forces `R`
to be uncountable whenever the family `(eₙ)` is infinite and nonzero, and — more usefully for
concrete rings — it is refuted directly by exhibiting targets `aₙ` no single `c` can meet.

`countable_orthogonallyFinite_of_injective` records the cardinality corollary: **a countable left
self-injective ring is orthogonally finite** (`P_39`). -/

namespace SelfInjOrth

universe u

variable {R : Type u} [Ring R] {e : ℕ → R}

/-- The left ideal `∑ₙ R eₙ`. -/
def orthSpan (e : ℕ → R) : Ideal R := Ideal.span (Set.range e)

theorem self_mem_orthSpan (n : ℕ) : e n ∈ orthSpan e :=
  Ideal.subset_span ⟨n, rfl⟩

/-- For `y` in `∑ₙ R eₙ`, only finitely many of the products `y eₙ` are nonzero. -/
theorem finite_support_mul (he : OrthogonalIdempotents e) {y : R} (hy : y ∈ orthSpan e) :
    {n : ℕ | y * e n ≠ 0}.Finite := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      refine Set.Finite.subset (Set.finite_singleton m) fun n hn => ?_
      by_contra hne
      exact hn (he.ortho fun hmn => hne (by rw [hmn]; rfl))
  | zero => simp
  | add x y _ _ hx hy =>
      refine Set.Finite.subset (hx.union hy) fun n hn => ?_
      by_contra hc
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hc
      exact hn (by rw [add_mul, hc.1, hc.2, add_zero])
  | smul r x _ hx =>
      refine Set.Finite.subset hx fun n hn => ?_
      by_contra hc
      simp only [Set.mem_ofPred_eq, not_not] at hc
      exact hn (by rw [smul_eq_mul, mul_assoc, hc, mul_zero])

theorem support_subset (a : ℕ → R) (y : R) :
    Function.support (fun n => y * e n * a n) ⊆ {n : ℕ | y * e n ≠ 0} := by
  intro n hn
  by_contra hc
  simp only [Set.mem_ofPred_eq, not_not] at hc
  exact hn (by simp [hc])

/-- The `R`-linear map `y ↦ ∑ᶠ n, y eₙ aₙ` on `∑ₙ R eₙ`. -/
noncomputable def orthHom (he : OrthogonalIdempotents e) (a : ℕ → R) :
    orthSpan e →ₗ[R] R where
  toFun y := ∑ᶠ n, (y : R) * e n * a n
  map_add' y z := by
    have hy : Function.HasFiniteSupport (fun n => (y : R) * e n * a n) :=
      (finite_support_mul he y.property).subset (support_subset a _)
    have hz : Function.HasFiniteSupport (fun n => (z : R) * e n * a n) :=
      (finite_support_mul he z.property).subset (support_subset a _)
    have hsum : ∀ n, ((y + z : orthSpan e) : R) * e n * a n =
        (y : R) * e n * a n + (z : R) * e n * a n := by
      intro n
      rw [Submodule.coe_add, add_mul, add_mul]
    simp only [hsum]
    exact finsum_add_distrib hy hz
  map_smul' r y := by
    have hy : Function.HasFiniteSupport (fun n => (y : R) * e n * a n) :=
      (finite_support_mul he y.property).subset (support_subset a _)
    have hsum : ∀ n, ((r • y : orthSpan e) : R) * e n * a n = r * ((y : R) * e n * a n) := by
      intro n
      rw [Submodule.coe_smul, smul_eq_mul]
      simp only [mul_assoc]
    simp only [hsum, RingHom.id_apply, smul_eq_mul]
    exact (mul_finsum' _ r hy).symm

theorem orthHom_apply_self (he : OrthogonalIdempotents e) (a : ℕ → R) (n : ℕ) :
    orthHom he a ⟨e n, self_mem_orthSpan n⟩ = e n * a n := by
  change (∑ᶠ m, e n * e m * a m) = e n * a n
  rw [finsum_eq_single _ n fun m hm => by rw [he.ortho (Ne.symm hm), zero_mul],
    (he.idem n).eq]

/-- **Interpolation along an orthogonal family.**  In a left self-injective ring, any prescribed
targets `aₙ` are met simultaneously by right multiplication by a single element. -/
theorem exists_interpolate (hinj : Module.Injective R R) (he : OrthogonalIdempotents e)
    (a : ℕ → R) : ∃ c : R, ∀ n, e n * c = e n * a n := by
  obtain ⟨g, hg⟩ := Module.Baer.of_injective hinj (orthSpan e) (orthHom he a)
  refine ⟨g 1, fun n => ?_⟩
  have h1 : g (e n) = e n * g 1 := by
    have := g.map_smul (e n) 1
    simpa [smul_eq_mul] using this
  rw [← h1, hg (e n) (self_mem_orthSpan n), orthHom_apply_self]

/-- **A refutation of left self-injectivity**: an orthogonal family of idempotents together with
targets that no single element interpolates. -/
theorem not_P_80_left_of_no_interpolant (he : OrthogonalIdempotents e) (a : ℕ → R)
    (hno : ∀ c : R, ∃ n, e n * c ≠ e n * a n) : ¬ P_80.left R := by
  intro h
  obtain ⟨c, hc⟩ := exists_interpolate h he a
  obtain ⟨n, hn⟩ := hno c
  exact hn (hc n)

/-- **A countable left self-injective ring is orthogonally finite** — the cheap half of Lawrence's
theorem.  An infinite orthogonal family of nonzero idempotents would let every subset `A ⊆ ℕ` be
encoded by its own interpolant `c_A`, injecting `Set ℕ` into `R`. -/
theorem P_39_of_countable_of_injective [Countable R] (hinj : Module.Injective R R) : P_39 R := by
  rintro ⟨e, he, hne⟩
  classical
  choose c hc using fun A : Set ℕ =>
    exists_interpolate hinj he (fun n => if n ∈ A then e n else 0)
  have hinjc : Function.Injective c := by
    intro A B hAB
    ext n
    constructor
    · intro hn
      by_contra hnB
      have h1 := hc A n
      have h2 := hc B n
      rw [ite_eq_left hn, (he.idem n).eq] at h1
      rw [ite_eq_right hnB, mul_zero] at h2
      exact hne n (by rw [← h1, hAB, h2])
    · intro hn
      by_contra hnA
      have h1 := hc B n
      have h2 := hc A n
      rw [ite_eq_left hn, (he.idem n).eq] at h1
      rw [ite_eq_right hnA, mul_zero] at h2
      exact hne n (by rw [← h1, ← hAB, h2])
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat R
  exact Function.cantor_injective (fun A => f (c A)) (hf.comp hinjc)

end SelfInjOrth

/-! ## Strictly descending chains of idempotents

A sequence of idempotents `f₀, f₁, …` of a ring `R` with `f (n+1) f n = f n f (n+1) = f (n+1)` and
`f n ≠ f (n+1)` gives a strictly descending chain of principal left ideals `R f₀ ⊋ R f₁ ⊋ ⋯`, so
`R` is not left Artinian (`not_isArtinianRing_of_chain`), and likewise `Rᵐᵒᵖ`
(`not_isArtinianRing_op_of_chain`); and an infinite family of nonzero orthogonal idempotents
`f n - f (n+1)` (`orthogonalIdempotents_of_chain`), so a left self-injective such `R` is uncountable
(`not_countable_of_chain`, via `SelfInjOrth.P_39_of_countable_of_injective`). -/

section Chain

variable {R : Type*} [Ring R] {f : ℕ → R}

theorem chain_le (hf : ∀ n, IsIdempotentElem (f n)) (hl : ∀ n, f (n + 1) * f n = f (n + 1))
    (hr : ∀ n, f n * f (n + 1) = f (n + 1)) (n m : ℕ) (h : n ≤ m) :
    f m * f n = f m ∧ f n * f m = f m := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨(hf n).eq, (hf n).eq⟩
  | succ m hm ih =>
      constructor
      · rw [← hl m, mul_assoc, ih.1]
      · rw [← hr m, ← mul_assoc, ih.2]

/-- A strictly descending chain of idempotents: `R` is not left Artinian. -/
theorem not_isArtinianRing_of_chain (hf : ∀ n, IsIdempotentElem (f n))
    (hl : ∀ n, f (n + 1) * f n = f (n + 1)) (hr : ∀ n, f n * f (n + 1) = f (n + 1))
    (hne : ∀ n, f n ≠ f (n + 1)) : ¬ IsArtinianRing R := by
  intro h
  let F : ℕ →o (Submodule R R)ᵒᵈ := ⟨fun n ↦ OrderDual.toDual (Ideal.span {f n}), by
    intro n m hnm
    change Ideal.span {f m} ≤ Ideal.span {f n}
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨f m, (chain_le hf hl hr n m hnm).1⟩⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes F
  have heq : Ideal.span {f n} = Ideal.span {f (n + 1)} := hn (n + 1) (Nat.le_succ n)
  have hmem : f n ∈ Ideal.span {f (n + 1)} := heq ▸ Ideal.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  apply hne n
  calc f n = a * f (n + 1) * f (n + 1) := by rw [mul_assoc, (hf (n + 1)).eq, ha]
    _ = f n * f (n + 1) := by rw [ha]
    _ = f (n + 1) := hr n

/-- The right-hand version: `Rᵐᵒᵖ` is not left Artinian. -/
theorem not_isArtinianRing_op_of_chain (hf : ∀ n, IsIdempotentElem (f n))
    (hl : ∀ n, f (n + 1) * f n = f (n + 1)) (hr : ∀ n, f n * f (n + 1) = f (n + 1))
    (hne : ∀ n, f n ≠ f (n + 1)) : ¬ IsArtinianRing Rᵐᵒᵖ :=
  not_isArtinianRing_of_chain (f := fun n ↦ MulOpposite.op (f n))
    (fun n ↦ by simpa [IsIdempotentElem] using congrArg MulOpposite.op (hf n).eq)
    (fun n ↦ by simpa using congrArg MulOpposite.op (hr n))
    (fun n ↦ by simpa using congrArg MulOpposite.op (hl n))
    (fun n h ↦ hne n (MulOpposite.op_injective h))

/-- The differences `f n - f (n+1)` of a strictly descending chain are nonzero orthogonal
idempotents. -/
theorem orthogonalIdempotents_of_chain (hf : ∀ n, IsIdempotentElem (f n))
    (hl : ∀ n, f (n + 1) * f n = f (n + 1)) (hr : ∀ n, f n * f (n + 1) = f (n + 1))
    (hne : ∀ n, f n ≠ f (n + 1)) :
    OrthogonalIdempotents (fun n ↦ f n - f (n + 1)) ∧ ∀ n, f n - f (n + 1) ≠ 0 := by
  have hle := chain_le hf hl hr
  -- `(f n - f (n+1)) f m = 0 = f m (f n - f (n+1))` for `m > n`
  have hkill : ∀ n m, n < m → (f n - f (n + 1)) * f m = 0 ∧ f m * (f n - f (n + 1)) = 0 := by
    intro n m h
    have h1 := hle n m h.le
    have h2 := hle (n + 1) m h
    constructor
    · rw [sub_mul, h1.2, h2.2, sub_self]
    · rw [mul_sub, h1.1, h2.1, sub_self]
  have hord : ∀ n m, n < m → (f n - f (n + 1)) * (f m - f (m + 1)) = 0 ∧
      (f m - f (m + 1)) * (f n - f (n + 1)) = 0 := by
    intro n m h
    constructor
    · rw [mul_sub, (hkill n m h).1, (hkill n (m + 1) (h.trans (Nat.lt_succ_self m))).1,
        sub_self]
    · rw [sub_mul, (hkill n m h).2, (hkill n (m + 1) (h.trans (Nat.lt_succ_self m))).2,
        sub_self]
  refine ⟨⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩, fun n h ↦ hne n (sub_eq_zero.mp h)⟩
  · change (f n - f (n + 1)) * (f n - f (n + 1)) = f n - f (n + 1)
    rw [sub_mul, mul_sub, mul_sub, (hf n).eq, (hf (n + 1)).eq, hl n, hr n]
    abel
  · rcases lt_or_gt_of_ne hnm with h | h
    · exact (hord n m h).1
    · exact (hord m n h).2

/-- A left self-injective ring with a strictly descending chain of idempotents is uncountable
(J. Lawrence's cheap half, `SelfInjOrth.P_39_of_countable_of_injective`). -/
theorem not_countable_of_chain (hinj : Module.Injective R R) (hf : ∀ n, IsIdempotentElem (f n))
    (hl : ∀ n, f (n + 1) * f n = f (n + 1)) (hr : ∀ n, f n * f (n + 1) = f (n + 1))
    (hne : ∀ n, f n ≠ f (n + 1)) : ¬ Countable R := by
  intro hc
  obtain ⟨ho, hnz⟩ := orthogonalIdempotents_of_chain hf hl hr hne
  exact SelfInjOrth.P_39_of_countable_of_injective hinj ⟨_, ho, hnz⟩

end Chain

end DartLean
