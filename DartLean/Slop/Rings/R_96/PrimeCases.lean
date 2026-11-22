module

public import DartLean.Slop.Products.EvConstExchange
public import DartLean.Slop.Products.EvConstTail
public import DartLean.Slop.Rings.R_96.Def

@[expose] public section

namespace DartLean

/-! # The primes of `R(D, S)` over a field `D`

Every prime `P` of the eventually-constant ring `R(D, S) = EvConst S` (`D` a field) contains
either the kernel of a coordinate evaluation `evalᵢ : R(D, S) ↠ D`, or the kernel `⊕ D` of the
tail map `R(D, S) ↠ S`:

* if some coordinate idempotent `eᵢ` is outside `P`, then `x eᵢ = 0` for `x ∈ ker evalᵢ` forces
  `ker evalᵢ ≤ P`;
* otherwise every `eᵢ ∈ P`, and a finitely supported `x` is `Σ_{i<N} eᵢ x ∈ P`.

This is the case split behind the "primes either contain `V` or are cut by an idempotent"
arguments for `RING_000095`/`RING_000096`.
-/

namespace R_96

variable {D : Type*} [Field D] (S : Subring D)

/-- The coordinate idempotent `eᵢ`. -/
abbrev idem (i : ℕ) : EvConst S := EvConst.coord S i 1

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

/-- **Every prime of `R(D, S)` contains `ker evalᵢ` for some `i`, or `ker tail`.** -/
theorem ker_le_of_isPrime (P : Ideal (EvConst S)) [hP : P.IsPrime] :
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

end R_96

/-- `ℤ ↠ S_96` (`S_96` is the image of `ℤ` in `ℚ`). -/
noncomputable def intToS96 : ℤ →+* S_96 := (Int.castRingHom ℚ).rangeRestrict

theorem intToS96_surjective : Function.Surjective intToS96 :=
  (Int.castRingHom ℚ).rangeRestrict_surjective

end DartLean
