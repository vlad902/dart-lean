module

public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.RingProperties.P_76.Def

@[expose] public section

universe u

namespace DartLean

open Polynomial

/-! # `T_101051` — Armendariz ∧ left dual ∧ left uniform ⟹ left uniserial ring

**Proof.**  Write `l(·)`, `r(·)` for left and right annihilators.

1. *Linear Armendariz lemma* (`ArmendarizDual.mul_eq_zero_of_linear`).  If `p u = 0`, `q v = 0`
   and `p v + q u = 0`, then `(p + q t)(u + v t) = 0` in `R[t]`, so Armendariz gives `p v = 0`.
   Equivalently `l(u) v ∩ l(v) u = 0` for all `u, v`.
2. *Chain of left ideals* (`ArmendarizDual.le_total_of_uniform`), stated inside any two-sided
   ideal `M` in which nonzero left ideals meet.  Let `L₁, L₂ ≤ M` with `a ∈ L₁ ∖ L₂`.  Left
   duality `L₂ = l(r(L₂))` gives `v ∈ r(L₂)` with `a v ≠ 0`.  Let `b ∈ L₂` and `u ∈ r(L₁)`; if
   `b u ≠ 0` then `R a v` and `R b u` are nonzero left ideals inside `M`, so they share some
   `x = α a v = β b u ≠ 0`.  Step 1 with `p = α a`, `q = -β b` gives `x = 0`.  So `b u = 0`, and
   left duality `L₁ = l(r(L₁))` gives `b ∈ L₁`: `L₂ ≤ L₁`.
3. With `M = R`, left uniformity supplies the hypothesis of step 2.

Only left ideals, left annihilators of elements and left duality are used; Armendariz is
symmetric.  The conclusion `P_76.left` gives left serial (`P_77.left`) through the rule base.
`T_101052` reuses step 2 with `M = R e` for central local idempotents `e`.

**Citation.**  None: own proof; not stated in the literature on Armendariz dual rings.
-/

namespace ArmendarizDual

variable {R : Type u} [Ring R]

/-- **Linear Armendariz lemma**: in an Armendariz ring, `p u = 0`, `q v = 0` and `p v + q u = 0`
force `p v = 0` (take `f = p + q X`, `g = u + v X`, so `f g = 0`). -/
theorem mul_eq_zero_of_linear (h : P_155 R) {p q u v : R} (hpu : p * u = 0) (hqv : q * v = 0)
    (hmid : p * v + q * u = 0) : p * v = 0 := by
  have hfg : (monomial 0 p + monomial 1 q) * (monomial 0 u + monomial 1 v) = 0 := by
    simp only [add_mul, mul_add, monomial_mul_monomial, hpu, hqv, map_zero, zero_add, add_zero]
    rw [← map_add, add_comm, hmid, map_zero]
  simpa [coeff_monomial] using h _ _ hfg 0 1

/-- Left duality, elementwise: an element killing everything `r(L)` kills lies in `L`. -/
theorem mem_of_dual (h91 : P_91.left R) (L : Ideal R) {b : R}
    (hb : ∀ y : R, (∀ a ∈ L, a * y = 0) → b * y = 0) : b ∈ L := by
  have := Set.ext_iff.mp (h91 L) b
  exact this.mp hb

/-- **Chain lemma.**  In an Armendariz left dual ring, let `M` be a left ideal closed under right
multiplication in which any two nonzero left ideals meet.  Then the left ideals inside `M` form a
chain. -/
theorem le_total_of_uniform (h155 : P_155 R) (h91 : P_91.left R) {M : Ideal R}
    (hMr : ∀ a ∈ M, ∀ r : R, a * r ∈ M)
    (hunif : ∀ N N' : Ideal R, N ≤ M → N' ≤ M → N ≠ ⊥ → N' ≠ ⊥ → N ⊓ N' ≠ ⊥)
    {L₁ L₂ : Ideal R} (h1 : L₁ ≤ M) (h2 : L₂ ≤ M) : L₁ ≤ L₂ ∨ L₂ ≤ L₁ := by
  by_cases hle : L₁ ≤ L₂
  · exact Or.inl hle
  right
  obtain ⟨a, ha1, ha2⟩ := Set.not_subset.mp hle
  obtain ⟨v, hv, hav⟩ : ∃ v : R, (∀ c ∈ L₂, c * v = 0) ∧ a * v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ha2 (mem_of_dual h91 L₂ hcon)
  intro b hb
  refine mem_of_dual h91 L₁ fun u hu => ?_
  by_contra hbu
  have hspan : ∀ z : R, z ∈ M → z ≠ 0 →
      Ideal.span {z} ≤ M ∧ Ideal.span ({z} : Set R) ≠ ⊥ := fun z hz hz0 =>
    ⟨(Ideal.span_singleton_le_iff_mem _).mpr hz, fun h => hz0 (Ideal.span_singleton_eq_bot.mp h)⟩
  obtain ⟨hN, hN0⟩ := hspan (a * v) (hMr a (h1 ha1) v) hav
  obtain ⟨hN', hN'0⟩ := hspan (b * u) (hMr b (h2 hb) u) hbu
  obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (hunif _ _ hN hN' hN0 hN'0)
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.mp hx1
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp hx2
  have hpu : α * a * u = 0 := by rw [mul_assoc, hu a ha1, mul_zero]
  have hqv : -(β * b) * v = 0 := by rw [neg_mul, mul_assoc, hv b hb, mul_zero, neg_zero]
  have hmid : α * a * v + -(β * b) * u = 0 := by
    rw [neg_mul, mul_assoc, hα, mul_assoc, hβ, add_neg_cancel]
  have := mul_eq_zero_of_linear h155 hpu hqv hmid
  rw [mul_assoc, hα] at this
  exact hx0 this

end ArmendarizDual

variable {R : Type u} [Ring R]

/-- **T_101051**: Armendariz ∧ left dual ∧ left uniform ⟹ left uniserial ring. -/
@[dart_ring_theorem]
theorem T_101051 : P_155 R ∧ P_91.left R ∧ P_105.left R → P_76.left R :=
  fun ⟨h155, h91, _, h105⟩ _ _ =>
    ArmendarizDual.le_total_of_uniform h155 h91 (M := ⊤) (fun _ _ _ => Submodule.mem_top)
      (fun N N' _ _ hN hN' => h105 N N' hN hN') le_top le_top

/-- Mirror of `T_101051`: Armendariz ∧ right dual ∧ right uniform ⟹ right uniserial ring. -/
theorem T_101051_right : P_155 R ∧ P_91.right R ∧ P_105.right R → P_76.right R :=
  fun ⟨h155, h91, h105⟩ => T_101051 (R := Rᵐᵒᵖ) ⟨P_155.symmetric h155, h91, h105⟩

end DartLean
