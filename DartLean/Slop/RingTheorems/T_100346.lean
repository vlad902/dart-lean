module

public import DartLean.RingProperties.P_173.Def
public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import Mathlib.Algebra.Polynomial.Identities
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

universe u

namespace DartLean

open Polynomial IsLocalRing

/-! # `T_100346` — a linearly compact valuation ring is Henselian

**Citation** (`T_100346/CITE.yaml`): P. Vámos, *Multiply maximally complete fields*,
J. London Math. Soc. (2) 12 (1975) 103–111, §3, the statement before (H2), p. 107: a maximal
(= linearly compact) valuation ring is Henselian.  Vámos only cites a proof for valuation
*domains* (Schilling, *The Theory of Valuations*, ch. 2, Thms. 6, 7); the proof below is direct
and works with zero divisors.

**Proof.**  `R` is a nontrivial commutative `PreValuationRing`, hence local.  Given `f` and `a₀`
with `f a₀ ∈ 𝔪` and `f' a₀` a unit, let `S = a₀ + 𝔪`; `f'` is a unit on `S`.  For `a, a' ∈ S`
with `f a' ∈ (f a)`, Taylor expansion `f a' = f a + (a' - a)·(f' a + k (a' - a))` (second factor a
unit) gives `a' - a ∈ (f a)`.  Since principal ideals are totally ordered, every finite
subsystem of the congruences `x ≡ a (mod f a)`, `a ∈ S`, is solved by its member with smallest
`(f a)`; linear compactness gives a common solution `b ∈ S`.  The Newton step
`b' = b - f b · (f' b)⁻¹ ∈ S` has `f b' ∈ (f b)²`, and `b - b' ∈ (f b')` then forces
`f b = f b ² r`, i.e. `f b · (1 - f b r) = 0` with `1 - f b r` a unit, so `f b = 0`.

**Hypotheses vs. the entry.**  `Nontrivial R` is needed (the zero ring is a linearly compact
`PreValuationRing` but not local); DaRT assumes it.  The entry asks for linear compactness on
both sides; since a valuation ring is commutative, `T_100346_left` only uses `P_170.left`, and
monicity of `f` (part of `HenselianLocalRing`'s definition) is never used. -/

section Core

variable {A : Type u} [CommRing A] [IsLocalRing A]

private lemma isUnit_of_sub_mem_maximalIdeal {u v : A} (hv : IsUnit v)
    (h : u - v ∈ maximalIdeal A) : IsUnit u := by
  by_contra hu
  have hu' : u ∈ maximalIdeal A := (mem_maximalIdeal _).2 hu
  have : v ∈ maximalIdeal A := by simpa using sub_mem hu' h
  exact (mem_maximalIdeal _).1 this hv

omit [IsLocalRing A] in
/-- Taylor expansion of `f` at `a` in the direction `y`, with the linear and higher terms
collected: `f (a + y) = f a + y * (f' a + k y)`. -/
private lemma eval_add_eq (f : A[X]) (a y : A) :
    ∃ k, f.eval (a + y) = f.eval a + y * (f.derivative.eval a + k * y) := by
  obtain ⟨k, hk⟩ := f.binom_expansion a y
  exact ⟨k, by rw [hk]; ring⟩

/-- The nesting lemma of the Hensel argument: if `f' a` is a unit, `a' ≡ a (mod 𝔪)` and
`f a' ∈ (f a)`, then `a' ≡ a (mod f a)`. -/
private lemma sub_mem_span_of_eval_mem {f : A[X]} {a a' : A}
    (hd : IsUnit (f.derivative.eval a)) (hm : a' - a ∈ maximalIdeal A)
    (hle : f.eval a' ∈ Ideal.span {f.eval a}) : a' - a ∈ Ideal.span {f.eval a} := by
  obtain ⟨k, hk⟩ := eval_add_eq f a (a' - a)
  rw [add_sub_cancel] at hk
  set u := f.derivative.eval a + k * (a' - a)
  have hu : IsUnit u :=
    isUnit_of_sub_mem_maximalIdeal hd (by simpa [u] using Ideal.mul_mem_left _ k hm)
  have h1 : (a' - a) * u ∈ Ideal.span {f.eval a} := by
    have : (a' - a) * u = f.eval a' - f.eval a := by rw [hk]; ring
    rw [this]
    exact sub_mem hle (Ideal.subset_span rfl)
  have : a' - a = (a' - a) * u * ↑hu.unit⁻¹ := by
    rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
  rw [this]
  exact Ideal.mul_mem_right _ _ h1

private lemma sub_mem_of_sub_mem (f : A[X]) {a b : A} (h : a - b ∈ maximalIdeal A) :
    f.eval a - f.eval b ∈ maximalIdeal A := by
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub a b f
  rw [hc]
  exact Ideal.mul_mem_right _ _ h

/-- **Core of T_100346.** A local `PreValuationRing` that is linearly compact (`P_170`) satisfies
Hensel's lemma — for every polynomial, monic or not. -/
theorem exists_root_of_preValuationRing_of_linearlyCompact [PreValuationRing A]
    (hlc : P_170.left A) (f : A[X]) (a₀ : A) (h₁ : f.eval a₀ ∈ maximalIdeal A)
    (h₂ : IsUnit (f.derivative.eval a₀)) :
    ∃ a, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal A := by
  classical
  -- `f'` is a unit on `a₀ + 𝔪`, and `f` takes values in `𝔪` there.
  have hd : ∀ a, a - a₀ ∈ maximalIdeal A → IsUnit (f.derivative.eval a) := fun a ha =>
    isUnit_of_sub_mem_maximalIdeal h₂ (sub_mem_of_sub_mem _ ha)
  have hf : ∀ a, a - a₀ ∈ maximalIdeal A → f.eval a ∈ maximalIdeal A := fun a ha => by
    simpa using add_mem (sub_mem_of_sub_mem f ha) h₁
  -- Principal ideals are totally ordered.
  have htot : ∀ x y : A, Ideal.span {x} ≤ Ideal.span {y} ∨ Ideal.span {y} ≤ Ideal.span {x} := by
    intro x y
    obtain ⟨c, hc | hc⟩ := PreValuationRing.cond x y
    · right
      rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨c, by rw [← hc, mul_comm]⟩
    · left
      rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨c, by rw [← hc, mul_comm]⟩
  let ι : Type u := {a : A // a - a₀ ∈ maximalIdeal A}
  have key : ∀ i j : ι, Ideal.span {f.eval j.val} ≤ Ideal.span {f.eval i.val} →
      j.val - i.val ∈ Ideal.span {f.eval i.val} := fun i j hle =>
    sub_mem_span_of_eval_mem (hd _ i.property) (by simpa using sub_mem j.property i.property)
      (hle (Ideal.subset_span rfl))
  -- Finite solvability: the member with the smallest ideal solves a finite subsystem.
  have hfin : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, x - i.val ∈ Ideal.span {f.eval i.val} := by
    have : ∀ s : Finset ι, ∃ j : ι, ∀ i ∈ s, Ideal.span {f.eval j.val} ≤ Ideal.span {f.eval i.val} := by
      intro s
      induction s using Finset.induction with
      | empty => exact ⟨⟨a₀, by simp⟩, by simp⟩
      | insert i₀ s _ ih =>
        obtain ⟨j, hj⟩ := ih
        rcases htot (f.eval j.val) (f.eval i₀.val) with hle | hle
        · refine ⟨j, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hle
          · exact hj i hi
        · refine ⟨i₀, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact le_rfl
          · exact hle.trans (hj i hi)
    intro s
    obtain ⟨j, hj⟩ := this s
    exact ⟨j.val, fun i hi => key i j (hj i hi)⟩
  obtain ⟨b, hb⟩ := hlc ι (fun i => Ideal.span {f.eval i.val}) (fun i => i.val) hfin
  -- `b ∈ a₀ + 𝔪`.
  have hbS : b - a₀ ∈ maximalIdeal A := by
    have := hb ⟨a₀, by simp⟩
    exact (Ideal.span_singleton_le_iff_mem _).2 h₁ this
  have hfb : f.eval b ∈ maximalIdeal A := hf b hbS
  obtain ⟨v, hv⟩ := hd b hbS
  -- Newton step `b' = b - f b * v⁻¹`.
  set e := f.eval b with he
  set b' := b + (-(e * ↑v⁻¹)) with hb'
  have hb'S : b' - a₀ ∈ maximalIdeal A := by
    have : b' - a₀ = (b - a₀) - e * ↑v⁻¹ := by rw [hb']; ring
    rw [this]
    exact sub_mem hbS (Ideal.mul_mem_right _ _ hfb)
  obtain ⟨k, hk⟩ := eval_add_eq f b (-(e * ↑v⁻¹))
  have hfb' : f.eval b' = e ^ 2 * (k * (↑v⁻¹ * ↑v⁻¹)) := by
    rw [hb', hk, ← hv]
    have : (v : A) * ↑v⁻¹ = 1 := v.mul_inv
    linear_combination (-e) * this
  -- `b - b' ∈ (f b') ⊆ (f b ²)`.
  have hmem : e * ↑v⁻¹ ∈ Ideal.span {e ^ 2} := by
    have h := hb ⟨b', hb'S⟩
    have h' : b - b' = e * ↑v⁻¹ := by rw [hb']; ring
    rw [h'] at h
    refine (Ideal.span_singleton_le_span_singleton.2 ?_) h
    rw [hfb']
    exact Dvd.intro _ rfl
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hmem
  -- `e * (1 - e * (r * v)) = 0` with the second factor a unit.
  have hzero : e * (1 - e * (r * v)) = 0 := by
    have : e = e * ↑v⁻¹ * v := by rw [mul_assoc, v.inv_mul, mul_one]
    rw [mul_sub, mul_one]
    nth_rewrite 1 [this]
    rw [← hr]
    ring
  have hunit : IsUnit (1 - e * (r * v)) :=
    isUnit_of_sub_mem_maximalIdeal isUnit_one
      (by simpa using Ideal.mul_mem_right _ _ hfb)
  refine ⟨b, ?_, hbS⟩
  exact (hunit.mul_left_eq_zero).1 hzero

end Core

variable {R : Type u} [Ring R]

/-- **T_100346**, strengthened form: a nontrivial linearly compact (`P_170.left`) valuation ring
(`P_173`) is Henselian local (`P_150`).  Only left linear compactness is used. -/
theorem T_100346_left [Nontrivial R] (hval : P_173 R) (hlc : P_170.left R) : P_150 R := by
  dsimp only [P_173, P_150] at hval ⊢
  obtain ⟨hcomm, hval⟩ := hval
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsLocalRing R := ValuationRing.isLocalRing R
  exact ⟨hcomm,
    { is_henselian := fun f _ a₀ h₁ h₂ =>
        exists_root_of_preValuationRing_of_linearlyCompact hlc f a₀ h₁ h₂ }⟩

/-- **T_100346** (`T_100346/LOG.yaml`): valuation ring ∧ linearly compact (both sides) ⟹ Henselian
local.  `Nontrivial R` is DaRT's standing assumption; see `T_100346_left` for the version using
only left linear compactness. -/
@[dart_ring_theorem]
theorem T_100346 [Nontrivial R] : P_173 R ∧ P_170.left R ∧ P_170.right R → P_150 R :=
  fun ⟨hval, hlc, _⟩ => T_100346_left hval hlc

end DartLean
