module

public import DartLean.Slop.RingProperties.P_170.Meta
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Distributive.SerialSemiprimeSIHelpers


@[expose] public section

universe u

namespace DartLean

/-! # `T_101035` — semiprime ∧ linearly compact (right) ∧ serial (right) ⟹ nonsingular (both sides)

Own argument.  Stated in the
left-handed form `SemiprimeLCSerial.nonsingular` (left LC, left serial) and transported to `Rᵐᵒᵖ`.

1. *Decomposition.*  Left serial gives orthogonal idempotents `e₁ + ⋯ + eₘ = 1` with each `R eᵢ`
   uniserial (`SerialSemiprimeNoeth.exists_family`).
2. *Corners.*  Each corner `eᵢReᵢ` is a left chain ring (`SerialSemiprimeNoeth.lc_corner`),
   semiprime (`SerialSemiprimeSI.P_11_corner`) and left linearly compact (`MP_7_P_170`), hence a
   domain when `eᵢ ≠ 0` by the left-handed chain criterion for semiprime linearly compact rings.
3. `SemiprimeLCSerial.eq_zero_or_eq_zero`.  `R` semiprime, `eRe` a domain, `a = a e`,
   `v = e v`, `a v = 0` ⟹ `a = 0` or `v = 0`.  If `v ≠ 0`, pick `t` with `v t v ≠ 0`; then
   `z = v t e ∈ eRe` is nonzero and `a z = 0`, so for every `s` the corner element `e s a` kills
   `z` and is `0`; hence `a R a = a e R a = 0` and `a = 0`.
4. *Both singular ideals vanish.*  If `l(y)` is essential, each `R eᵢ ≠ 0` meets it in some
   `u ≠ 0` with `u (eᵢ y) = 0`, so `eᵢ y = 0` and `y = Σ eᵢ y = 0`.  If `r(y)` is essential, each
   `eᵢ R` meets it in some `v ≠ 0` with `(y eᵢ) v = 0`, so `y eᵢ = 0` and `y = Σ y eᵢ = 0`.

**Strengthening.**  The informal rule concludes only right nonsingularity; the same argument gives
both sides, so the conclusion is `P_73.right R ∧ P_73.left R`.  Primeness is not needed, and
linear compactness is used only to make the corners domains. -/

namespace SemiprimeLCSerial

open MulOpposite

variable {R : Type u} [Ring R]

/-- In a semiprime ring, if the corner `eRe` has no zero divisors, `a ∈ Re`,
`v ∈ eR` and `a v = 0`, then `a = 0` or `v = 0`. -/
theorem eq_zero_or_eq_zero (h11 : P_11 R) {e : R} (he : IsIdempotentElem e)
    (hdom : ∀ p q : he.Corner, p * q = 0 → p = 0 ∨ q = 0) {a v : R} (ha : a * e = a)
    (hv : e * v = v) (hav : a * v = 0) : a = 0 ∨ v = 0 := by
  by_cases hv0 : v = 0
  · exact Or.inr hv0
  left
  obtain ⟨t, ht⟩ : ∃ t, v * t * v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv0 (h11 v hcon)
  have hz : Corner.proj he (v * t) ≠ 0 := by
    intro hz
    have h0 : e * (v * t) * e = 0 := by
      have := congrArg Subtype.val hz
      simpa using this
    apply ht
    rw [← hv, show e * v * t * (e * v) = e * (v * t) * e * v by noncomm_ring, h0, zero_mul]
  have hsa : ∀ s : R, e * s * a = 0 := by
    intro s
    have hprod : Corner.proj he (s * a) * Corner.proj he (v * t) = 0 := by
      apply Subtype.ext
      change e * (s * a) * e * (e * (v * t) * e) = 0
      have : e * (s * a) * e * (e * (v * t) * e) = e * s * (a * e) * (e * v) * t * e := by
        noncomm_ring
      rw [this, ha, hv, show e * s * a * v * t * e = e * s * (a * v) * t * e by noncomm_ring,
        hav]
      simp
    rcases hdom _ _ hprod with h | h
    · have := congrArg Subtype.val h
      simp only [Corner.proj_val] at this
      rw [show e * (s * a) * e = e * s * (a * e) by noncomm_ring, ha] at this
      simpa using this
    · exact absurd h hz
  refine h11 a fun s => ?_
  rw [← ha, show a * e * s * (a * e) = a * (e * s * a) * e by noncomm_ring, hsa, mul_zero,
    zero_mul]

theorem exists_ne_zero_mem_inf {N K : Ideal R} (hN : IsEssential N) (hK : K ≠ ⊥) :
    ∃ w ∈ N, w ∈ K ∧ w ≠ 0 := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hN K hK)
  exact ⟨w, hw.1, hw.2, hw0⟩

/-- A family of idempotents summing to `1` whose corners have no zero divisors makes a
semiprime ring nonsingular on both sides. -/
theorem nonsingular_of_corners (h11 : P_11 R) {κ : Type*} [Fintype κ] (x : κ → R)
    (hsum : ∑ l, x l = 1) (hid : ∀ l, IsIdempotentElem (x l))
    (hdom : ∀ l, x l ≠ 0 → ∀ p q : (hid l).Corner, p * q = 0 → p = 0 ∨ q = 0) :
    P_73.left R ∧ P_73.right R := by
  constructor
  · intro y hy
    have hcomp : ∀ l, x l * y = 0 := by
      intro l
      by_cases hl : x l = 0
      · rw [hl, zero_mul]
      have hK : Ideal.span {x l} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]; exact hl
      obtain ⟨u, hu, huK, hu0⟩ := exists_ne_zero_mem_inf hy hK
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp huK
      have huy : c * x l * y = 0 := (mem_leftAnnihilator_singleton).mp hu
      rcases eq_zero_or_eq_zero h11 (hid l) (hdom l hl) (a := c * x l) (v := x l * y)
          (by rw [mul_assoc, (hid l).eq]) (by rw [← mul_assoc, (hid l).eq])
          (by rw [← mul_assoc, mul_assoc c, (hid l).eq, huy]) with h | h
      · exact absurd h hu0
      · exact h
    calc y = (∑ l, x l) * y := by rw [hsum, one_mul]
      _ = 0 := by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun l _ => hcomp l
  · intro y hy
    have hcomp : ∀ l, unop y * x l = 0 := by
      intro l
      by_cases hl : x l = 0
      · rw [hl, mul_zero]
      have hK : Ideal.span {op (x l)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot, op_eq_zero_iff]; exact hl
      obtain ⟨w, hw, hwK, hw0⟩ := exists_ne_zero_mem_inf hy hK
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hwK
      have hwy : c * op (x l) * y = 0 := (mem_leftAnnihilator_singleton).mp hw
      have hwy' : unop y * (x l * unop c) = 0 := by
        have := congrArg unop hwy
        simpa [mul_assoc] using this
      rcases eq_zero_or_eq_zero h11 (hid l) (hdom l hl) (a := unop y * x l) (v := x l * unop c)
          (by rw [mul_assoc, (hid l).eq]) (by rw [← mul_assoc, (hid l).eq])
          (by rw [mul_assoc, ← mul_assoc (x l), (hid l).eq, hwy']) with h | h
      · exact h
      · exact absurd (by simpa using congrArg op h) hw0
    apply unop_injective
    calc unop y = unop y * ∑ l, x l := by rw [hsum, mul_one]
      _ = unop 0 := by rw [Finset.mul_sum, unop_zero]; exact Finset.sum_eq_zero fun l _ => hcomp l

/-- Left-handed form: semiprime ∧ left linearly compact ∧ left serial ⟹ nonsingular on both
sides. -/
theorem nonsingular (h11 : P_11 R) (h170 : P_170.left R) (h77 : P_77.left R) :
    P_73.left R ∧ P_73.right R := by
  obtain ⟨κ, _, x, hsum, hid, hch⟩ := SerialSemiprimeNoeth.exists_family h77
  refine nonsingular_of_corners h11 x hsum hid fun l hl p q hpq => ?_
  have : Nontrivial (hid l).Corner :=
    ⟨⟨1, 0, fun h => hl (by simpa [Corner.proj_val] using congrArg Subtype.val h)⟩⟩
  have c76 : P_76.left (hid l).Corner :=
    SerialSemiprimeNoeth.p76_of_lc (SerialSemiprimeNoeth.lc_corner (hid l) (hch l))
  have c11 := SerialSemiprimeSI.P_11_corner h11 (hid l)
  have c170 : P_170.left (hid l).Corner := MP_7_P_170 (hid l) h170
  have : IsDomain (hid l).Corner := (P_8.symmetric_iff (hid l).Corner).mpr
    (SerialSemiprimeSI.isDomain_of_chain_semiprime_LC (hid l).Cornerᵐᵒᵖ
      (RingProperty.right_op_of_left (hid l).Corner c76) (P_11.symmetric c11)
      (RingProperty.right_op_of_left (hid l).Corner c170))
  exact mul_eq_zero.mp hpq

end SemiprimeLCSerial

/-- **T_101035**: *semiprime ∧ right linearly compact ∧ right serial ⟹ right and left
nonsingular*. -/
@[dart_ring_theorem]
theorem T_101035 (R : Type u) [Ring R] :
    P_11 R ∧ P_170.right R ∧ P_77.right R → P_73.right R ∧ P_73.left R := by
  rintro ⟨h11, h170, h77⟩
  obtain ⟨hl, hr⟩ := SemiprimeLCSerial.nonsingular (R := Rᵐᵒᵖ)
    ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11) h170 h77
  exact ⟨hl, (RingProperty.left_iff_right_op R).mpr hr⟩

/-- Mirror of **T_101035**: *semiprime ∧ left linearly compact ∧ left serial ⟹ left and right
nonsingular*. -/
theorem T_101035_mirror (R : Type u) [Ring R] :
    P_11 R ∧ P_170.left R ∧ P_77.left R → P_73.left R ∧ P_73.right R :=
  fun ⟨h11, h170, h77⟩ => SemiprimeLCSerial.nonsingular h11 h170 h77

end DartLean
