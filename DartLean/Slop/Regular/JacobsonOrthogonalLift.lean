module

public import DartLean.Slop.ChainConditions.LocalIdempotents
public import DartLean.Slop.RingProperties.P_50.Def

@[expose] public section

/-! # Orthogonal idempotent lifting modulo the Jacobson radical

Lifting idempotents modulo the radical gives lifting in every idempotent corner and
orthogonal lifting of countable families. See Lam, *A First Course in Noncommutative Rings*,
(21.24) and (21.25).
-/

universe u

namespace DartLean.FISemiregular

variable {R : Type u} [Ring R]

local notation "J" => Ring.jacobson R
local notation "π" => Ideal.Quotient.mk (Ring.jacobson R)

/-! ## Corner units and lifting into corners -/

section Lift

/-- A corner element congruent to the corner identity modulo `J` is a corner unit. -/
theorem corner_inv {g q : R} (hg : IsIdempotentElem g) (hgq : g * q = q) (hqg : q * g = q)
    (h : q - g ∈ J) : ∃ z : R, g * z = z ∧ z * g = z ∧ q * z = g ∧ z * q = g := by
  obtain ⟨b, h1, h2, h3, h4⟩ := exists_corner_inv_sub_of_mem_jacobson hg (a := g - q)
    (by rw [mul_sub, hg.eq, hgq]) (by rw [sub_mul, hg.eq, hqg])
    (by have := (Ring.jacobson R).neg_mem h; rwa [neg_sub] at this)
  simp only [sub_sub_cancel] at h3 h4
  exact ⟨b, h1, h2, h3, h4⟩

/-- `π z` for a corner inverse `z` of `q ≡ g`. -/
theorem π_corner_inv {g q z : R} (hgz : g * z = z) (hqz : q * z = g) (h : q - g ∈ J) :
    π z = π g := by
  have hq : π q = π g := Ideal.Quotient.eq.mpr h
  calc π z = π (g * z) := by rw [hgz]
    _ = π q * π z := by rw [map_mul, hq]
    _ = π g := by rw [← map_mul, hqz]

/-- **Lifting into a corner** (Lam (21.24)): if idempotents lift modulo `J`, an idempotent
`x̄ ∈ π f · Q · π f` lifts to an idempotent of `f R f`. -/
theorem lift_corner (hlift : P50.LiftRad R) {f : R} (hf : IsIdempotentElem f)
    {x : R ⧸ Ring.jacobson R} (hx : IsIdempotentElem x) (hfx : π f * x = x) (hxf : x * π f = x) :
    ∃ h : R, IsIdempotentElem h ∧ f * h = h ∧ h * f = h ∧ π h = x := by
  obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨E, hE, hEx⟩ := hlift x₀ hx
  have hEq : π (E * f * E) - π E = 0 := by
    rw [map_mul, map_mul, hEx, hxf, hx.eq, sub_self]
  obtain ⟨z, hEz, hzE, hqz, hzq⟩ := corner_inv (q := E * f * E) hE
    (by rw [← mul_assoc, ← mul_assoc, hE.eq]) (by rw [mul_assoc, hE.eq])
    (by rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hEq; exact hEq)
  have hπz : π z = π E := π_corner_inv hEz hqz
    (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]; exact hEq)
  refine ⟨f * E * z * E * f, ?_, ?_, ?_, ?_⟩
  · change f * E * z * E * f * (f * E * z * E * f) = f * E * z * E * f
    calc f * E * z * E * f * (f * E * z * E * f)
        = f * E * z * (E * f * E) * z * E * f := by
          rw [show f * E * z * E * f * (f * E * z * E * f) =
            f * E * z * (E * (f * f) * E) * z * E * f by noncomm_ring, hf.eq]
      _ = f * E * (z * (E * f * E)) * z * E * f := by noncomm_ring
      _ = f * E * z * E * f := by rw [hzq, mul_assoc f E E, hE.eq]
  · rw [show f * (f * E * z * E * f) = (f * f) * E * z * E * f by noncomm_ring, hf.eq]
  · rw [mul_assoc, hf.eq]
  · simp only [map_mul, hπz, hEx, hfx, hx.eq, hxf]

end Lift

/-! ## Countable orthogonal lifts -/

section Orthogonal

/-- One step of the orthogonal lifting: given an idempotent `s` lifting `e₀ + ⋯ + e_{n-1}`,
lift `eₙ` into the corner `(1 - s) R (1 - s)`. -/
theorem lift_step (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) (n : ℕ) (s : R)
    (hs : IsIdempotentElem s)
    (hπs : π s = ∑ i ∈ Finset.range n, e i) :
    ∃ h : R, IsIdempotentElem h ∧ (1 - s) * h = h ∧ h * (1 - s) = h ∧ π h = e n := by
  have h1 : (∑ i ∈ Finset.range n, e i) * e n = 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i hi => horth i n (by simp at hi; omega)
  have h2 : e n * (∑ i ∈ Finset.range n, e i) = 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi => horth n i (by simp at hi; omega)
  exact lift_corner hlift hs.one_sub (hidem n)
    (by rw [map_sub, map_one, hπs, sub_mul, one_mul, h1, sub_zero])
    (by rw [map_sub, map_one, hπs, mul_sub, mul_one, h2, sub_zero])

/-- The partial sums `S n = E₀ + ⋯ + E_{n-1}` of an orthogonal lift. -/
noncomputable def liftSum (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) : (n : ℕ) →
    {s : R // IsIdempotentElem s ∧ π s = ∑ i ∈ Finset.range n, e i}
  | 0 => ⟨0, IsIdempotentElem.zero, by simp⟩
  | n + 1 =>
    let s := liftSum hlift hidem horth n
    let h := Classical.choose (lift_step hlift hidem horth n s.val s.property.1 s.property.2)
    have hh := Classical.choose_spec (lift_step hlift hidem horth n s.val s.property.1 s.property.2)
    have hsh : s.val * h = 0 := by
      have := hh.2.1
      rw [sub_mul, one_mul, sub_eq_self] at this
      exact this
    have hhs : h * s.val = 0 := by
      have := hh.2.2.1
      rw [mul_sub, mul_one, sub_eq_self] at this
      exact this
    ⟨s.val + h, by
      change (s.val + h) * (s.val + h) = s.val + h
      rw [add_mul, mul_add, mul_add, s.property.1.eq, hh.1.eq, hsh, hhs]; abel, by
      rw [map_add, s.property.2, hh.2.2.2, Finset.sum_range_succ]⟩

/-- The lifted orthogonal idempotents `Eₙ = S (n+1) - S n`. -/
noncomputable def liftFam (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) (n : ℕ) : R :=
  (liftSum hlift hidem horth (n + 1)).val - (liftSum hlift hidem horth n).val

theorem liftSum_succ (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) (n : ℕ) :
    (liftSum hlift hidem horth (n + 1)).val =
      (liftSum hlift hidem horth n).val + liftFam hlift hidem horth n := by
  rw [liftFam]; abel

theorem liftFam_spec (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) (n : ℕ) :
    IsIdempotentElem (liftFam hlift hidem horth n) ∧
      (liftSum hlift hidem horth n).val * liftFam hlift hidem horth n = 0 ∧
      liftFam hlift hidem horth n * (liftSum hlift hidem horth n).val = 0 ∧
      π (liftFam hlift hidem horth n) = e n := by
  have hfam : liftFam hlift hidem horth n = Classical.choose
      (lift_step hlift hidem horth n (liftSum hlift hidem horth n).val
        (liftSum hlift hidem horth n).property.1 (liftSum hlift hidem horth n).property.2) := by
    rw [liftFam, liftSum]; exact add_sub_cancel_left _ _
  have hh := Classical.choose_spec (lift_step hlift hidem horth n
    (liftSum hlift hidem horth n).val (liftSum hlift hidem horth n).property.1
    (liftSum hlift hidem horth n).property.2)
  rw [hfam]
  refine ⟨hh.1, ?_, ?_, hh.2.2.2⟩
  · have := hh.2.1
    rw [sub_mul, one_mul, sub_eq_self] at this
    exact this
  · have := hh.2.2.1
    rw [mul_sub, mul_one, sub_eq_self] at this
    exact this

theorem liftFam_below (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) (m : ℕ) :
    ∀ n, m < n →
    liftFam hlift hidem horth m * (liftSum hlift hidem horth n).val =
      liftFam hlift hidem horth m ∧
    (liftSum hlift hidem horth n).val * liftFam hlift hidem horth m =
      liftFam hlift hidem horth m := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base =>
    obtain ⟨hE, h1, h2, -⟩ := liftFam_spec hlift hidem horth m
    rw [liftSum_succ, mul_add, add_mul, h2, h1, hE.eq, zero_add]
    exact ⟨rfl, rfl⟩
  | succ n hmn ih =>
    obtain ⟨-, h1, h2, -⟩ := liftFam_spec hlift hidem horth n
    rw [liftSum_succ, mul_add, add_mul, ih.1, ih.2]
    constructor
    · rw [← ih.1, mul_assoc, h1, mul_zero, add_zero]
    · rw [← ih.2, ← mul_assoc, h2, zero_mul, add_zero]

theorem liftFam_orth (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) {m n : ℕ}
    (hmn : m ≠ n) :
    liftFam hlift hidem horth m * liftFam hlift hidem horth n = 0 := by
  rcases lt_or_gt_of_ne hmn with h | h
  · obtain ⟨-, h1, -, -⟩ := liftFam_spec hlift hidem horth n
    rw [← (liftFam_below hlift hidem horth m n h).1, mul_assoc, h1, mul_zero]
  · obtain ⟨-, -, h2, -⟩ := liftFam_spec hlift hidem horth m
    rw [← (liftFam_below hlift hidem horth n m h).2, ← mul_assoc, h2, zero_mul]

end Orthogonal

end DartLean.FISemiregular
